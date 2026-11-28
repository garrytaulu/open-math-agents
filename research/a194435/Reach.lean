import Growth
namespace ToothpickGrowth

def turn (d : Nat) (left : Bool) : Nat := ((if left then 1 else 7)+d)%8

/-- Free paths from one east-facing tip. Obstacles can only remove these paths. -/
inductive Walk : Nat → Point → Nat → Prop where
  | start : Walk 0 (0,0) 0
  | extend (w : Walk n p d) (left : Bool) :
    Walk (n+1) (move p (turn d left)) (turn d left)

private theorem parity (w : Walk n p d) : d % 2 = n % 2 := by
  induction w with
  | start => decide
  | extend w left ih => cases left <;> simp only [turn, Bool.false_eq_true, if_true, if_false] <;> omega

private theorem gain (p : Point) (d : Nat) (hd : d < 8) :
    (move p d).2 - (move p d).1 ≤ p.2-p.1 + (if d%2=0 then 1 else 2) := by
  have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst d <;> simp [move] <;> omega

def cap (n : Nat) : Int := (((3*n+1)/2 : Nat) : Int) - 2

theorem diagonal_bound (w : Walk n p d) (h : 0<n) : p.2-p.1 ≤ cap n := by
  induction w with
  | start => omega
  | @extend n p d w left ih =>
    cases n with
    | zero => cases w; cases left <;> decide
    | succ j =>
      have prev := ih (by omega)
      have hd : turn d left < 8 := Nat.mod_lt _ (by decide)
      have step := gain p (turn d left) hd
      have par := parity (Walk.extend w left)
      split at step <;> unfold cap at * <;> omega

/-- Both displacement coordinates are attained by one explicit path.
Odd lengths from 3 onward finish NW, and positive even lengths finish north. -/
private theorem top_pair (h : Nat) :
    Walk (2*h+2) (1-(h:Int), 2*(h:Int)+2) 2 ∧
    Walk (2*h+3) (-(h:Int), 2*(h:Int)+3) 3 := by
  induction h with
  | zero =>
    have a := (Walk.start.extend true).extend true
    exact ⟨a, a.extend true⟩
  | succ h ih =>
    have b := ih.2.extend false
    change Walk (2*h+3+1) (-(h:Int),2*(h:Int)+3+1) 2 at b
    have ht : 2*(h+1)+2 = 2*h+3+1 := by omega
    have hx : 1-((h+1:Nat):Int) = -(h:Int) := by omega
    have hy : 2*((h+1:Nat):Int)+2 = 2*(h:Int)+3+1 := by omega
    have north : Walk (2*(h+1)+2) (1-((h+1:Nat):Int),2*((h+1:Nat):Int)+2) 2 := by
      rw [ht,hx,hy]; exact b
    refine ⟨north, ?_⟩
    have nw := north.extend true
    change Walk (2*(h+1)+2+1) (1-((h+1:Nat):Int)-1,2*((h+1:Nat):Int)+2+1) 3 at nw
    rw [show 1-((h+1:Nat):Int)-1 = -((h+1:Nat):Int) by omega] at nw
    exact nw

theorem bound_is_sharp (n : Nat) (hn : 0<n) :
    ∃ p d, Walk n p d ∧ p.2-p.1 = cap n := by
  by_cases one : n=1
  · subst n
    exact ⟨_,_,Walk.start.extend true,by decide⟩
  · let h := (n-2)/2
    have which : n=2*h+2 ∨ n=2*h+3 := by dsimp [h]; omega
    rcases which with he|ho
    · rw [he]
      exact ⟨_,_,(top_pair h).1,by simp [cap]; omega⟩
    · rw [ho]
      exact ⟨_,_,(top_pair h).2,by simp [cap]; omega⟩
end ToothpickGrowth
#print axioms ToothpickGrowth.diagonal_bound
#print axioms ToothpickGrowth.bound_is_sharp
