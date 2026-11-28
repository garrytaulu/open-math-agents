import Std

/-!
The algebraic part of the extreme-side calculation for OEIS A194435.
A row is indexed in reverse so that its two parents have indices j and j+1.
The geometric identification of this row with a side is in FENCE.md.
-/

namespace ToothpickFrontier

abbrev Row := Int → Bool

def step (f : Row) : Row := fun j => Bool.xor (f j) (f (j+1))

def evolve : Nat → Row → Row
  | 0, f => f
  | n+1, f => step (evolve n f)

theorem evolve_add (a b : Nat) (f : Row) :
    evolve (a+b) f = evolve b (evolve a f) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

private theorem cancel (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- After 2^k steps, all intermediate parents cancel in pairs. -/
theorem jump (k : Nat) (f : Row) (j : Int) :
    evolve (2^k) f j = Bool.xor (f j) (f (j + ((2^k : Nat) : Int))) := by
  induction k generalizing f j with
  | zero => rfl
  | succ k ih =>
    have h : (2:Nat)^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h, evolve_add, ih, ih, ih, cancel]
    congr 2 <;> omega

def seed : Row := fun j => decide (j = 0)

/-- The dyadic row from a single seed has exactly the two stated positions. -/
theorem seed_support (k : Nat) (j : Int) :
    evolve (2^k) seed j = true ↔ j = 0 ∨ j = -((2^k : Nat) : Int) := by
  rw [jump]
  have hn : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have hp : 0 < ((2^k : Nat) : Int) := by omega
  have decideXor (p q : Prop) [Decidable p] [Decidable q] :
      Bool.xor (decide p) (decide q) = true ↔ (p ∧ ¬q) ∨ (¬p ∧ q) := by
    by_cases h : p <;> by_cases h' : q <;> simp [h,h']
  unfold seed
  rw [decideXor]
  omega

/-- Just before a doubling, every index between the two extremes is marked. -/
theorem full_row (k : Nat) (j : Int) :
    evolve (2^k-1) seed j = true ↔ j ≤ 0 ∧ -((2^k : Nat) : Int) < j := by
  induction k generalizing j with
  | zero =>
    change decide (j = 0) = true ↔ _
    rw [decide_eq_true_eq]
    change j = 0 ↔ j ≤ 0 ∧ -1 < j
    omega
  | succ k ih =>
    have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have double : (2:Nat)^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ, Nat.mul_two]
    have duration : (2:Nat)^(k+1)-1 = (2^k-1) + 2^k := by omega
    rw [duration, evolve_add, jump, double]
    have left := ih j
    have right := ih (j + ((2^k : Nat) : Int))
    cases a : evolve (2^k-1) seed j <;>
      cases b : evolve (2^k-1) seed (j + ((2^k : Nat) : Int)) <;>
      simp only [a,b,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,
        Bool.false_eq_true, true_iff, false_iff] at * <;> omega

end ToothpickFrontier

#print axioms ToothpickFrontier.seed_support

#print axioms ToothpickFrontier.full_row
