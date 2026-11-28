import Mathlib.Data.Nat.Prime.Defs

/-!
# The Rule at the prime 2 for OEIS A221078

Credit: @garrytaulu
Source: https://oeis.org/A221078
For the n-th derivative of tan(kx)^h, the derivative recurrence follows
from tan'(x) = 1 + tan(x)^2. Powers above n have zero coefficient of degree n.
-/
namespace A221078

def derivative (k : Nat) : Nat → Nat → Int
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h => (k : Int) * (h : Int) *
      (derivative k n (h - 1) + derivative k n (h + 1))

def a (n : Nat) : Int :=
  if n = 0 then 1 else ((List.range n).map (fun i => derivative (i+1) n (i+1))).sum

private theorem evenPow (k n h : Nat) (hh : h % 2 = 0) :
    derivative k (n+1) h % 2 = 0 := by
  rw [derivative, Int.mul_emod]
  have hz : (h : Int)%2 = 0 := by omega
  rw [Int.mul_emod (k:Int) (h:Int), hz]
  simp

private theorem evenHigh (k n h : Nat) : derivative k (n+2) h % 2 = 0 := by
  by_cases e : h%2 = 0
  · exact evenPow k (n+1) h e
  · have lo := evenPow k n (h-1) (by omega)
    have hi := evenPow k n (h+1) (by omega)
    change ((k:Int) * (h:Int) * (derivative k (n+1) (h-1) + derivative k (n+1) (h+1))) % 2 = 0
    have hs : (derivative k (n+1) (h-1) + derivative k (n+1) (h+1)) % 2 = 0 := by omega
    rw [Int.mul_emod, hs]
    simp

private theorem sumEven (n : Nat) (L : List Nat) :
    ((L.map (fun i => derivative (i+1) (n+2) (i+1))).sum) % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hi := evenHigh (i+1) n (i+1)
    omega

theorem residue (n : Nat) : a (n+2) % 2 = 0 := by
  change ((List.map _ (List.range (n+2))).sum) % 2 = 0
  exact sumEven n (List.range (n+2))

theorem noPurePeriod : ¬ ∃ T : Nat, 0<T ∧ ∀ n : Nat, 1 ≤ n → a (n+T) % 2 = a n % 2 := by
  rintro ⟨T, hT, hp⟩
  have h := hp 1 (by decide)
  have init : a 1 % 2 = 1 := by decide
  have tail := residue (T-1)
  rw [show T-1+2=1+T by omega, h, init] at tail
  omega

end A221078
