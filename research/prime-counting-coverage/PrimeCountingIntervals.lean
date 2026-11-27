import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Group.Even

/-!
# Exact interval criterion for OEIS A239884

The q-th prime is numbered from one, with threshold zero for q = 0.
If B(q) is the q-th prime followed by taking the indexed prime once more,
then the entire fiber of the double prime count at q is [B(q), B(q+1)).
For each square it suffices to check the very first positive multiple of n
that reaches the lower end. The general coverage statement remains open.
-/

namespace A239884.Intervals

noncomputable def primeThreshold : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.nth Nat.Prime k

noncomputable def boundary (q : ℕ) := primeThreshold (primeThreshold q)

theorem prime_threshold_iff (k m : ℕ) :
    k ≤ Nat.primeCounting m ↔ primeThreshold k ≤ m := by
  cases k with
  | zero => simp [primeThreshold]
  | succ j =>
    change j + 1 ≤ Nat.count Nat.Prime (m + 1) ↔ Nat.nth Nat.Prime j ≤ m
    exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).trans Nat.lt_succ_iff

theorem double_threshold_iff (q m : ℕ) :
    q ≤ Nat.primeCounting (Nat.primeCounting m) ↔ boundary q ≤ m := by
  exact (prime_threshold_iff q _).trans (prime_threshold_iff _ _)

theorem fiber (q m : ℕ) :
    Nat.primeCounting (Nat.primeCounting m) = q ↔
      boundary q ≤ m ∧ m < boundary (q + 1) := by
  have h₁ := double_threshold_iff q m
  have h₂ := double_threshold_iff (q + 1) m
  omega

noncomputable def firstK (n q : ℕ) := (boundary q - 1) / n + 1

private theorem firstK_minimal {n k q : ℕ} (hn : 0 < n) :
    firstK n q ≤ k ↔ 1 ≤ k ∧ boundary q ≤ k * n := by
  unfold firstK
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hn]
  constructor
  · intro h
    constructor
    · by_contra! hk
      have : k = 0 := by omega
      simp [this] at h
    · omega
  · rintro ⟨hk, hq⟩
    have hp : 0 < k * n := Nat.mul_pos hk hn
    omega

theorem coverage_iff (n : ℕ) (hn : 0 < n) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n)))) ↔
    ∃ s : ℕ, firstK n (s*s) ≤ n ∧ firstK n (s*s) * n < boundary (s*s + 1) := by
  constructor
  · rintro ⟨k, hk, hkn, s, hs⟩
    obtain ⟨hl, hu⟩ := (fiber (s*s) (k*n)).mp hs
    have hm := (firstK_minimal hn).mpr ⟨hk, hl⟩
    exact ⟨s, hm.trans hkn, (Nat.mul_le_mul_right n hm).trans_lt hu⟩
  · rintro ⟨s, hkn, hu⟩
    obtain ⟨hk, hl⟩ := (firstK_minimal (q := s*s) hn).mp (le_refl _)
    exact ⟨_, hk, hkn, s, (fiber (s*s) _).mpr ⟨hl, hu⟩⟩

end A239884.Intervals
