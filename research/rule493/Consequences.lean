import OMAStatements.S_oeis_a288663
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_oeis_a288663

namespace OMA.A288663

lemma a_as_diagonal (t : ℕ) :
    a t = ∑ j ∈ Finset.range (t + 1),
      if cell 493 t (j : ℤ) (j : ℤ) then (2 : ℤ) ^ j else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect (fun j : ℕ =>
    if cell 493 t (j : ℤ) (j : ℤ) then (2 : ℤ) ^ j else 0)]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.cast_sub hle]

lemma two_sum (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) = 2 ^ n - 1 := by
  simpa using geom_sum_mul (2 : ℤ) n

lemma prefix_sum (N m : ℕ) (h : m ≤ N) :
    (∑ i ∈ Finset.range N, if i < m then (2 : ℤ) ^ i else 0) = 2 ^ m - 1 := by
  have hf : (Finset.range N).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hf, two_sum]

lemma suffix_sum (N m : ℕ) (h : m ≤ N) :
    (∑ i ∈ Finset.range N, if m ≤ i then (2 : ℤ) ^ i else 0) = 2 ^ N - 2 ^ m := by
  have splitSum : ∀ i : ℕ, (if m ≤ i then (2 : ℤ) ^ i else 0) =
      2 ^ i - (if i < m then 2 ^ i else 0) := by
    intro i
    by_cases hi : i < m
    · simp [hi, Nat.not_le_of_lt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  simp only [splitSum, Finset.sum_sub_distrib, two_sum, prefix_sum N m h]
  ring

lemma closed493 (hd : ∀ t j : ℕ, cell 493 t (j : ℤ) (j : ℤ) = true ↔
    ((t < 2*j ∧ t % 2 = 1) ∨ (2*j ≤ t ∧ t % 2 = 0 ∧ (2*j < t ∨ j = 0)))) :
    a 0 = 1 ∧ (∀ m : ℕ, 1 ≤ m → a (2*m) = (2:ℤ)^m - 1) ∧
    (∀ m : ℕ, a (2*m+1) = (4:ℤ)^(m+1) - (2:ℤ)^(m+1)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    rw [a_as_diagonal]
    have hh (i : ℕ) : cell 493 (2*m) (i : ℤ) (i : ℤ) = true ↔ i < m := (hd _ _).trans (by omega)
    simp only [hh]
    exact prefix_sum _ _ (by omega)
  · intro m
    rw [a_as_diagonal]
    have hh (i : ℕ) : cell 493 (2*m+1) (i : ℤ) (i : ℤ) = true ↔ m + 1 ≤ i := (hd _ _).trans (by omega)
    simp only [hh]
    rw [suffix_sum _ _ (by omega), show 2*m+1+1 = 2*(m+1) by omega, pow_mul]
    norm_num

end OMA.A288663

open OMA.S_oeis_a288663

namespace OMA.A288663

lemma recurrence493
    (he : ∀ m : ℕ, 1 ≤ m → a (2 * m) = (2 : ℤ) ^ m - 1)
    (ho : ∀ m : ℕ, a (2 * m + 1) = (4 : ℤ) ^ (m + 1) - (2 : ℤ) ^ (m + 1))
    (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6) := by
  by_cases hh : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 4) := ⟨n / 2 - 4, by omega⟩
    rw [show 2 * (k + 4) - 2 = 2 * (k + 3) by omega,
      show 2 * (k + 4) - 4 = 2 * (k + 2) by omega,
      show 2 * (k + 4) - 6 = 2 * (k + 1) by omega,
      he _ (by omega), he _ (by omega), he _ (by omega), he _ (by omega)]
    push_cast
    simp only [pow_add]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 := ⟨n / 2 - 3, by omega⟩
    rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega,
      show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
      show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, ho, ho, ho, ho]
    push_cast
    simp only [pow_add]
    ring

open PowerSeries in
lemma algebra (ha0 : a 0 = 1)
    (heven : ∀ m : ℕ, 1 ≤ m → a (2 * m) = (2 : ℤ) ^ m - 1)
    (hodd : ∀ m : ℕ, a (2 * m + 1) = (4 : ℤ) ^ (m + 1) - (2 : ℤ) ^ (m + 1)) :
    type_of% @OMA.S_oeis_a288663.main := by
  have hrec := recurrence493 heven hodd
  refine ⟨?_, hrec⟩
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  change s * _ = _
  have left : s * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      s - 7 • (s * X ^ 2) + 14 • (s * X ^ 4) - 8 • (s * X ^ 6) := by
    simp only [nsmul_eq_mul]
    ring
  have right : (1 + 2 * X - 6 * X ^ 2 - 2 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 6 : PowerSeries ℚ) =
      1 + 2 • X - 6 • X ^ 2 - 2 • X ^ 3 + 10 • X ^ 4 - 8 • X ^ 6 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [left, right]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one,
    s, coeff_mk]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases h : 7 ≤ n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 6 by omega)]
    linarith [hrec n h]
  · have h1 : a 1 = 2 := by simpa using hodd 0
    have h2 : a 2 = 1 := by simpa using heven 1 (by decide)
    have h3 : a 3 = 12 := by convert hodd 1 using 1; norm_num
    have h4 : a 4 = 3 := by convert heven 2 (by decide) using 1; norm_num
    have h5 : a 5 = 56 := by convert hodd 2 using 1; norm_num
    have h6 : a 6 = 7 := by convert heven 3 (by decide) using 1; norm_num
    have hn : n ≤ 6 := by omega
    interval_cases n <;> norm_num [ha0, h1, h2, h3, h4, h5, h6]


theorem of_diagonal (hd : ∀ t j : ℕ, cell 493 t (j : ℤ) (j : ℤ) = true ↔
    ((t < 2*j ∧ t % 2 = 1) ∨ (2*j ≤ t ∧ t % 2 = 0 ∧ (2*j < t ∨ j = 0)))) :
    type_of% @OMA.S_oeis_a288663.main := by
  obtain ⟨h0, he, ho⟩ := closed493 hd
  exact algebra h0 he ho

end OMA.A288663
#print axioms OMA.A288663.of_diagonal
