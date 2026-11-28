import OMAStatements.S_oeis_a088659
import Mathlib.Tactic.NormNum.Prime

open OMA.S_oeis_a088659

namespace OMA.A088659

def binomialSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.factorial / (j.factorial * (k - j).factorial)) * (j + 1) ^ (j - 1)

lemma b_eq_binomialSum (k : ℕ) : b k = binomialSum k := by
  unfold b binomialSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

end OMA.A088659

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088659.main) := by
  intro allPeriods
  have claimed := (allPeriods 35 (by decide)).1.2 37 (by decide)
  have factors : Nat.primeFactorsList 35 = [5, 7] := by
    rw [Nat.primeFactorsList]
    change Nat.minFac 35 :: Nat.primeFactorsList (35 / Nat.minFac 35) = [5, 7]
    rw [show Nat.minFac 35 = 5 by norm_num]
    change 5 :: Nat.primeFactorsList 7 = [5, 7]
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7)]
  have period : proposedPeriod 35 = 210 := by
    rw [proposedPeriod, factors]
    decide
  rw [period] at claimed
  have before : b 37 % 35 = 34 := by
    rw [OMA.A088659.b_eq_binomialSum]
    decide
  have after : b (37 + 210) % 35 = 20 := by
    rw [OMA.A088659.b_eq_binomialSum]
    decide
  rw [before, after] at claimed
  contradiction
