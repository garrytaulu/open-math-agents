import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Linarith

/-!
# Prime witnesses for OEIS A239884

Write P(i) for the i-th prime, numbering from one. For any positive s, take
q = P(s²) and n = P(q). Then π(n) = q and π(q) = s². This gives arbitrarily
large prime inputs n for which k = 1 satisfies the conjecture.
-/

namespace A239884

private noncomputable def primeAt (i : ℕ) := Nat.nth Nat.Prime (i - 1)

private theorem count_primeAt {i : ℕ} (hi : 0 < i) :
    Nat.primeCounting (primeAt i) = i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  change Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) = j + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime j)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq j)

theorem unbounded_prime_witnesses (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ n.Prime ∧ (Nat.primeCounting n).Prime ∧
      IsSquare (Nat.primeCounting (Nat.primeCounting (1 * n))) := by
  let s := bound + 1
  let q := primeAt (s * s)
  let n := primeAt q
  have hs : 0 < s := Nat.succ_pos bound
  have hq : q.Prime := Nat.prime_nth_prime _
  have hn : n.Prime := Nat.prime_nth_prime _
  have hpn : Nat.primeCounting n = q := count_primeAt hq.pos
  have hpq : Nat.primeCounting q = s * s := count_primeAt (Nat.mul_pos hs hs)
  have hqbound := Nat.add_two_le_nth_prime (s * s - 1)
  change s * s - 1 + 2 ≤ q at hqbound
  have hnbound := Nat.add_two_le_nth_prime (q - 1)
  change q - 1 + 2 ≤ n at hnbound
  have hsbound : bound < s * s := by dsimp [s]; nlinarith
  refine ⟨n, by omega, hn, hpn.symm ▸ hq, ?_⟩
  rw [one_mul, hpn, hpq]
  exact ⟨s, rfl⟩

end A239884
