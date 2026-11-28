import OMAStatements.S_oeis_a377117
import Mathlib.Algebra.Field.ZMod

open OMA.S_oeis_a377117

namespace OMA.A377117

lemma state_succ {R : Type} [CommSemiring R] (i : ℕ) :
    state R (i + 1) = advance (state R i) := by
  exact Function.iterate_succ_apply' _ _ _

lemma cast_state (p i : ℕ) :
    (((state ℕ i).1 : ZMod p), ((state ℕ i).2.1 : ZMod p),
      ((state ℕ i).2.2 : ZMod p)) = state (ZMod p) i := by
  induction i with
  | zero => simp [state]
  | succ i ih => rw [state_succ, state_succ, ← ih]; simp [advance]

lemma divides_iff (p n : ℕ) : p ∣ a (n + 2) ↔ (state (ZMod p) (n + 1)).1 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, ← cast_state]
  rfl

lemma recurrent_hit (p : ℕ) (hp : p.Prime) :
    ∃ M T : ℕ, 0 < T ∧ p ∣ a M ∧ ∀ n ≥ M, (p ∣ a (n + T) ↔ p ∣ a n) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : (6 : ZMod p) = 0
  · have hz : ∀ k, state (ZMod p) (k + 3) = (0, 0, 0) := by
      intro k
      induction k with
      | zero => simp [state, advance, Function.iterate_succ_apply', h]
      | succ k ih =>
          change state (ZMod p) ((k + 3) + 1) = _
          rw [state_succ, ih]
          simp [advance]
    have hall (k : ℕ) (hk : 4 ≤ k) : p ∣ a k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 4 + j = (j + 2) + 2 by omega]
      exact (divides_iff p (j + 2)).2 (congrArg Prod.fst (hz j))
    exact ⟨4, 1, by decide, hall 4 (by decide), fun n hn => iff_of_true (hall _ (by omega)) (hall n hn)⟩
  · have hinj : Function.Injective (advance (R := ZMod p)) := by
      rintro ⟨a,b,c⟩ ⟨u,v,w⟩ heq
      simp only [advance, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, heq⟩ := heq
      have ha := mul_left_cancel₀ h heq
      have hu := add_right_cancel ha
      subst u
      rfl
    obtain ⟨T, ht, heq⟩ := hinj.mem_periodicPts (0, 4, 6)
    have hs (k : ℕ) : state (ZMod p) (k + T) = state (ZMod p) k := by
      unfold state
      rw [Function.iterate_add_apply, heq.eq]
    have hT0 : (state (ZMod p) T).1 = 0 := congrArg Prod.fst heq.eq
    refine ⟨T + 1, T, ht, ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      exact (divides_iff p j).2 hT0
    · intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      rw [show j + 2 + T = (j + T) + 2 by omega, divides_iff, divides_iff,
          show j + T + 1 = (j + 1) + T by omega, hs]

lemma gaps_of_period (P : ℕ → Prop) (M T : ℕ) (hT : 0 < T)
    (hM : P M) (hP : ∀ n ≥ M, P (n + T) ↔ P n) :
    (Set.ofPred P).Infinite ∧ ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K,
      Nat.nth P (i + L + 1) - Nat.nth P (i + L) =
      Nat.nth P (i + 1) - Nat.nth P i := by
  classical
  have hm (k : ℕ) : P (M + k * T) := by
    induction k with
    | zero => simpa using hM
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact (hP _ (by omega)).2 ih
  have hi : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro j
    have hj := Nat.le_mul_of_pos_right (j + 1) hT
    exact ⟨M + (j + 1) * T, hm _, by omega⟩
  let L := Nat.count P (M + T) - Nat.count P M
  have ha : Nat.count P M < Nat.count P (M + T) :=
    lt_of_lt_of_le ((Nat.count_lt_count_succ_iff).2 hM)
      (Nat.count_monotone (p := P) (by omega))
  have hc (n : ℕ) (hn : M ≤ n) : Nat.count P (n + T) = Nat.count P n + L := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [L]; omega
    | succ n hn ih =>
        rw [show n + 1 + T = (n + T) + 1 by omega, Nat.count_succ, Nat.count_succ, ih]
        simp only [hP n hn]
        omega
  have shift (i : ℕ) (hiM : M ≤ i) : Nat.nth P (i + L) = Nat.nth P i + T := by
    have le : M ≤ Nat.nth P i := le_trans hiM ((Nat.nth_strictMono hi).id_le i)
    have hit := (hP _ le).2 (Nat.nth_mem_of_infinite hi i)
    have hcount := hc _ le
    rw [Nat.count_nth_of_infinite hi] at hcount
    rw [← hcount, Nat.nth_count hit]
  refine ⟨hi, M, L, Nat.sub_pos_of_lt ha, ?_⟩
  intro i hiM
  rw [show i + L + 1 = (i + 1) + L by omega, shift _ (by omega), shift _ hiM]
  omega

end OMA.A377117

theorem OMA.A377117.primeGaps_proved : OMA.S_oeis_a377117.primeGaps := by
  intro p hp
  obtain ⟨M, T, ht, hm, hper⟩ := OMA.A377117.recurrent_hit p hp
  exact OMA.A377117.gaps_of_period _ M T ht hm hper


theorem OMA.A377117.second_gap_three : gap 3 1 = 1 := by
  have h4 : Nat.nth (fun n => 3 ∣ a n) 1 = 4 := by
    have hc : Nat.count (fun n => 3 ∣ a n) 4 = 1 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide : 3 ∣ a 4)
  have h5 : Nat.nth (fun n => 3 ∣ a n) 2 = 5 := by
    have hc : Nat.count (fun n => 3 ∣ a n) 5 = 2 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide : 3 ∣ a 5)
  change Nat.nth (fun n => 3 ∣ a n) 2 - Nat.nth (fun n => 3 ∣ a n) 1 = 1
  rw [h4, h5]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377117.main) := by
  intro h
  have wrong := h.2 3 [1, 2, 8, 9, 4] (by decide) 1
  change gap 3 1 = 2 at wrong
  rw [OMA.A377117.second_gap_three] at wrong
  contradiction
