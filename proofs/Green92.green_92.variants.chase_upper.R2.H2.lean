import OMAReductions.R_Green92_green_92_variants_chase_upper_R2
import Mathlib

-- Credit: @garrytaulu
-- The counting argument follows the finite-mask fiber identity used in the project's Chase lower-bound reduction.

namespace ChaseDecoder

open Finset Green92
open scoped Classical

private lemma outcome_law {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (m : ℕ) (event : Finset (Fin m → B)) :
    ((univ.filter fun masks : Fin m → A => (fun j => f (masks j)) ∈ event).card : ℝ) /
      Fintype.card (Fin m → A) =
      ∑ w ∈ event, ∏ j, ((univ.filter fun a => f a = w j).card : ℝ) / Fintype.card A := by
  classical
  have fiber (w : Fin m → B) :
      (univ.filter fun masks : Fin m → A => (fun j => f (masks j)) = w) =
        Fintype.piFinset (fun j => univ.filter fun a => f a = w j) := by
    ext masks
    simp [funext_iff]
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m → A)) event
    (fun masks j => f (masks j))
  simp_rw [fiber, Fintype.card_piFinset] at count
  rw [← count, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  rw [← div_eq_mul_inv, Nat.cast_prod, Finset.prod_div_distrib]
  simp

private lemma pointwise_loss {X : Type*} [Fintype X] (L : X → ℝ)
    (hn : ∀ y, 0 ≤ L y) (winner x : X) (best : ∀ y, L y ≤ L winner) :
    (if winner = x then 0 else L x) ≤
      ∑ y ∈ univ.erase x, Real.sqrt (L x) * Real.sqrt (L y) := by
  classical
  split_ifs with h
  · exact sum_nonneg fun y _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · calc
      L x = Real.sqrt (L x) * Real.sqrt (L x) := (Real.mul_self_sqrt (hn x)).symm
      _ ≤ Real.sqrt (L x) * Real.sqrt (L winner) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (best x)) (Real.sqrt_nonneg _)
      _ ≤ _ := single_le_sum
        (f := fun y => Real.sqrt (L x) * Real.sqrt (L y))
        (fun y _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mem_erase.mpr ⟨h, mem_univ _⟩)

end ChaseDecoder

open Finset Green92
open scoped Classical

theorem OMA.solution : OMA.R_Green92_green_92_variants_chase_upper_R2.H2 := by
  classical
  intro n m
  let masks := (univ : Finset (Finset (Fin n)))
  let p (x : Fin n → Bool) (w : List Bool) : ℝ :=
    ((masks.filter fun s => Green92.trace x s = w).card : ℝ) / masks.card
  let L (x : Fin n → Bool) (w : Fin m → List Bool) := ∏ j, p x (w j)
  have p0 (x w) : 0 ≤ p x w := by dsimp [p]; positivity
  have L0 (x w) : 0 ≤ L x w := prod_nonneg fun j _ => p0 _ _
  have maximize (w : Fin m → List Bool) :=
    exists_max_image univ (fun x => L x w) univ_nonempty
  choose decode _ best using maximize
  refine ⟨decode, fun x => ?_⟩
  let T := masks.image (Green92.trace x)
  let f (s : Finset (Fin n)) : T := ⟨Green92.trace x s, mem_image_of_mem _ (mem_univ _)⟩
  let raw (w : Fin m → T) : Fin m → List Bool := fun j => (w j).val
  let bad := univ.filter fun w : Fin m → T => decode (raw w) ≠ x
  have fiber (w : T) :
      (univ.filter fun s => f s = w).card = (masks.filter fun s => Green92.trace x s = w.val).card := by
    congr 1
    ext s
    simp [masks, f, Subtype.ext_iff]
  have hbad := ChaseDecoder.outcome_law f m bad
  simp_rw [fiber] at hbad
  have mass : 1 - successProb decode x = ∑ w ∈ bad, L x (raw w) := by
    have hcnt := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Finset (Fin n))))
      (fun s => decode (fun j => Green92.trace x (s j)) = x)
    have den : (0 : ℝ) < Fintype.card (Fin m → Finset (Fin n)) := by exact_mod_cast Fintype.card_pos
    have split :
        ((univ.filter fun s : Fin m → Finset (Fin n) => decode (fun j => Green92.trace x (s j)) = x).card : ℝ) +
        ((univ.filter fun s : Fin m → Finset (Fin n) => decode (fun j => Green92.trace x (s j)) ≠ x).card : ℝ) =
          Fintype.card (Fin m → Finset (Fin n)) := by exact_mod_cast hcnt
    have e : 1 - successProb decode x =
        ((univ.filter fun s : Fin m → Finset (Fin n) => decode (fun j => Green92.trace x (s j)) ≠ x).card : ℝ) /
          Fintype.card (Fin m → Finset (Fin n)) := by
      unfold successProb
      rw [sub_div' den.ne', div_left_inj' den.ne']
      linarith
    rw [e]
    simpa [bad, f, raw, L, p, masks] using hbad
  have loss : (∑ w ∈ bad, L x (raw w)) ≤
      ∑ y ∈ univ.erase x, ∑ w : Fin m → T,
        Real.sqrt (L x (raw w)) * Real.sqrt (L y (raw w)) := by
    rw [sum_comm]
    simp only [bad, sum_filter]
    apply sum_le_sum
    intro w _
    have point := ChaseDecoder.pointwise_loss (fun y => L y (raw w))
      (fun y => L0 y _) (decode (raw w)) x (fun y => best _ y (mem_univ _))
    by_cases same : decode (raw w) = x <;> simpa [same] using point
  have tensor (y : Fin n → Bool) :
      (∑ w : Fin m → T, Real.sqrt (L x (raw w)) * Real.sqrt (L y (raw w))) =
        (∑ a ∈ T, Real.sqrt (p x a) * Real.sqrt (p y a)) ^ m := by
    rw [← Finset.sum_coe_sort T]
    rw [Fintype.sum_pow]
    apply sum_congr rfl
    intro w _
    dsimp only [L, raw]
    rw [Real.sqrt_prod univ (fun j _ => p0 x _), Real.sqrt_prod univ (fun j _ => p0 y _),
      prod_mul_distrib]
  simp_rw [tensor] at loss
  change 1 - (∑ y ∈ univ.erase x, (∑ a ∈ T, Real.sqrt (p x a) * Real.sqrt (p y a)) ^ m) ≤ _
  linarith only [mass, loss]
