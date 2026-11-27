import OMAStatements.S_wp_atiyah_conjecture_on_configurations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# Matching the project factors to Eickhoff's planar normalization

For an ordered pair with positive vertical separation, each of the two
factors in the project matrix is a nonzero scalar multiple of the
corresponding normalized factor. This includes purely vertical pairs.
-/

open Polynomial
open OMA.S_wp_atiyah_conjecture_on_configurations

namespace AtiyahPlanar

noncomputable def radius (w h : ℝ) := Real.sqrt (w^2 + h^2)
noncomputable def slope (w h : ℝ) := w / (radius w h + h)
def displacement (w h : ℝ) : Fin 3 → ℝ := ![w, 0, h]

@[simp] theorem disp_zero (w h : ℝ) : displacement w h 0 = w := rfl
@[simp] theorem disp_one (w h : ℝ) : displacement w h 1 = 0 := rfl
@[simp] theorem disp_two (w h : ℝ) : displacement w h 2 = h := rfl

private theorem radius_sq (w h : ℝ) : (radius w h)^2 = w^2 + h^2 :=
  Real.sq_sqrt (by positivity)

private theorem sum_pos (w : ℝ) {h : ℝ} (hh : 0 < h) : 0 < radius w h + h :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hh

theorem forward (w : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℂ, c ≠ 0 ∧ directionFactor (displacement w h) =
      C c * (1 - C (slope w h : ℂ) * X) := by
  by_cases hw : w = 0
  · subst w
    refine ⟨1, one_ne_zero, ?_⟩
    simp [directionFactor, displacement, slope, radius, Real.sqrt_sq_eq_abs, abs_of_pos hh]
  · have hne : radius w h ≠ h := by
      intro he
      have e := radius_sq w h
      rw [he] at e
      nlinarith [sq_pos_of_ne_zero hw]
    have hp := sum_pos w hh
    have hc : w * slope w h = radius w h - h := by
      unfold slope
      field_simp [ne_of_gt hp]
      nlinarith [radius_sq w h]
    have hz : (w : ℂ) * (slope w h : ℂ) = ((radius w h - h : ℝ) : ℂ) := by exact_mod_cast hc
    refine ⟨-(w : ℂ), neg_ne_zero.mpr (by exact_mod_cast hw), ?_⟩
    simp only [directionFactor, disp_zero, disp_one, disp_two, zero_pow (by decide : 2 ≠ 0),
      add_zero, Complex.ofReal_zero, zero_mul, Complex.ofReal_sub]
    change (if radius w h = h then 1 else C ((radius w h : ℂ) - h) * X - C (w : ℂ)) = _
    rw [if_neg hne, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, hz]
    simp
    ring

theorem reverse (w : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℂ, c ≠ 0 ∧ directionFactor (displacement (-w) (-h)) =
      C c * (X + C (slope w h : ℂ)) := by
  have hp := sum_pos w hh
  have hn : radius w h ≠ -h := by linarith
  have hc : (radius w h + h) * slope w h = w := by
    unfold slope
    field_simp [ne_of_gt hp]
  have hz : ((radius w h + h : ℝ) : ℂ) * (slope w h : ℂ) = (w : ℂ) := by exact_mod_cast hc
  refine ⟨((radius w h + h : ℝ) : ℂ), by exact_mod_cast (ne_of_gt hp), ?_⟩
  simp only [directionFactor, disp_zero, disp_one, disp_two, even_two.neg_pow,
    zero_pow (by decide : 2 ≠ 0), add_zero, Complex.ofReal_zero, zero_mul,
    Complex.ofReal_neg, sub_neg_eq_add]
  change (if radius w h = -h then 1 else C ((radius w h + h : ℝ) : ℂ) * X - C (-(w : ℂ))) = _
  rw [if_neg hn, mul_add, ← C_mul, hz]
  simp


/-- Real factors along a path that scales all horizontal coordinates by t.
The branch is fixed along the positive half of this path. -/
noncomputable def realFactor (w h t : ℝ) : ℝ[X] :=
  if w = 0 ∧ 0 ≤ h then 1
  else C (radius (t*w) h - h) * X - C (t*w)

private theorem guard_iff (w h : ℝ) {t : ℝ} (ht : 0 < t) :
    radius (t*w) h = h ↔ w = 0 ∧ 0 ≤ h := by
  constructor
  · intro heq
    have hs := radius_sq (t*w) h
    rw [heq] at hs
    have hz : t*w = 0 := by nlinarith [sq_nonneg (t*w)]
    exact ⟨(mul_eq_zero.mp hz).resolve_left ht.ne', heq ▸ Real.sqrt_nonneg _⟩
  · rintro ⟨rfl, hh⟩
    simp [radius, Real.sqrt_sq_eq_abs, abs_of_nonneg hh]

theorem realFactor_map (w h : ℝ) {t : ℝ} (ht : 0 < t) :
    (realFactor w h t).map Complex.ofRealHom =
      directionFactor (displacement (t*w) h) := by
  unfold realFactor directionFactor
  simp only [disp_zero, disp_one, disp_two, zero_pow (by decide : 2 ≠ 0), add_zero,
    Complex.ofReal_zero, zero_mul]
  change _ = (if radius (t*w) h = h then 1 else _)
  by_cases hs : w = 0 ∧ 0 ≤ h
  · rw [if_pos hs, if_pos ((guard_iff w h ht).mpr hs)]
    simp
  · rw [if_neg hs, if_neg (fun he => hs ((guard_iff w h ht).mp he))]
    simp [radius]

noncomputable def realMatrix {n : ℕ} (x z : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun k i =>
  (∏ j ∈ Finset.univ.erase i, realFactor (x j - x i) (z j - z i) t).coeff k.val

def points {n : ℕ} (x z : Fin n → ℝ) (t : ℝ) (i : Fin n) : Fin 3 → ℝ :=
  displacement (t * x i) (z i)

private theorem sub_points {n : ℕ} (x z : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    points x z t j - points x z t i = displacement (t*(x j-x i)) (z j-z i) := by
  ext k
  fin_cases k <;> simp [points, mul_sub]

theorem det_matches {n : ℕ} (x z : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ((realMatrix x z t).det : ℂ) = (configurationMatrix (points x z t)).det := by
  rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1
  ext k i
  change Complex.ofRealHom ((∏ j ∈ Finset.univ.erase i, realFactor (x j-x i) (z j-z i) t).coeff k.val) = _
  rw [← Polynomial.coeff_map, Polynomial.map_prod]
  simp only [configurationMatrix, sub_points, realFactor_map _ _ ht]

private theorem continuous_coeff_factor (w h : ℝ) (k : ℕ) :
    Continuous fun t : ℝ => (realFactor w h t).coeff k := by
  unfold realFactor
  split
  · exact continuous_const
  · simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    unfold radius
    split_ifs <;> fun_prop

private theorem continuous_coeff_product {n : ℕ} (x z : Fin n → ℝ) (i : Fin n)
    (s : Finset (Fin n)) (k : ℕ) :
    Continuous fun t : ℝ => (∏ j ∈ s, realFactor (x j - x i) (z j - z i) t).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ[X]).coeff k)
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj, coeff_mul]
    exact continuous_finsetSum _ fun v _ => (continuous_coeff_factor _ _ _).mul (ih _)

theorem continuous_det {n : ℕ} (x z : Fin n → ℝ) :
    Continuous fun t : ℝ => (realMatrix x z t).det := by
  apply Continuous.matrix_det
  exact continuous_matrix fun k i => continuous_coeff_product x z i _ k.val

/-- To refute the exact published Lean statement it suffices to certify
opposite signs at two positive times for a fixed, injective height list. -/
theorem disproof_of_signs {n : ℕ} (x z : Fin n → ℝ) (hz : Function.Injective z)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hleft : (realMatrix x z a).det ≤ 0) (hright : 0 ≤ (realMatrix x z b).det) :
    ¬ (type_of% @OMA.S_wp_atiyah_conjecture_on_configurations.main) := by
  intro h
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab (continuous_det x z).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hleft, hright⟩)
  apply h n (points x z t)
    (fun i j hij => hz (congrFun hij (2 : Fin 3)))
  change (realMatrix x z t).det = 0 at heq
  rw [← det_matches x z (ha.trans_le ht.1), heq]
  norm_num


/-- Height and horizontal coordinate pairs used by both numeric verifiers. -/
def heightInt (i : Fin 66) : ℤ :=
  if i.val < 36 then (i.val : ℤ) - 35
  else if i.val = 36 then 65536 else if i.val = 37 then 69632 else 69595 + i.val

noncomputable def height66 (i : Fin 66) : ℝ := heightInt i

def horizontal66 (i : Fin 66) : ℝ :=
  if i.val = 36 then 4096 else if i.val = 37 then 131072 else 0

private theorem injective66 : Function.Injective height66 := by
  have hm : StrictMono heightInt := by
    intro i j hij
    change i.val < j.val at hij
    unfold heightInt
    split_ifs <;> omega
  intro i j he
  apply hm.injective
  change ((heightInt i : ℝ) = (heightInt j : ℝ)) at he
  exact_mod_cast he

/-- Exactly two explicit closed inequalities, independently certified with Arb
in check_raw_arb.py, remain inputs to this kernel-checked implication. -/
theorem disproof66
    (ha : (realMatrix horizontal66 height66 (1/2)).det ≤ 0)
    (hb : 0 ≤ (realMatrix horizontal66 height66 1).det) :
    ¬ (type_of% @OMA.S_wp_atiyah_conjecture_on_configurations.main) :=
  disproof_of_signs _ _ injective66 (by norm_num) (by norm_num) ha hb

end AtiyahPlanar
