import OMAStatements.S_oeis_a096127
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# OEIS A096127: exact factorial powers

Credit: @garrytaulu (adaptation for Left to Solve).
Original Lean proof: The Omega Institute, trureturing, GID
D5/S1/Recurrence/Invariants/FactorialSquareDivisibilityPrimePower.
Source: https://github.com/the-omega-institute/trureturing/blob/165f0153d250d4d7886b71a8041f8f0c67f0bc08/D5/S1/Recurrence/Invariants/FactorialSquareDivisibilityPrimePower.lean
Licensed under Apache-2.0. The license is reproduced below.

Changes: specialize the original equivalence to the implication stated by
A096127, omit the unused converse and the proof of divisibility at n+1,
and target the accepted Left to Solve statement directly.

For each prime p, the base-p digit sum s of a non-prime-power n is at
least 2. Carrying in a product gives s_p(n²) ≤ s². Since s ≤ n,
(s−2)(n−s) ≥ 0. Applying Legendre's formula shows that n! to the
power n+2 divides (n²)!, contradicting exactness at n+1.
-/

open scoped Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a096127.main := by
  intro n hn _ hnot
  have digitSum_mul_le (p : ℕ) (hp : p.Prime) (a b : ℕ) :
      (p.digits (a * b)).sum ≤ (p.digits a).sum * (p.digits b).sum := by
    have digitSum_add_le (x y : ℕ) :
        (p.digits (x + y)).sum ≤ (p.digits x).sum + (p.digits y).sum := by
      have hfac :
          (x !).factorization p + (y !).factorization p ≤
            ((x + y) !).factorization p := by
        have h := Nat.factorization_le_factorization_of_dvd_right
          (a := p) (Nat.factorial_mul_factorial_dvd_factorial_add x y)
          (mul_ne_zero (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero y))
          (Nat.factorial_ne_zero (x + y))
        simpa only [Nat.factorization_mul (Nat.factorial_ne_zero x)
          (Nat.factorial_ne_zero y), Finsupp.add_apply] using h
      have hx := Nat.sub_one_mul_factorization_factorial (n := x) hp
      have hy := Nat.sub_one_mul_factorization_factorial (n := y) hp
      have hxy := Nat.sub_one_mul_factorization_factorial (n := x + y) hp
      have hsx := Nat.digit_sum_le p x
      have hsy := Nat.digit_sum_le p y
      have hsxy := Nat.digit_sum_le p (x + y)
      have hx' :
          (p - 1) * (x !).factorization p + (p.digits x).sum = x := by
        omega
      have hy' :
          (p - 1) * (y !).factorization p + (p.digits y).sum = y := by
        omega
      have hxy' :
          (p - 1) * ((x + y) !).factorization p + (p.digits (x + y)).sum = x + y := by
        omega
      have hfac' :
          (p - 1) * (x !).factorization p + (p - 1) * (y !).factorization p ≤
            (p - 1) * ((x + y) !).factorization p := by
        simpa only [Nat.mul_add] using Nat.mul_le_mul_left (p - 1) hfac
      omega
    have digitSum_base_mul (x : ℕ) :
        (p.digits (p * x)).sum = (p.digits x).sum := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [Nat.digits_base_mul hp.one_lt (Nat.pos_of_ne_zero hx)]
        simp
    have digitSum_nsmul_le (k x : ℕ) :
        (p.digits (k * x)).sum ≤ k * (p.digits x).sum := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        calc
          (p.digits (k * x + x)).sum ≤
              (p.digits (k * x)).sum + (p.digits x).sum := digitSum_add_le _ _
          _ ≤ k * (p.digits x).sum + (p.digits x).sum :=
            Nat.add_le_add_right ih _
          _ = (k + 1) * (p.digits x).sum := by simp [Nat.add_mul]
    have digitSum_ofDigits_le : ∀ L : List ℕ,
        (p.digits (Nat.ofDigits p L)).sum ≤
          (L.map fun d => (p.digits d).sum).sum := by
      intro L
      induction L with
      | nil => simp
      | cons d L ih =>
        simp only [Nat.ofDigits_cons, List.map_cons, List.sum_cons]
        calc
          (p.digits (d + p * Nat.ofDigits p L)).sum ≤
              (p.digits d).sum + (p.digits (p * Nat.ofDigits p L)).sum :=
            digitSum_add_le _ _
          _ = (p.digits d).sum + (p.digits (Nat.ofDigits p L)).sum := by
            rw [digitSum_base_mul]
          _ ≤ (p.digits d).sum + (L.map fun e => (p.digits e).sum).sum :=
            Nat.add_le_add_left ih _
    calc
      (p.digits (a * b)).sum =
          (p.digits (Nat.ofDigits p ((p.digits a).map (b * ·)))).sum := by
        rw [← Nat.mul_ofDigits b, Nat.ofDigits_digits, Nat.mul_comm]
      _ ≤ (((p.digits a).map (b * ·)).map fun d => (p.digits d).sum).sum :=
        digitSum_ofDigits_le _
      _ ≤ ((p.digits a).map fun d => d * (p.digits b).sum).sum := by
        simp only [List.map_map]
        refine List.sum_le_sum fun d _ => ?_
        change (p.digits (b * d)).sum ≤ d * (p.digits b).sum
        simpa only [Nat.mul_comm d b] using digitSum_nsmul_le d b
      _ = (p.digits a).sum * (p.digits b).sum := by
        simpa using List.sum_map_mul_right (p.digits a) (fun d => d)
          (p.digits b).sum
  have digitSum_eq_one_isPrimePow (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 2 ≤ m)
      (hs : (p.digits m).sum = 1) : IsPrimePow m := by
    have ofDigits_eq_zero_of_sum_eq_zero : ∀ L : List ℕ,
        L.sum = 0 → Nat.ofDigits p L = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons d L ih =>
        simp only [List.sum_cons] at hL
        have hd : d = 0 := by omega
        have htail : L.sum = 0 := by omega
        simp [Nat.ofDigits_cons, hd, ih htail]
    have ofDigits_eq_pow_of_sum_eq_one : ∀ L : List ℕ,
        L.sum = 1 → ∃ k : ℕ, Nat.ofDigits p L = p ^ k := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons d L ih =>
        simp only [List.sum_cons] at hL
        by_cases hd : d = 0
        · subst d
          have htail : L.sum = 1 := by omega
          obtain ⟨k, hk⟩ := ih htail
          refine ⟨k + 1, ?_⟩
          rw [Nat.ofDigits_cons, zero_add, hk, pow_succ']
        · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
          have hd1 : d = 1 := by omega
          have htail : L.sum = 0 := by omega
          refine ⟨0, ?_⟩
          simp [Nat.ofDigits_cons, hd1, ofDigits_eq_zero_of_sum_eq_zero L htail]
    obtain ⟨k, hk⟩ := ofDigits_eq_pow_of_sum_eq_one (p.digits m) hs
    have hpow : p ^ k = m := hk.symm.trans (Nat.ofDigits_digits p m)
    refine (isPrimePow_nat_iff m).2 ⟨p, k, hp, ?_, hpow⟩
    by_contra hkpos
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hkpos
    subst k
    simp at hpow
    omega
  have next_dvd_of_not_prime_power (hnpp : ¬ IsPrimePow n) :
      (n !) ^ (n + 2) ∣ (n ^ 2) ! := by
    apply (Nat.factorization_prime_le_iff_dvd
      (pow_ne_zero _ (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero (n ^ 2))).mp
    intro p hp
    let s := (p.digits n).sum
    let t := (p.digits (n ^ 2)).sum
    let v := (n !).factorization p
    let w := ((n ^ 2) !).factorization p
    have hs : s ≤ n := Nat.digit_sum_le p n
    have ht0 : t ≤ n ^ 2 := Nat.digit_sum_le p (n ^ 2)
    have hn0 : n ≠ 0 := by omega
    have hdigits_ne : p.digits n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
    have hspos : 0 < s := by
      exact List.sum_pos_iff_exists_pos_nat.mpr
        ⟨_, List.getLast_mem hdigits_ne,
          Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hn0)⟩
    have hsne : s ≠ 1 := by
      intro hs1
      exact hnpp (digitSum_eq_one_isPrimePow p hp n hn hs1)
    have hs2 : 2 ≤ s := by omega
    have hmul : t ≤ s * s := by
      simpa only [pow_two, s, t] using digitSum_mul_le p hp n n
    have hsquare : s * s + 2 * n ≤ (n + 2) * s := by
      have hsub2 : s - 2 + 2 = s := Nat.sub_add_cancel hs2
      have hsubn : n - s + s = n := Nat.sub_add_cancel hs
      nlinarith [Nat.zero_le ((s - 2) * (n - s))]
    have hbound : t + 2 * n ≤ (n + 2) * s := by omega
    have hv : (p - 1) * v + s = n := by
      dsimp only [v, s]
      rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le p n)]
    have hw : (p - 1) * w + t = n ^ 2 := by
      dsimp only [w, t]
      rw [Nat.sub_one_mul_factorization_factorial hp,
        Nat.sub_add_cancel (Nat.digit_sum_le p (n ^ 2))]
    have hp0 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hbalance :
        (p - 1) * ((n + 2) * v) + (n + 2) * s =
          (p - 1) * w + (t + 2 * n) := by
      calc
        (p - 1) * ((n + 2) * v) + (n + 2) * s =
            (n + 2) * ((p - 1) * v + s) := by ring
        _ = (n + 2) * n := by rw [hv]
        _ = n ^ 2 + 2 * n := by ring
        _ = ((p - 1) * w + t) + 2 * n := by rw [hw]
        _ = (p - 1) * w + (t + 2 * n) := by omega
    have hscaled_add :
        (p - 1) * ((n + 2) * v) + (n + 2) * s ≤
          (p - 1) * w + (n + 2) * s := by
      rw [hbalance]
      exact Nat.add_le_add_left hbound _
    have hscaled : (p - 1) * ((n + 2) * v) ≤ (p - 1) * w := by
      exact Nat.le_of_add_le_add_right hscaled_add
    have hvw : (n + 2) * v ≤ w := le_of_mul_le_mul_left hscaled hp0
    simpa [Nat.factorization_pow, v, w] using hvw
  by_contra hnpp
  exact hnot (next_dvd_of_not_prime_power hnpp)

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
