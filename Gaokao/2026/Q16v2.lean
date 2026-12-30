import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle

set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace EuclideanGeometry

/- 16.（15 分）已知在 △ABC 中，AB = 3，BC = 2√3，cos B = √3 / 3。
(1) 求 cos A；
(2) 設 D、E 兩點滿足：D 在 BA 的延長線上，DE ∥ BC，AE ⊥ AC。若 DE = √6，求 CE。-/

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- In `ℝ²`, if `u ⊥ v` (all nonzero), then `sin (∠ w u) = |cos (∠ w v)|`. -/
private lemma sin_eq_abs_cos_of_perp {u v w : Pt}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hperp : ⟪u, v⟫ = 0) :
    Real.sin (InnerProductGeometry.angle w u) = |Real.cos (InnerProductGeometry.angle w v)| := by
  have hdot : ∀ a b : Pt, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := fun a b => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, mul_comm]
  have hnsq : ∀ a : Pt, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := fun a => by
    rw [← real_inner_self_eq_norm_sq, hdot]; ring
  rw [hdot] at hperp
  have hpyth : ‖v‖ ^ 2 * ⟪w, u⟫ ^ 2 + ‖u‖ ^ 2 * ⟪w, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [hdot w u, hdot w v, hnsq u, hnsq v, hnsq w]
    linear_combination hperp *
      ((u 0 * v 0 - u 1 * v 1) * (w 0 ^ 2 - w 1 ^ 2) + 2 * (u 0 * v 1 + u 1 * v 0) * w 0 * w 1)
  have hsq : Real.sin (InnerProductGeometry.angle w u) ^ 2 =
      |Real.cos (InnerProductGeometry.angle w v)| ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle w u)
    rw [sq_abs, InnerProductGeometry.cos_angle] at *
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcos_sum : (⟪w, u⟫ / (‖w‖ * ‖u‖)) ^ 2 + (⟪w, v⟫ / (‖w‖ * ‖v‖)) ^ 2 = 1 := by
      field_simp [hnu.ne', hnv.ne', hnw.ne']
      linear_combination hpyth
    linarith
  exact (sq_eq_sq₀ (InnerProductGeometry.sin_angle_nonneg _ _) (abs_nonneg _)).mp hsq

section Q16

/- Problem setup for 2026 Gaokao National Paper 1, Q16. -/
variable {A B C : Pt}
variable (hAB : dist A B = 3)
variable (hBC : dist B C = 2 * Real.sqrt 3)
variable (hcosB : Real.cos (∠ A B C) = Real.sqrt 3 / 3)

include hAB hBC hcosB

lemma dist_AC : dist A C = 3 := by
  have hloc := EuclideanGeometry.law_cos A B C
  rw [dist_comm C B, hAB, hBC, hcosB] at hloc
  have hsq : dist A C ^ 2 = 3 ^ 2 := by linear_combination hloc
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq

/-- **Q16 (1):** `cos A = 1 / 3`. -/
theorem q16_1 : Real.cos (∠ B A C) = 1 / 3 := by
  have hloc := EuclideanGeometry.law_cos B A C
  rw [dist_comm B A, dist_comm C A, hAB, hBC, dist_AC hAB hBC hcosB] at hloc
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (hloc - 4 * hs3) / 18

/- ======= Part 2 ======== -/

lemma sin_angle_B : Real.sin (∠ A B C) = Real.sqrt 6 / 3 := by
  have h1 : Real.sin (∠ A B C) ^ 2 = (Real.sqrt 6 / 3) ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq (∠ A B C)
    rw [hcosB] at hsq
    rw [div_pow, Real.sq_sqrt (by norm_num)] at *
    linarith
  exact (sq_eq_sq₀ (InnerProductGeometry.sin_angle_nonneg _ _) (by positivity)).mp h1

/-- **Q16 (2):** If `D` lies on the extension of `BA` past `A`, `DE ∥ BC`, `AE ⊥ AC`,
    and `DE = √6`, then `CE = 3√5`. -/
theorem q16_2 (D E : Pt)
    (hD : Sbtw ℝ B A D)
    (hpar : ∃ s : ℝ, E - D = s • (C - B))
    (hperp : ⟪E - A, C - A⟫ = 0)
    (hDE : dist D E = Real.sqrt 6) :
    dist C E = 3 * Real.sqrt 5 := by
  -- Unpack Sbtw ℝ B A D into D - A = t • (A - B) with t > 0
  obtain ⟨⟨a, ⟨ha0, ha1⟩, heq⟩, hAB_ne', hAD_ne⟩ := hD
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at heq
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (by
    rintro rfl; simp at heq; exact hAB_ne' heq.symm)
  have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 (by
    rintro rfl; simp at heq; exact hAD_ne heq.symm)
  have hrel : A - B = a • (D - B) := by rw [← heq]; abel
  set t : ℝ := (1 - a) / a
  have ht : 0 < t := div_pos (by linarith) ha_pos
  have hDA : D - A = t • (A - B) := by
    have h1 : D - A = (1 - a) • (D - B) := by
      calc D - A = (D - B) - (A - B) := by abel
        _ = (1 : ℝ) • (D - B) - a • (D - B) := by rw [one_smul, hrel]
        _ = (1 - a) • (D - B) := (sub_smul 1 a (D - B)).symm
    rw [h1, hrel, smul_smul]
    congr 1
    simp only [t]
    field_simp [ha_pos.ne']
  obtain ⟨s, hED⟩ := hpar
  have hAB_ne : A - B ≠ 0 := by
    intro h0; have := hAB; rw [dist_eq_norm, h0, norm_zero] at this; norm_num at this
  have hBC_ne : C - B ≠ 0 := by
    intro h0; have := hBC; rw [dist_comm, dist_eq_norm, h0, norm_zero] at this
    exact (by positivity : (0 : ℝ) < 2 * Real.sqrt 3).ne' this.symm
  have hAC_ne : C - A ≠ 0 := by
    intro h0; have := dist_AC hAB hBC hcosB
    rw [dist_comm, dist_eq_norm, h0, norm_zero] at this; norm_num at this
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hED
    have := hDE; rw [dist_comm, dist_eq_norm, hED, norm_zero] at this
    exact (by positivity : (0 : ℝ) < Real.sqrt 6).ne' this.symm
  -- Step 1: sin (∠ A D E) = sin B = √6 / 3 (since DE ∥ BC)
  have hsin_ADE : Real.sin (∠ A D E) = Real.sqrt 6 / 3 := by
    have hcos_sq : Real.cos (∠ A D E) ^ 2 = Real.cos (∠ A B C) ^ 2 := by
      have hAD : A - D = (-t) • (A - B) := by
        calc A - D = -(D - A) := by abel
          _ = (-t) • (A - B) := by rw [hDA, neg_smul]
      rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
        hAD, hED, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [div_pow, mul_pow, sq_abs]
      have hne1 : ‖A - B‖ ≠ 0 := norm_ne_zero_iff.mpr hAB_ne
      have hne2 : ‖C - B‖ ≠ 0 := norm_ne_zero_iff.mpr hBC_ne
      field_simp [ht.ne', hs_ne, hne1, hne2]

    have hsin_sq : Real.sin (∠ A D E) ^ 2 = Real.sin (∠ A B C) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (∠ A D E), Real.sin_sq_add_cos_sq (∠ A B C)]
    rw [← sin_angle_B hAB hBC hcosB]
    exact (sq_eq_sq₀ (InnerProductGeometry.sin_angle_nonneg _ _)
      (InnerProductGeometry.sin_angle_nonneg _ _)).mp hsin_sq
  -- Step 2: sin (∠ E A D) = |cos (∠ B A C)| = 1 / 3 (since AE ⊥ AC)
  have hEA_ne : E - A ≠ 0 := by
    intro h0
    have hAB_eq : t • (A - B) = (-s) • (C - B) := by
      have h1 : E - D = (E - A) - (D - A) := by abel
      rw [h0, zero_sub, hED, hDA] at h1
      have h2 := congrArg Neg.neg h1
      simpa [neg_smul] using h2.symm
    have hcos_sq : Real.cos (∠ A B C) ^ 2 = 1 := by
      have h' : A - B = (-s / t) • (C - B) := by
        calc A - B = t⁻¹ • (t • (A - B)) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
          _ = t⁻¹ • ((-s) • (C - B)) := by rw [hAB_eq]
          _ = (-s / t) • (C - B) := by rw [smul_smul]; congr 1; ring
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
        h', real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
      simp only [div_pow, mul_pow, sq_abs]
      have hne1 : -s / t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs_ne) ht.ne'
      have hne2 : ‖C - B‖ ≠ 0 := norm_ne_zero_iff.mpr hBC_ne
      field_simp [hne1, hne2]
    rw [hcosB, div_pow, Real.sq_sqrt (by norm_num)] at hcos_sq
    norm_num at hcos_sq
  have hsin_EAD : Real.sin (∠ E A D) = 1 / 3 := by
    have hDA_ne : D - A ≠ 0 := by rw [hDA]; exact smul_ne_zero ht.ne' hAB_ne
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.angle_comm (E - A) (D - A),
      sin_eq_abs_cos_of_perp hEA_ne hAC_ne hDA_ne hperp]
    have hcos_DAC : Real.cos (InnerProductGeometry.angle (D - A) (C - A)) = -(1 / 3) := by
      have h1 : Real.cos (∠ B A C) = 1 / 3 := q16_1 hAB hBC hcosB
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle] at h1
      rw [InnerProductGeometry.cos_angle, hDA, real_inner_smul_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      have hneg : A - B = -(B - A) := by abel
      rw [hneg, inner_neg_left, norm_neg, mul_assoc t ‖B - A‖ ‖C - A‖,
        mul_div_mul_left _ _ ht.ne', neg_div, h1]
    rw [hcos_DAC]; norm_num
  -- Step 3: Law of Sines in △ADE gives AE = 6
  have hAE : dist E A = 6 := by
    have hls := EuclideanGeometry.law_sin A D E
    rw [hsin_ADE, hDE, hsin_EAD] at hls
    have hmul : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    linear_combination hmul - 3 * hls
  -- Step 4: Law of Cosines (Pythagoras) in △ACE gives CE = 3√5
  have hcos_CAE : Real.cos (∠ C A E) = 0 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
      real_inner_comm (E - A) (C - A), hperp, zero_div]
  have hloc := EuclideanGeometry.law_cos C A E
  rw [dist_comm C A, dist_AC hAB hBC hcosB, hAE, hcos_CAE] at hloc
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : dist C E ^ 2 = (3 * Real.sqrt 5) ^ 2 := by
    linear_combination hloc - 9 * hs5
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
end Q16