import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle

open scoped RealInnerProductSpace EuclideanGeometry

/- 16.（15 分）已知在 △ABC 中，AB = 3，BC = 2√3，cos B = √3 / 3。
(1) 求 cos A；
(2) 設 D、E 兩點滿足：D 在 BA 的延長線上，DE ∥ BC，AE ⊥ AC。若 DE = √6，求 CE。-/

abbrev Pt := EuclideanSpace ℝ (Fin 2)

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

/-- **Q16 (2):** If `D` lies on the extension of `BA` past `A`, `DE ∥ BC`, `AE ⊥ AC`,
    and `DE = √6`, then `CE = 3√5`. -/
theorem q16_2 (D E : Pt)  
    (hD : Sbtw ℝ B A D)
    (hpar : ∃ s : ℝ, E - D = s • (C - B))
    (hperp : ⟪E - A, C - A⟫ = 0)
    (hDE : dist D E = Real.sqrt 6) :
    dist C E = 3 * Real.sqrt 5 := by
  -- Extract D - A = t • (A - B) with t > 0 from Sbtw ℝ B A D
  obtain ⟨⟨a, ⟨ha0, ha1⟩, heq⟩, hAB_ne, hAD_ne⟩ := hD
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at heq
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (by
    rintro rfl; simp at heq; exact hAB_ne heq.symm)
  have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 (by
    rintro rfl; simp at heq; exact hAD_ne heq.symm)
  have hrel : A - B = a • (D - B) := by
    rw [← heq]; abel
  set t : ℝ := (1 - a) / a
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
  set u : Pt := A - B
  set w : Pt := C - B
  have hu : ‖u‖ = 3 := by rw [← dist_eq_norm, hAB]
  have hw : ‖w‖ = 2 * Real.sqrt 3 := by rw [← dist_eq_norm, dist_comm, hBC]
  have huw : ⟪u, w⟫ = 6 := by
    have hcos := hcosB
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.cos_angle, hu, hw] at hcos
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff (by positivity)] at hcos
    linear_combination hcos + 2 * hs3
  have hEA : E - A = t • u + s • w := by
    calc E - A = (D - A) + (E - D) := by abel
      _ = t • u + s • w := by rw [hDA, hED]
  -- AE ⊥ AC gives t = 2s
  have ht_eq : t = 2 * s := by
    have hv : C - A = w - u := by simp only [u, w]; abel
    rw [hEA, hv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_right u w u, inner_sub_right w w u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u w,
      hu, hw, huw] at hperp
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (-hperp + 4 * s * hs3) / 3
  -- DE = √6 gives s² = 1/2
  have hs_sq : s ^ 2 = 1 / 2 := by
    have h1 : ‖E - D‖ ^ 2 = 6 := by
      rw [← dist_eq_norm, dist_comm, hDE, Real.sq_sqrt (by norm_num)]
    rw [hED, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw] at h1
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (h1 - 4 * s ^ 2 * hs3) / 12
  -- Compute AE² = 36
  have hEA_sq : ‖E - A‖ ^ 2 = 36 := by
    rw [hEA, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      hu, hw, huw, ht_eq]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 4 * s ^ 2 * hs3 + 72 * hs_sq
  -- Law of Cosines in △ACE gives CE = 3√5
  have hcos_CAE : Real.cos (∠ C A E) = 0 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
      real_inner_comm (E - A) (C - A), hperp, zero_div]
  have hloc := EuclideanGeometry.law_cos C A E
  rw [dist_comm C A, dist_AC hAB hBC hcosB, hcos_CAE] at hloc
  have hEA_dist : dist E A * dist E A = 36 := by
    rw [dist_eq_norm, ← sq]; exact hEA_sq
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : dist C E ^ 2 = (3 * Real.sqrt 5) ^ 2 := by
    linear_combination hloc + hEA_dist - 9 * hs5
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
end Q16