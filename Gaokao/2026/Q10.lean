import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped RealInnerProductSpace EuclideanGeometry

abbrev Pt3 := EuclideanSpace ℝ (Fin 3)

/-- Orthogonal projection (foot of the perpendicular) of `P` onto line `AB`. -/
noncomputable def projLine (A B P : Pt3) : Pt3 :=
  A + (Submodule.span ℝ {B - A}).starProjection (P - A)

/-- Distance from point `P` to line `AB` (distance from `P` to its projection on `AB`). -/
noncomputable def distToLine (A B P : Pt3) : ℝ :=
  dist P (projLine A B P)

/-- Problem setup for 2026 Gaokao National Paper 1, Q10. -/
structure Q10 where
  A : Pt3
  B : Pt3
  C : Pt3
  D : Pt3
  hAB : A ≠ B
  hC_dist : distToLine A B C = 2
  hD_dist : distToLine A B D = 1
  hdihedral : InnerProductGeometry.angle (C - projLine A B C) (D - projLine A B D) = Real.pi / 3

/-! ### Basic properties of `projLine` -/

private lemma projLine_sub_mem (A B P : Pt3) :
    ∃ t : ℝ, projLine A B P - A = t • (B - A) := by
  have hmem := Submodule.starProjection_apply_mem (Submodule.span ℝ {B - A}) (P - A)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨t, by simp only [projLine, add_sub_cancel_left]; exact ht.symm⟩

private lemma sub_projLine_perp (A B P : Pt3) :
    ⟪P - projLine A B P, B - A⟫ = 0 := by
  have heq : P - projLine A B P =
      (P - A) - (Submodule.span ℝ {B - A}).starProjection (P - A) := by
    simp only [projLine]; abel
  rw [heq]
  exact Submodule.inner_left_of_mem_orthogonal
    (Submodule.subset_span rfl)
    (Submodule.sub_starProjection_mem_orthogonal _)

private lemma projLine_eq_of {A B P : Pt3} {t : ℝ}
    (hperp : ⟪P - (A + t • (B - A)), B - A⟫ = 0) :
    projLine A B P = A + t • (B - A) := by
  set K := Submodule.span ℝ {B - A}
  set q := K.starProjection (P - A)
  have hmemK : q - t • (B - A) ∈ K :=
    K.sub_mem (Submodule.starProjection_apply_mem K (P - A))
      (Submodule.smul_mem K t (Submodule.subset_span rfl))
  have h1 : (P - A) - t • (B - A) ∈ Kᗮ := by
    intro v hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have heq : (P - A) - t • (B - A) = P - (A + t • (B - A)) := by abel
    rw [heq, real_inner_smul_left, real_inner_comm (P - (A + t • (B - A))) (B - A), hperp, mul_zero]
  have hmemK_perp : q - t • (B - A) ∈ Kᗮ := by
    have heq : q - t • (B - A) = ((P - A) - t • (B - A)) - ((P - A) - q) := by abel
    rw [heq]
    exact Kᗮ.sub_mem h1 (Submodule.sub_starProjection_mem_orthogonal _)
  have hzero : q - t • (B - A) = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmemK hmemK_perp)
  exact congrArg (A + ·) (sub_eq_zero.mp hzero)
  
namespace Q10

variable (h : Q10)

lemma inner_perp : ⟪h.C - projLine h.A h.B h.C, h.D - projLine h.A h.B h.D⟫ = 1 := by
  have hcos := congrArg Real.cos h.hdihedral
  have hC : ‖h.C - projLine h.A h.B h.C‖ = 2 := by rw [← dist_eq_norm]; exact h.hC_dist
  have hD : ‖h.D - projLine h.A h.B h.D‖ = 1 := by rw [← dist_eq_norm]; exact h.hD_dist
  rw [InnerProductGeometry.cos_angle, hC, hD, Real.cos_pi_div_three] at hcos
  linarith

/-- **Q10 (B):** `CD ≥ √3`. -/
theorem q10_B : Real.sqrt 3 ≤ dist h.C h.D := by
  obtain ⟨tC, htC⟩ := projLine_sub_mem h.A h.B h.C
  obtain ⟨tD, htD⟩ := projLine_sub_mem h.A h.B h.D
  set u : Pt3 := h.B - h.A
  set c : Pt3 := h.C - projLine h.A h.B h.C
  set d : Pt3 := h.D - projLine h.A h.B h.D
  have hCD : h.C - h.D = (tC - tD) • u + (c - d) := by
    rw [sub_smul, ← htC, ← htD]; simp only [c, d]; abel
  have horth : ⟪(tC - tD) • u, c - d⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm c u, real_inner_comm d u,
      sub_projLine_perp, sub_projLine_perp]
    ring
  have hC : ‖c‖ = 2 := by rw [← dist_eq_norm]; exact h.hC_dist
  have hD : ‖d‖ = 1 := by rw [← dist_eq_norm]; exact h.hD_dist
  have hsq : 3 ≤ dist h.C h.D ^ 2 := by
    rw [dist_eq_norm, hCD, norm_add_sq_real, horth, norm_sub_sq_real, hC, hD, h.inner_perp]
    nlinarith [sq_nonneg ‖(tC - tD) • u‖]
  exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩

/-- **Q10 (C):** If `AB ⟂ CD`, then `CD ⟂ plane ABD`. -/
theorem q10_C (hperp : Submodule.span ℝ {h.B - h.A} ⟂ Submodule.span ℝ {h.C - h.D}) :
    Submodule.span ℝ {h.C - h.D} ⟂ Submodule.span ℝ {h.B - h.A, h.D - h.A} := by
  have hperp' : ⟪h.B - h.A, h.C - h.D⟫ = 0 :=
    Submodule.isOrtho_span.mp hperp rfl rfl
  obtain ⟨tC, htC⟩ := projLine_sub_mem h.A h.B h.C
  obtain ⟨tD, htD⟩ := projLine_sub_mem h.A h.B h.D
  set u : Pt3 := h.B - h.A
  set c : Pt3 := h.C - projLine h.A h.B h.C
  set d : Pt3 := h.D - projLine h.A h.B h.D
  have hCD : h.C - h.D = (tC - tD) • u + (c - d) := by
    rw [sub_smul, ← htC, ← htD]; simp only [c, d]; abel
  have ht_eq : tC = tD := by
    rw [hCD, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_sub_right, real_inner_comm c u, real_inner_comm d u,
      sub_projLine_perp, sub_projLine_perp] at hperp'
    have hu_pos : 0 < ‖u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.hAB.symm))
    nlinarith
  have hCD_eq : h.C - h.D = c - d := by rw [hCD, ht_eq, sub_self, zero_smul, zero_add]
  have hD : ‖d‖ = 1 := by rw [← dist_eq_norm]; exact h.hD_dist
  have hCD_DA : ⟪h.C - h.D, h.D - h.A⟫ = 0 := by
    have hDA : h.D - h.A = tD • u + d := by rw [← htD]; simp only [d]; abel
    rw [hCD_eq, hDA, inner_add_right, real_inner_smul_right, inner_sub_left,
      sub_projLine_perp, sub_projLine_perp, inner_sub_left, h.inner_perp,
      real_inner_self_eq_norm_sq, hD]
    ring
  rw [Submodule.isOrtho_span]
  rintro _ rfl _ (rfl | rfl)
  · rw [real_inner_comm u (h.C - h.D)]; exact hperp'
  · exact hCD_DA

end Q10

/-! ### Counterexamples for Options A and D -/

private def mkPt3 (x y z : ℝ) : Pt3 := WithLp.toLp 2 ![x, y, z]

private lemma inner_pt3 (p q : Pt3) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma norm_sq_pt3 (p : Pt3) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pt3]; ring

private lemma projLine_std (x y z : ℝ) :
    projLine (mkPt3 0 0 0) (mkPt3 0 0 1) (mkPt3 x y z) = mkPt3 0 0 z := by
  have h := projLine_eq_of (A := mkPt3 0 0 0) (B := mkPt3 0 0 1) (P := mkPt3 x y z) (t := z)
    (by rw [inner_pt3]; simp [mkPt3])
  rw [h]
  ext i; fin_cases i <;> simp [mkPt3]

private noncomputable def stdQ10 (zC zD : ℝ) : Q10 where
  A := mkPt3 0 0 0
  B := mkPt3 0 0 1
  C := mkPt3 1 (Real.sqrt 3) zC
  D := mkPt3 1 0 zD
  hAB := by
    intro h
    have := congrArg (fun p : Pt3 => p 2) h
    change (0 : ℝ) = 1 at this
    norm_num at this
  hC_dist := by
    rw [distToLine, projLine_std, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_pt3]
    simp [mkPt3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  hD_dist := by
    rw [distToLine, projLine_std, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_pt3]
    simp [mkPt3]
  hdihedral := by
    rw [projLine_std, projLine_std]
    apply Real.injOn_cos
    · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · rw [InnerProductGeometry.cos_angle, Real.cos_pi_div_three]
      have hc : ‖mkPt3 1 (Real.sqrt 3) zC - mkPt3 0 0 zC‖ = 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_pt3]
        simp [mkPt3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hd : ‖mkPt3 1 0 zD - mkPt3 0 0 zD‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_pt3]
        simp [mkPt3]
      rw [hc, hd, inner_pt3]; simp [mkPt3]

/-- **Q10 (¬A):** Taking `zC = 2, zD = 1` gives `∠CAD < 60°`. -/
theorem q10_not_A : ∃ h : Q10, ∠ h.C h.A h.D < Real.pi / 3 := by
  refine ⟨stdQ10 2 1, ?_⟩
  have hcos : Real.cos (∠ (stdQ10 2 1).C (stdQ10 2 1).A (stdQ10 2 1).D) = 3 / 4 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle]
    have hdot : ⟪(stdQ10 2 1).C - (stdQ10 2 1).A, (stdQ10 2 1).D - (stdQ10 2 1).A⟫ = 3 := by
      rw [inner_pt3]; simp [stdQ10, mkPt3]; norm_num
    have hnorm : ‖(stdQ10 2 1).C - (stdQ10 2 1).A‖ * ‖(stdQ10 2 1).D - (stdQ10 2 1).A‖ = 4 := by
      rw [← sq_eq_sq₀ (by positivity) (by norm_num), mul_pow, norm_sq_pt3, norm_sq_pt3]
      simp [stdQ10, mkPt3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hdot, hnorm]
  by_contra hle
  push Not at hle
  have hanti := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hle
  dsimp only [EuclideanGeometry.angle] at hcos
  rw [hcos, Real.cos_pi_div_three] at hanti
  linarith

/-- **Q10 (¬D):** `AB ⟂ plane ACD` does not imply `AC ⟂ AD`. -/
theorem q10_not_D :
    ∃ h : Q10,
      (Submodule.span ℝ {h.B - h.A} ⟂ Submodule.span ℝ {h.C - h.A, h.D - h.A}) ∧
      ¬ (Submodule.span ℝ {h.C - h.A} ⟂ Submodule.span ℝ {h.D - h.A}) := by
  refine ⟨stdQ10 0 0, ?_, ?_⟩
  · rw [Submodule.isOrtho_span]
    rintro _ rfl _ (rfl | rfl) <;> (rw [inner_pt3]; simp [stdQ10, mkPt3])
  · rw [Submodule.isOrtho_span]
    intro h0
    have h1 := h0 (Set.mem_singleton_self _) (Set.mem_singleton_self _)
    rw [inner_pt3] at h1
    simp [stdQ10, mkPt3] at h1