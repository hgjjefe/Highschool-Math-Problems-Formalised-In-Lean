import Mathlib.Analysis.InnerProductSpace.PiL2

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def mkPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

lemma dist_sq_eq (P Q : Pt) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- Parabola `y² = 2px` (`p > 0`) and its focus `(p/2, 0)`. -/
def parabolaX (p : ℝ) : Set Pt := {P | P 1 ^ 2 = 2 * p * P 0}
noncomputable def focusX (p : ℝ) : Pt := mkPt (p / 2) 0

/-- Parabola `x² = 2py` (`p > 0`) and its focus `(0, p/2)`. -/
def parabolaY (p : ℝ) : Set Pt := {P | P 0 ^ 2 = 2 * p * P 1}
noncomputable def focusY (p : ℝ) : Pt := mkPt 0 (p / 2)

/-- **Q5:** If `C₁ : y² = 2p₁x` and `C₂ : x² = 2p₂y` (`p₁, p₂ > 0`) both pass through `(4, 8)`,
    then the distance between their foci is `√65 / 2`. -/
theorem q5 {p₁ p₂ : ℝ} (_hp₁ : 0 < p₁) (_hp₂ : 0 < p₂)
    (h₁ : mkPt 4 8 ∈ parabolaX p₁)
    (h₂ : mkPt 4 8 ∈ parabolaY p₂) :
    dist (focusX p₁) (focusY p₂) = Real.sqrt 65 / 2 := by
  have hp₁_eq : p₁ = 8 := by
    simp only [parabolaX, Set.mem_setOf_eq, mkPt] at h₁
    change (8 : ℝ) ^ 2 = 2 * p₁ * 4 at h₁
    linarith
  have hp₂_eq : p₂ = 1 := by
    simp only [parabolaY, Set.mem_setOf_eq, mkPt] at h₂
    change (4 : ℝ) ^ 2 = 2 * p₂ * 8 at h₂
    linarith
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq, hp₁_eq, hp₂_eq]
  change ((8 / 2 : ℝ) - 0) ^ 2 + (0 - (1 / 2 : ℝ)) ^ 2 = (Real.sqrt 65 / 2) ^ 2
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

