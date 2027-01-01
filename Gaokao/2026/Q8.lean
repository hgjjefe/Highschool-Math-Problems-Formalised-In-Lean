import Mathlib.Probability.Distributions.Uniform

open MeasureTheory

def S : Finset ℤ := {-2, -1, 1, 2}
def U : Finset (ℤ × ℤ × ℤ) := S ×ˢ (S ×ˢ S)
def P : ℤ × ℤ × ℤ := (1, 1, 1)
def Ω : Finset (ℤ × ℤ × ℤ) := U.erase P
def X (A : ℤ × ℤ × ℤ) : ℝ := (A.1 : ℝ) + (A.2.1 : ℝ) + (A.2.2 : ℝ)

/-- **Q8:** The expectation `E[X]` of `X(x₁, x₂, x₃) = x₁ + x₂ + x₃` under the
    uniform distribution on `Ω = U \ {P}` is `-1 / 21`. -/
theorem q8 : ∫ A, X A ∂(Measure.uniformOfFinset Ω) = -(1 / 21) := by
  have hP_mem : P ∈ U := by decide
  have hcard_U : U.card = 64 := by decide
  have hcard_Ω : Ω.card = 63 := by
    rw [Ω, Finset.card_erase_of_mem hP_mem, hcard_U]
  -- Sum of X over all 64 points of U is 0
  have hsum_U : ∑ A ∈ U, X A = 0 := by
    simp only [U, X, Finset.sum_product, Finset.sum_add_distrib]
    have hS_sum : (∑ x ∈ S, (x : ℝ)) = 0 := by simp [S]
    have h1 : ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ _x₃ ∈ S, (x₁ : ℝ) = 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := S) (t := S) (f := fun x₁ _x₃ => (x₁ : ℝ)), hS_sum,
        Finset.sum_const_zero]
    have h2 : ∑ _x₁ ∈ S, ∑ x₂ ∈ S, ∑ _x₃ ∈ S, (x₂ : ℝ) = 0 := by
      simp only [Finset.sum_comm (s := S) (t := S) (f := fun x₂ _x₃ => (x₂ : ℝ)), hS_sum,
        Finset.sum_const_zero]
    have h3 : ∑ _x₁ ∈ S, ∑ _x₂ ∈ S, ∑ x₃ ∈ S, (x₃ : ℝ) = 0 := by
      simp only [hS_sum, Finset.sum_const_zero]
    rw [h1, h2, h3]
    norm_num
  -- Remove P(1, 1, 1) where X(P) = 3, leaving sum -3 over Ω
  have hsum_Ω : ∑ A ∈ Ω, X A = -3 := by
    have h : X P + ∑ A ∈ Ω, X A = ∑ A ∈ U, X A := Finset.add_sum_erase U X hP_mem
    have hXP : X P = 3 := by simp [X, P]; norm_num
    linarith
  -- Evaluate the expectation under Measure.uniformOfFinset Ω
  rw [Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      integral_dirac, smul_eq_mul, ← Finset.mul_sum]
    rw [hcard_Ω, hsum_Ω]
    norm_num
  · intro a _
    exact (integrable_dirac (by simp)).smul_measure (by rw [hcard_Ω]; simp)