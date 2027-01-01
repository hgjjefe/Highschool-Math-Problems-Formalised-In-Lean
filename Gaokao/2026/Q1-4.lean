import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! ### Q1: Median of `6, 8, 4, 5, 12` is `6` -/

/-- `m` is the median of `l` if `l` has a sorted permutation `s` whose middle
    element (or average of the two middle elements) is `m`. -/
def IsMedian (l : List ℝ) (m : ℝ) : Prop :=
  ∃ s : List ℝ, l.Perm s ∧ s.Pairwise (· ≤ ·) ∧
    if s.length % 2 = 1 then
      s.getD (s.length / 2) 0 = m
    else
      (s.getD (s.length / 2 - 1) 0 + s.getD (s.length / 2) 0) / 2 = m

/-- **Q1:** The median of `6, 8, 4, 5, 12` is `6`. -/
theorem q1 : IsMedian [6, 8, 4, 5, 12] 6 := by
  refine ⟨[4, 5, 6, 8, 12], ?_, ?_, ?_⟩
  · -- `[6, 8, 4, 5, 12]` is a permutation of `[4, 5, 6, 8, 12]`
    exact (List.perm_append_comm (l₁ := [6, 8]) (l₂ := [4, 5])).append_right [12]
  · -- `[4, 5, 6, 8, 12]` is sorted
    simp; norm_num
  · -- The middle element (index 2) is `6`
    simp

/-! ### Q2: If `a, b` are non-collinear plane vectors and `2a + yb = xa - 3b`, then `x = 2, y = -3` -/

/-- **Q2:** Unique coordinates with respect to two non-collinear plane vectors. -/
theorem q2 {a b : EuclideanSpace ℝ (Fin 2)} {x y : ℝ}
    (hind : LinearIndependent ℝ ![a, b])
    (h : (2 : ℝ) • a + y • b = x • a - (3 : ℝ) • b) :
    x = 2 ∧ y = -3 := by
  have hsum : ∑ i : Fin 2, ![(2 - x), (y + 3)] i • ![a, b] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_smul, add_smul]
    calc (2 : ℝ) • a - x • a + (y • b + (3 : ℝ) • b)
        = ((2 : ℝ) • a + y • b) - (x • a - (3 : ℝ) • b) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have h0 := Fintype.linearIndependent_iff.mp hind ![(2 - x), (y + 3)] hsum
  have hx : 2 - x = 0 := h0 0
  have hy : y + 3 = 0 := h0 1
  exact ⟨by linarith, by linarith⟩

/-! ### Q3: `{sin (7π/6), cos (5π/3), tan (5π/4)} ∩ {-√3/2, -1/2, 1} = {-1/2, 1}` -/

/-- **Q3:** Set intersection with special trigonometric values. -/
theorem q3 :
    ({Real.sin (7 * Real.pi / 6), Real.cos (5 * Real.pi / 3), Real.tan (5 * Real.pi / 4)} : Set ℝ) ∩
      {-(Real.sqrt 3 / 2), -(1 / 2), 1} = {-(1 / 2), 1} := by
  have hsin : Real.sin (7 * Real.pi / 6) = -(1 / 2) := by
    have h : 7 * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_six]
  have hcos : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    have h : 5 * Real.pi / 3 = -(Real.pi / 3) + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
  have htan : Real.tan (5 * Real.pi / 4) = 1 := by
    have h : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [h, Real.tan_add_pi, Real.tan_pi_div_four]
  rw [hsin, hcos, htan]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨rfl | rfl | rfl, hB⟩
    · exact Or.inl rfl
    · rcases hB with h | h | h <;> linarith
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

/-! ### Q4: Tangent line to `y = 5x + 8 ln x` at `(1, 5)` is `y = 13x - 8` -/

/-- The tangent line to the curve `y = f x` at `(x₀, f x₀)`. -/
def tangentLine (f : ℝ → ℝ) (x₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 - f x₀ = deriv f x₀ * (p.1 - x₀)}

/-- **Q4:** The tangent line to `y = 5x + 8 ln x` at `(1, 5)` is `y = 13x - 8`. -/
theorem q4 :
    let f : ℝ → ℝ := fun x => 5 * x + 8 * Real.log x
    f 1 = 5 ∧ tangentLine f 1 = {p : ℝ × ℝ | p.2 = 13 * p.1 - 8} := by
  intro f
  have hf1 : f 1 = 5 := by simp [f, Real.log_one]
  have hderiv : HasDerivAt f 13 1 := by
    have h1 : HasDerivAt (fun x : ℝ => 5 * x) (5 * 1) 1 := (hasDerivAt_id 1).const_mul 5
    have h2 : HasDerivAt (fun x : ℝ => 8 * Real.log x) (8 * (1 : ℝ)⁻¹) 1 :=
      (Real.hasDerivAt_log (by norm_num)).const_mul 8
    convert h1.add h2 using 1
    norm_num
  refine ⟨hf1, ?_⟩
  ext ⟨x, y⟩
  simp only [tangentLine, Set.mem_setOf_eq, hf1, hderiv.deriv]
  constructor <;> intro h <;> linarith