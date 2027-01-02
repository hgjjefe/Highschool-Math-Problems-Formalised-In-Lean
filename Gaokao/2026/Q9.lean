import Mathlib.Analysis.Complex.Basic

/-- **Q9:** For `z = 3 + 2i`, A, C, and D hold while B is false. -/
theorem q9 :
    let z : ℂ := 3 + 2 * Complex.I
    starRingEnd ℂ z = 3 - 2 * Complex.I ∧
    ‖z‖ ≠ 5 ∧
    z ^ 2 = 5 + 12 * Complex.I ∧
    ∃ r : ℝ, (z + 3) / (z - Complex.I) = r := by
  intro z
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- A: z̄ = 3 - 2i
    apply Complex.ext <;> simp [z]
  · -- ¬B: |z| = √13 ≠ 5
    intro h
    have hsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [h] at hsq
    simp [z, Complex.normSq_apply] at hsq
    norm_num at hsq
  · -- C: z² = 5 + 12i
    apply Complex.ext <;> simp [z, sq] <;> norm_num
  · -- D: (z + 3) / (z - i) = 2 ∈ ℝ
    refine ⟨2, ?_⟩
    have hne : z - Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [z] at hre
    rw [div_eq_iff hne]
    apply Complex.ext <;> simp [z] <;> norm_num