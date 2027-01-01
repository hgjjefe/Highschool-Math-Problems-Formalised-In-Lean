import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-- Number of pagodas in each of the 12 rows of the 108 Pagodas. -/
def a : Fin 12 → ℕ := ![1, 3, 3, 5, 5, 7, 9, 11, 13, 15, 17, 19]

/-- **Q7 (Uniqueness):** If the 12 rows are partitioned into 6 pairs whose sums form
    an arithmetic progression with common difference `d > 0`, then `d = 4`. -/
theorem q7 {d b₁ : ℕ} (hd : 0 < d)
    (σ : Fin 6 × Fin 2 ≃ Fin 12)
    (hap : ∀ k : Fin 6, a (σ (k, 0)) + a (σ (k, 1)) = b₁ + k.val * d) :
    d = 4 := by
  have ha_odd : ∀ i : Fin 12, a i % 2 = 1 := by decide
  have ha_pair_ge : ∀ i j : Fin 12, i ≠ j → 4 ≤ a i + a j := by decide
  have ha_sum : ∑ i : Fin 12, a i = 108 := by decide
  -- From k = 0, b₁ is even and b₁ ≥ 4
  have hb1_eq : a (σ (0, 0)) + a (σ (0, 1)) = b₁ := by simpa using hap 0
  have hb1_even : b₁ % 2 = 0 := by
    have h1 := ha_odd (σ (0, 0))
    have h2 := ha_odd (σ (0, 1))
    omega
  have hb1_ge : 4 ≤ b₁ := by
    have hne : σ (0, 0) ≠ σ (0, 1) := by
      intro h; exact absurd (σ.injective h) (by decide)
    have := ha_pair_ge _ _ hne
    omega
  -- Sum of all 6 pair-sums equals 108
  have hsum_eq : ∑ k : Fin 6, (a (σ (k, 0)) + a (σ (k, 1))) = 108 := by
    have h1 : ∑ p : Fin 6 × Fin 2, a (σ p) = ∑ i : Fin 12, a i := Equiv.sum_comp σ a
    rw [Fintype.sum_prod_type] at h1
    simpa only [Fin.sum_univ_two] using h1.trans ha_sum
  have hsum_ap : ∑ k : Fin 6, (b₁ + k.val * d) = 6 * b₁ + 15 * d := by
    simp [Fin.sum_univ_six]; ring
  have heq : 6 * b₁ + 15 * d = 108 := by
    rw [← hsum_ap, ← hsum_eq]
    exact Finset.sum_congr rfl (fun k _ => (hap k).symm)
  omega

/-- **Q7 (Existence):** A valid pairing achieving `d = 4` (with sums `8, 12, 16, 20, 24, 28`). -/
theorem q7_exists :
    ∃ (b₁ : ℕ) (σ : Fin 6 × Fin 2 ≃ Fin 12),
      ∀ k : Fin 6, a (σ (k, 0)) + a (σ (k, 1)) = b₁ + k.val * 4 := by
  let f : Fin 6 × Fin 2 → Fin 12
    | (0, 0) => 0 | (0, 1) => 5
    | (1, 0) => 1 | (1, 1) => 6
    | (2, 0) => 2 | (2, 1) => 8
    | (3, 0) => 3 | (3, 1) => 9
    | (4, 0) => 4 | (4, 1) => 11
    | (5, 0) => 7 | (5, 1) => 10
  let g : Fin 12 → Fin 6 × Fin 2
    | 0  => (0, 0) | 1  => (1, 0) | 2  => (2, 0) | 3  => (3, 0)
    | 4  => (4, 0) | 5  => (0, 1) | 6  => (1, 1) | 7  => (5, 0)
    | 8  => (2, 1) | 9  => (3, 1) | 10 => (5, 1) | 11 => (4, 1)
  refine ⟨8, ⟨f, g, by decide, by decide⟩, by decide⟩