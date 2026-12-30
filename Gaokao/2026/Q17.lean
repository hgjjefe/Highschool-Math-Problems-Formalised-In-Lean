import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- Problem setup for 2026 Gaokao National Paper 1, Q17. -/
structure Q17 (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] where
  N : ℕ
  hN : 2 ≤ N
  p : ℝ
  hp0 : 0 < p
  hp1 : p < 1
  hit : Fin N → Set Ω
  hmeas : ∀ i, MeasurableSet (hit i)
  hprob : ∀ i, μ.real (hit i) = p
  hindep : iIndepSet hit μ

namespace Q17

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (h : Q17 Ω μ)

section
open Classical

/-- `X ω` is the number of shots taken when the student stops:
    the 1-based index of the first hit, or `N` if all `N` shots miss. -/
noncomputable def X (ω : Ω) : ℕ :=
  if hex : ∃ i : Fin h.N, ω ∈ h.hit i then
    ((Finset.univ.filter (fun i : Fin h.N => ω ∈ h.hit i)).min'
      (by obtain ⟨i, hi⟩ := hex
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)).val + 1
  else
    h.N

lemma X_le (ω : Ω) : h.X ω ≤ h.N := by
  unfold X
  split_ifs with hex
  · exact Nat.succ_le_of_lt (Fin.isLt _)
  · exact le_rfl

lemma X_gt_iff {k : ℕ} (hk : k < h.N) (ω : Ω) :
    k < h.X ω ↔ ∀ i : Fin h.N, i.val < k → ω ∉ h.hit i := by
  unfold X
  split_ifs with hex
  · set S := Finset.univ.filter (fun i : Fin h.N => ω ∈ h.hit i)
    set m := S.min' (by obtain ⟨i, hi⟩ := hex
                        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    constructor
    · intro hlt i hi hmem
      have hm_le : m ≤ i :=
        Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
      have : m.val ≤ i.val := hm_le
      omega
    · intro hmiss
      have hm_mem : ω ∈ h.hit m := (Finset.mem_filter.mp (Finset.min'_mem S _)).2
      by_contra hle
      exact hmiss m (by omega) hm_mem
  · constructor
    · intro _ i _ hmem; exact hex ⟨i, hmem⟩
    · intro _; exact hk

end

lemma prob_hit (i : Fin h.N) : μ (h.hit i) = ENNReal.ofReal h.p := by
  rw [← h.hprob i, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

lemma prob_miss (i : Fin h.N) : μ (h.hit i)ᶜ = ENNReal.ofReal (1 - h.p) := by
  rw [prob_compl_eq_one_sub (h.hmeas i), h.prob_hit i, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 h.hp0.le]

lemma set_gt_eq {k : ℕ} (hk : k < h.N) :
    {ω | k < h.X ω} = ⋂ i ∈ Finset.univ.filter (fun i : Fin h.N => i.val < k), (h.hit i)ᶜ := by
  ext ω
  simp only [Set.mem_setOf_eq, h.X_gt_iff hk, Set.mem_iInter, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_compl_iff]

lemma measurableSet_gt {k : ℕ} (hk : k < h.N) :
    MeasurableSet {ω | k < h.X ω} := by
  rw [h.set_gt_eq hk]
  exact Finset.measurableSet_biInter _ (fun i _ => (h.hmeas i).compl)

/-- Core tail-probability formula in `ℝ≥0∞`: `μ {X > k} = (1 - p)^k` for `k < N`. -/
lemma prob_gt {k : ℕ} (hk : k < h.N) :
    μ {ω | k < h.X ω} = ENNReal.ofReal ((1 - h.p) ^ k) := by
  rw [h.set_gt_eq hk]
  set S := Finset.univ.filter (fun i : Fin h.N => i.val < k)
  have hmeas_gen : ∀ i ∈ S,
      MeasurableSet[MeasurableSpace.generateFrom {h.hit i}] (h.hit i)ᶜ := fun i _ =>
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (h.hit i))).compl
  have hind := h.hindep
  dsimp only [iIndepSet] at hind
  rw [(iIndep_iff (fun i => MeasurableSpace.generateFrom {h.hit i}) μ).mp h.hindep S hmeas_gen]
  have hprod : ∏ i ∈ S, μ (h.hit i)ᶜ = ∏ _i ∈ S, ENNReal.ofReal (1 - h.p) :=
    Finset.prod_congr rfl (fun i _ => h.prob_miss i)
  rw [hprod, Finset.prod_const]
  have hcard : S.card = k := by
    have hbij : S.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨j, lt_trans hj hk⟩, by simp [S, hj], rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, ← ENNReal.ofReal_pow (by linarith [h.hp1])]

lemma prob_eq_of_lt {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < h.N) :
    μ.real {ω | h.X ω = k} = h.p * (1 - h.p) ^ (k - 1) := by
  have hset : {ω | h.X ω = k} = {ω | k - 1 < h.X ω} \ {ω | k < h.X ω} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_diff]; omega
  have hsub : {ω | k < h.X ω} ⊆ {ω | k - 1 < h.X ω} := by
    intro ω hω; simp only [Set.mem_setOf_eq] at hω ⊢; omega
  have hk' : k - 1 < h.N := by omega
  rw [Measure.real_def, hset,
    measure_diff hsub (h.measurableSet_gt hkN).nullMeasurableSet (measure_ne_top μ _),
    h.prob_gt hk', h.prob_gt hkN,
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith [h.hp1]) k)]
  have hpow : (1 - h.p) ^ k = (1 - h.p) ^ (k - 1) * (1 - h.p) := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  have halg : (1 - h.p) ^ (k - 1) - (1 - h.p) ^ k = h.p * (1 - h.p) ^ (k - 1) := by
    rw [hpow]; ring
  rw [halg, ENNReal.toReal_ofReal (by have := h.hp0; have := h.hp1; positivity)]

lemma prob_eq_N : μ.real {ω | h.X ω = h.N} = (1 - h.p) ^ (h.N - 1) := by
  have hset : {ω | h.X ω = h.N} = {ω | h.N - 1 < h.X ω} := by
    ext ω; simp only [Set.mem_setOf_eq]; have := h.X_le ω; omega
  have hlt : h.N - 1 < h.N := by have := h.hN; omega
  rw [Measure.real_def, hset, h.prob_gt hlt,
    ENNReal.toReal_ofReal (pow_nonneg (by linarith [h.hp1]) _)]

/-- **Q17 (1):** Distribution of `X` when `N = 4` and `p = 1/3`. -/
theorem q17_1 (hN : h.N = 4) (hp : h.p = 1 / 3) :
    μ.real {ω | h.X ω = 1} = 1 / 3 ∧
    μ.real {ω | h.X ω = 2} = 2 / 9 ∧
    μ.real {ω | h.X ω = 3} = 4 / 27 ∧
    μ.real {ω | h.X ω = 4} = 8 / 27 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.prob_eq_of_lt (by omega) (by omega), hp]; norm_num
  · rw [h.prob_eq_of_lt (by omega) (by omega), hp]; norm_num
  · rw [h.prob_eq_of_lt (by omega) (by omega), hp]; norm_num
  · rw [← hN, h.prob_eq_N, hN, hp]; norm_num

/-- **Q17 (2)(i):** For `k ≤ N - 1`, `P(X > k) = (1 - p)^k`. -/
theorem q17_2_i {k : ℕ} (hk : k ≤ h.N - 1) :
    μ.real {ω | k < h.X ω} = (1 - h.p) ^ k := by
  have hk' : k < h.N := by have := h.hN; omega
  rw [Measure.real_def, h.prob_gt hk',
    ENNReal.toReal_ofReal (pow_nonneg (by linarith [h.hp1]) k)]

/-- **Q17 (2)(ii):** For `k + m ≤ N - 1`, `P(X > k + m | X > k) = P(X > m)`. -/
theorem q17_2_ii {k m : ℕ} (hkm : k + m ≤ h.N - 1) :
    μ[{ω | k + m < h.X ω} | {ω | k < h.X ω}] = μ {ω | m < h.X ω} := by
  have hk : k < h.N := by have := h.hN; omega
  have hm : m < h.N := by have := h.hN; omega
  have hkm' : k + m < h.N := by have := h.hN; omega
  rw [cond_apply (h.measurableSet_gt hk)]
  have hinter : {ω | k < h.X ω} ∩ {ω | k + m < h.X ω} = {ω | k + m < h.X ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; omega
  rw [hinter, h.prob_gt hk, h.prob_gt hkm', h.prob_gt hm]
  have h1p : 0 < 1 - h.p := by linarith [h.hp1]
  have hne0 : ENNReal.ofReal ((1 - h.p) ^ k) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos h1p k)).ne'
  rw [pow_add, ENNReal.ofReal_mul (pow_nonneg h1p.le k), ← mul_assoc,
    ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]

end Q17