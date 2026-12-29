import Mathlib

open Set

/- 19. (17 分) 已知函數 f(x) 的定義域為 ℝ，且當 x < 0 時，f(x) = 2ˣ。對任意 x₀ ∈ ℝ，定義集合 D(x₀) = {d ∈ ℝ ∣ f(x₀ + d) > f(x₀)}。

(1) 若當 x ⩾ 0 時，f(x) = 1 − x，求 D(−1)；

(2) 若 f(x) 是奇函數，f(x₁) ⩽ f(x₂)，且 x₁x₂ ≠ 0，證明：D(x₂) ⊆ D(x₁)；

(3) 設 f(x) 滿足：① 若 f(x₁) ⩽ f(x₂)，則 D(x₂) ⊆ D(x₁)；② 當 0 < x < 1 時，f(x) < f(0)。

(i) 證明：f(0) ⩾ 1；

(ii) 證明：f(x) 在區間 (0, +∞) 單調遞增。 -/

/-- The piecewise function in Q19 (1): f(x) = 2^x for x < 0, and 1 - x for x ≥ 0. -/
noncomputable def f (x : ℝ) : ℝ :=
  if x < 0 then (2 : ℝ) ^ x else 1 - x

/-- For any function g and x₀ ∈ ℝ, D g x₀ = {d ∈ ℝ | g (x₀ + d) > g x₀}. -/
def D (g : ℝ → ℝ) (x₀ : ℝ) : Set ℝ :=
  {d : ℝ | g (x₀ + d) > g x₀}

/-- Q19 (1): Show that D f (-1) = (0, 3 / 2). -/
theorem q19_1 : D f (-1) = Ioo (0 : ℝ) (3 / 2) := by
  ext d
  simp only [D, mem_ofPred_eq, mem_Ioo]
  have hf_neg_one : f (-1) = (2 : ℝ) ^ (-1 : ℝ) := ite_eq_left (by norm_num)
  rw [hf_neg_one]
  by_cases h : -1 + d < 0
  · -- Case 1: -1 + d < 0 (i.e., d < 1)
    have hfd : f (-1 + d) = (2 : ℝ) ^ (-1 + d) := ite_eq_left h
    rw [hfd, gt_iff_lt, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    constructor
    · intro hd
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hd0, _⟩
      linarith
  · -- Case 2: -1 + d ≥ 0 (i.e., d ≥ 1)
    have hfd : f (-1 + d) = 1 - (-1 + d) := ite_eq_right h
    have hpow : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [Real.rpow_neg_one]
      norm_num
    rw [hfd, hpow]
    constructor
    · intro hd
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, hd32⟩
      linarith


open Set

/-- Q19 (2): If f is odd, f(x) = 2^x for x < 0, f(x₁) ≤ f(x₂), and x₁ * x₂ ≠ 0,
    then D f x₂ ⊆ D f x₁. -/
theorem q19_2 (f : ℝ → ℝ) (x₁ x₂ : ℝ)
    (h_neg : ∀ x < 0, f x = (2 : ℝ) ^ x)
    (h_odd : ∀ x, f (-x) = -f x)
    (h12 : f x₁ ≤ f x₂)
    (hne : x₁ * x₂ ≠ 0) :
    D f x₂ ⊆ D f x₁ := by
  -- Step 1: Explicit formula on ℝ
  have hf0 : f 0 = 0 := by
    have h := h_odd 0
    rw [neg_zero] at h
    linarith
  have h_pos : ∀ x, 0 < x → f x = -((2 : ℝ) ^ (-x)) := by
    intro x hx
    have h1 : f (-x) = (2 : ℝ) ^ (-x) := h_neg (-x) (by linarith)
    have h2 : f (-x) = -f x := h_odd x
    linarith
  -- Sign iff lemmas
  have hf_pos_of_neg : ∀ x, x < 0 → 0 < f x := fun x hx => by
    rw [h_neg x hx]
    exact Real.rpow_pos_of_pos (by norm_num) x
  have hf_neg_of_pos : ∀ x, 0 < x → f x < 0 := fun x hx => by
    rw [h_pos x hx]
    have : 0 < (2 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) (-x)
    linarith
  have hf_pos_iff : ∀ x, 0 < f x ↔ x < 0 := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact iff_of_true (hf_pos_of_neg x hx) hx
    · simp [hf0]
    · exact iff_of_false (by linarith [hf_neg_of_pos x hx]) (by linarith)
  have hf_neg_iff : ∀ x, f x < 0 ↔ 0 < x := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact iff_of_false (by linarith [hf_pos_of_neg x hx]) (by linarith)
    · simp [hf0]
    · exact iff_of_true (hf_neg_of_pos x hx) hx
  have hf_nonneg_iff : ∀ x, 0 ≤ f x ↔ x ≤ 0 := fun x => by
    rw [← not_lt, ← not_lt, hf_neg_iff]
  -- Monotonicity iff lemmas on (-∞, 0) and (0, +∞)
  have hf_lt_iff_neg : ∀ {a b}, a < 0 → b < 0 → (f a < f b ↔ a < b) := by
    intro a b ha hb
    rw [h_neg a ha, h_neg b hb, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  have hf_le_iff_neg : ∀ {a b}, a < 0 → b < 0 → (f a ≤ f b ↔ a ≤ b) := by
    intro a b ha hb
    rw [h_neg a ha, h_neg b hb, Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  have hf_lt_iff_pos : ∀ {a b}, 0 < a → 0 < b → (f a < f b ↔ a < b) := by
    intro a b ha hb
    rw [h_pos a ha, h_pos b hb, neg_lt_neg_iff,
      Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2), neg_lt_neg_iff]
  have hf_le_iff_pos : ∀ {a b}, 0 < a → 0 < b → (f a ≤ f b ↔ a ≤ b) := by
    intro a b ha hb
    rw [h_pos a ha, h_pos b hb, neg_le_neg_iff,
      Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff]
  -- Step 2: Prove D f x₂ ⊆ D f x₁ by splitting on the sign of x₂
  intro d hd
  simp only [D, Set.mem_ofPred_eq, gt_iff_lt] at hd ⊢
  have ⟨hx1_ne, hx2_ne⟩ : x₁ ≠ 0 ∧ x₂ ≠ 0 := mul_ne_zero_iff.mp hne
  rcases lt_or_gt_of_ne hx2_ne with hx2_neg | hx2_pos
  · -- Case x₂ < 0: 0 < f x₂ < f (x₂ + d), so x₂ + d < 0 and 0 < d
    have hx2d_neg : x₂ + d < 0 :=
      (hf_pos_iff (x₂ + d)).mp (((hf_pos_iff x₂).mpr hx2_neg).trans hd)
    have hd_pos : 0 < d := by
      have := (hf_lt_iff_neg hx2_neg hx2d_neg).mp hd
      linarith
    rcases lt_or_gt_of_ne hx1_ne with hx1_neg | hx1_pos
    · have hx_le : x₁ ≤ x₂ := (hf_le_iff_neg hx1_neg hx2_neg).mp h12
      rw [hf_lt_iff_neg hx1_neg (by linarith)]
      linarith
    · rw [hf_lt_iff_pos hx1_pos (by linarith)]
      linarith
  · -- Case x₂ > 0: f x₁ ≤ f x₂ < 0, so x₁ > 0 and x₁ ≤ x₂
    have hx1_pos : 0 < x₁ :=
      (hf_neg_iff x₁).mp (h12.trans_lt ((hf_neg_iff x₂).mpr hx2_pos))
    have hx_le : x₁ ≤ x₂ := (hf_le_iff_pos hx1_pos hx2_pos).mp h12
    by_cases hx2d : x₂ + d ≤ 0
    · exact ((hf_neg_iff x₁).mpr hx1_pos).trans_le
        ((hf_nonneg_iff (x₁ + d)).mpr (by linarith))
    · push Not at hx2d
      have hd_pos : 0 < d := by
        have := (hf_lt_iff_pos hx2_pos hx2d).mp hd
        linarith
      rw [hf_lt_iff_pos hx1_pos (by linarith)]
      linarith


/-- Q19 (3)(i): Under conditions ① and ②, f(0) ≥ 1. -/
theorem q19_3_i (f : ℝ → ℝ)
  (h_neg : ∀ x < 0, f x = (2 : ℝ) ^ x)
  (h1 : ∀ x₁ x₂, f x₁ ≤ f x₂ → D f x₂ ⊆ D f x₁)
  (h2 : ∀ x, 0 < x → x < 1 → f x < f 0) :
  1 ≤ f 0 := by 
  by_contra hlt
  push Not at hlt
  -- Find x₂ < 0 with f 0 ≤ f x₂
  have ⟨x₂, hx2_neg, hfx2⟩ : ∃ x₂ < 0, f 0 ≤ f x₂ := by
    by_cases hf0 : f 0 ≤ 0
    · refine ⟨-1, by norm_num, ?_⟩
      rw [h_neg (-1) (by norm_num)]
      have : 0 < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      linarith
    · push Not at hf0
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hx2 : Real.log (f 0) / Real.log 2 < 0 :=
        div_neg_of_neg_of_pos (Real.log_neg hf0 hlt) hlog2
      refine ⟨Real.log (f 0) / Real.log 2, hx2, ?_⟩
      rw [h_neg _ hx2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm, div_mul_cancel₀ _ hlog2.ne', Real.exp_log hf0]
  -- By ①, D f x₂ ⊆ D f 0
  have hsub : D f x₂ ⊆ D f 0 := h1 0 x₂ hfx2
  -- Choose d = min (1 / 2) (-x₂ / 2)
  set d : ℝ := min (1 / 2) (-x₂ / 2)
  have hd_pos : 0 < d := lt_min (by norm_num) (by linarith)
  have hd_lt_one : d < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hx2d_neg : x₂ + d < 0 := by
    have : d ≤ -x₂ / 2 := min_le_right _ _
    linarith
  -- d ∈ D f x₂ since x₂ < x₂ + d < 0
  have hd_mem : d ∈ D f x₂ := by
    simp only [D, Set.mem_ofPred_eq, gt_iff_lt]
    rw [h_neg x₂ hx2_neg, h_neg (x₂ + d) hx2d_neg,
      Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    linarith
  -- Hence d ∈ D f 0, contradicting ②
  have hd_mem0 : d ∈ D f 0 := hsub hd_mem
  simp only [D, Set.mem_ofPred_eq, zero_add, gt_iff_lt] at hd_mem0
  linarith [h2 d hd_pos hd_lt_one]


/-- Q19 (3)(ii): Under conditions ① and ②, f is strictly increasing on (0, +∞). -/
theorem q19_3_ii (f : ℝ → ℝ)
    (h_neg : ∀ x < 0, f x = (2 : ℝ) ^ x)
    (h1 : ∀ x₁ x₂, f x₁ ≤ f x₂ → D f x₂ ⊆ D f x₁)
    (h2 : ∀ x, 0 < x → x < 1 → f x < f 0) :
    StrictMonoOn f (Ioi 0) := by
  -- Helper: for any c > 0, there exists y < 0 with 2^y < c
  have exists_neg_rpow_lt : ∀ {c : ℝ}, 0 < c → ∃ y < (0 : ℝ), (2 : ℝ) ^ y < c := by
    intro c hc
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    refine ⟨min (-1 : ℝ) (Real.log c / Real.log 2 - 1),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have h1' : min (-1 : ℝ) (Real.log c / Real.log 2 - 1) < Real.log c / Real.log 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h2' : (2 : ℝ) ^ (Real.log c / Real.log 2) = c := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm, div_mul_cancel₀ _ hlog2.ne', Real.exp_log hc]
    calc (2 : ℝ) ^ min (-1 : ℝ) (Real.log c / Real.log 2 - 1)
        < (2 : ℝ) ^ (Real.log c / Real.log 2) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr h1'
      _ = c := h2'
  -- Step 1: f x ≤ 0 for all x ∈ (0, 1)
  have h_unit : ∀ x, 0 < x → x < 1 → f x ≤ 0 := by
    intro x hx0 hx1
    by_contra hpos
    push Not at hpos
    obtain ⟨y, hy_neg, hy_lt⟩ := exists_neg_rpow_lt hpos
    have hfy_le : f y ≤ f x := by
      rw [h_neg y hy_neg]
      linarith
    have hmem : -x ∈ D f x := by
      simp only [D, Set.mem_ofPred_eq, gt_iff_lt, add_neg_cancel]
      exact h2 x hx0 hx1
    have hmem_y : -x ∈ D f y := h1 y x hfy_le hmem
    simp only [D, Set.mem_ofPred_eq, gt_iff_lt] at hmem_y
    rw [h_neg y hy_neg, h_neg (y + -x) (by linarith),
      Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at hmem_y
    linarith
  -- Step 2: f x ≤ 0 for all x > 0
  have h_nonpos : ∀ x, 0 < x → f x ≤ 0 := by
    intro x hx0
    by_contra hpos
    push Not at hpos
    have hx_ge1 : 1 ≤ x := by
      by_contra hlt1
      push Not at hlt1
      linarith [h_unit x hx0 hlt1]
    obtain ⟨y₂, hy2_neg, hy2_lt⟩ := exists_neg_rpow_lt hpos
    set d : ℝ := x - y₂
    have hd_mem2 : d ∈ D f y₂ := by
      simp only [D, Set.mem_ofPred_eq, gt_iff_lt]
      have : y₂ + d = x := by dsimp only [d]; ring
      rw [this, h_neg y₂ hy2_neg]
      exact hy2_lt
    set y₁ : ℝ := y₂ - x + 1 / 2
    have hy1_lt : y₁ < y₂ := by dsimp only [y₁]; linarith
    have hy1_neg : y₁ < 0 := by linarith
    have hfy12 : f y₁ ≤ f y₂ := by
      rw [h_neg y₁ hy1_neg, h_neg y₂ hy2_neg,
        Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hd_mem1 : d ∈ D f y₁ := h1 y₁ y₂ hfy12 hd_mem2
    simp only [D, Set.mem_ofPred_eq, gt_iff_lt] at hd_mem1
    have hy1d : y₁ + d = 1 / 2 := by dsimp only [y₁, d]; ring
    rw [hy1d, h_neg y₁ hy1_neg] at hd_mem1
    have hpow_pos : 0 < (2 : ℝ) ^ y₁ := Real.rpow_pos_of_pos (by norm_num) y₁
    have hhalf : f (1 / 2) ≤ 0 := h_unit (1 / 2) (by norm_num) (by norm_num)
    linarith
  -- Step 3: Strict monotonicity on (0, +∞)
  intro x₁ hx₁ x₂ hx₂ hlt
  simp only [mem_Ioi] at hx₁ hx₂
  set d : ℝ := x₂ - x₁
  set y : ℝ := -d - 1
  have hy_neg : y < 0 := by dsimp only [y, d]; linarith
  have hyd_neg : y + d < 0 := by dsimp only [y, d]; linarith
  have hfx1_le : f x₁ ≤ f y := by
    rw [h_neg y hy_neg]
    have hpow_pos : 0 < (2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) y
    linarith [h_nonpos x₁ hx₁]
  have hd_mem_y : d ∈ D f y := by
    simp only [D, Set.mem_ofPred_eq, gt_iff_lt]
    rw [h_neg y hy_neg, h_neg (y + d) hyd_neg,
      Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    dsimp only [d]
    linarith
  have hd_mem_x1 : d ∈ D f x₁ := h1 x₁ y hfx1_le hd_mem_y
  simp only [D, Set.mem_ofPred_eq, gt_iff_lt] at hd_mem_x1
  have hx1d : x₁ + d = x₂ := by dsimp only [d]; ring
  rw [hx1d] at hd_mem_x1
  exact hd_mem_x1