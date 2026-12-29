import Mathlib

/- 18. (17 分) 已知橢圓 C：x²/a² + y²/b² = 1 (a > b > 0) 的左焦點為 F(−1, 0)，離心率為 1/2。

(1) 求 C 的方程；

(2) 設 O 為坐標原點，過 F 且斜率大於 0 的動直線 l 與 C 交於 P, Q 兩點，其中 Q 在第三象限，直線 PO 與 C 的另一個交點為 R。

  (i) 若 △PQR 的面積是 △PFO 的面積的 3 倍，求 l 的方程；

  (ii) 求 tan ∠PQR 的最小值。 -/

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def Pt.x (p : Pt) : ℝ := p 0
def Pt.y (p : Pt) : ℝ := p 1

noncomputable def mkPt (x y : ℝ) : Pt :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma mkPt_x (x y : ℝ) : (mkPt x y).x = x := by simp [Pt.x, mkPt]
@[simp] lemma mkPt_y (x y : ℝ) : (mkPt x y).y = y := by simp [Pt.y, mkPt]

lemma dist_eq_sqrt (p q : Pt) :
    dist p q = Real.sqrt ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, Pt.x, Pt.y]

structure Ellipse where
  a : ℝ
  b : ℝ
  hb : 0 < b
  hab : b < a

namespace Ellipse

lemma ha (E : Ellipse) : 0 < E.a := lt_trans E.hb E.hab

def eqt (E : Ellipse) : Set Pt :=
  {p : Pt | p.x ^ 2 / E.a ^ 2 + p.y ^ 2 / E.b ^ 2 = 1}

noncomputable def c (E : Ellipse) : ℝ := Real.sqrt (E.a ^ 2 - E.b ^ 2)
noncomputable def leftFocus (E : Ellipse) : Pt := mkPt (-E.c) 0
noncomputable def rightFocus (E : Ellipse) : Pt := mkPt E.c 0
noncomputable def eccentricity (E : Ellipse) : ℝ := E.c / E.a

lemma c_sq (E : Ellipse) : E.c ^ 2 = E.a ^ 2 - E.b ^ 2 :=
  Real.sq_sqrt (by nlinarith [E.hb, E.hab])

end Ellipse

/-- Shared setup from the stem of Q18. -/
structure Q18 where
  C : Ellipse
  h_focus : C.leftFocus = mkPt (-1) 0
  h_ecc : C.eccentricity = 1 / 2

/-- Q18 (1): An ellipse C with left focus F(-1, 0) and eccentricity 1/2
    has equation x²/4 + y²/3 = 1. -/
theorem q18_1 (hQ18 : Q18) :
    ∀ p : Pt, p ∈ hQ18.C.eqt ↔ p.x ^ 2 / 4 + p.y ^ 2 / 3 = 1 := by
  obtain ⟨C, h_focus, h_ecc⟩ := hQ18
  have hc : C.c = 1 := by
    have hx := congrArg Pt.x h_focus
    simp only [Ellipse.leftFocus, mkPt_x] at hx
    linarith
  have ha : C.a = 2 := by
    rw [Ellipse.eccentricity, hc] at h_ecc
    have h := (div_eq_div_iff C.ha.ne' (by norm_num)).mp h_ecc
    linarith
  have ha2 : C.a ^ 2 = 4 := by rw [ha]; norm_num
  have hb2 : C.b ^ 2 = 3 := by
    have hcsq := C.c_sq
    rw [hc, ha2] at hcsq
    norm_num at hcsq
    linarith
  intro p
  simp only [Ellipse.eqt, Set.mem_setOf_eq, ha2, hb2]

/- ========== Part 2 =========== -/

@[simp] lemma smul_x (t : ℝ) (p : Pt) : (t • p).x = t * p.x := by simp [Pt.x]
@[simp] lemma smul_y (t : ℝ) (p : Pt) : (t • p).y = t * p.y := by simp [Pt.y]
@[simp] lemma add_x (p q : Pt) : (p + q).x = p.x + q.x := rfl
@[simp] lemma add_y (p q : Pt) : (p + q).y = p.y + q.y := rfl
@[simp] lemma sub_x (p q : Pt) : (p - q).x = p.x - q.x := rfl
@[simp] lemma sub_y (p q : Pt) : (p - q).y = p.y - q.y := rfl

lemma Pt.ext_xy {p q : Pt} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  ext i; fin_cases i; exact hx; exact hy

/-- The line passing through points A and B. -/
def line (A B : Pt) : Set Pt :=
  {p : Pt | ∃ t : ℝ, p = A + t • (B - A)}

/-- The line passing through A with slope k (point-slope form). -/
def linePtSlope (A : Pt) (k : ℝ) : Set Pt :=
  {p : Pt | p.y - A.y = k * (p.x - A.x)}

lemma mem_line_F_iff (k : ℝ) (p : Pt) :
    p ∈ line (mkPt (-1) 0) (mkPt 0 k) ↔ p.y = k * (p.x + 1) := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [add_x, add_y, smul_x, smul_y, sub_x, sub_y, mkPt_x, mkPt_y]
    ring
  · intro h
    refine ⟨p.x + 1, Pt.ext_xy ?_ ?_⟩
    · simp only [add_x, smul_x, sub_x, mkPt_x]; ring
    · simp only [add_y, smul_y, sub_y, mkPt_y]; linarith

/-- Area of triangle ABC via the 2D cross-product formula. -/
noncomputable def triArea (A B C : Pt) : ℝ :=
  |(B.x - A.x) * (C.y - A.y) - (C.x - A.x) * (B.y - A.y)| / 2

/-- Slope of the line through A and B. -/
noncomputable def Pt.slope (A B : Pt) : ℝ :=
  (B.y - A.y) / (B.x - A.x)

/-- Additional givens for Q18 (2). -/
structure Q18Part2 extends Q18 where
  O : Pt
  hO : O = mkPt 0 0
  k : ℝ
  hk : 0 < k
  P : Pt
  Q : Pt
  R : Pt
  F : Pt
  hF : F = C.leftFocus
  l : Set Pt
  hl : l = linePtSlope F k
  hP : P ∈ C.eqt ∩ l
  hQ : Q ∈ C.eqt ∩ l
  hPQ : P ≠ Q
  hQ_quad : Q.x < 0 ∧ Q.y < 0
  hR : R ∈ C.eqt ∩ line P O
  hR_ne : R ≠ P

/-- Q18 (2)(i): If S_{△PQR} = 3 S_{△PFO}, then l has equation y = (√5 / 2)(x + 1). -/
theorem q18_2_i (h : Q18Part2)
    (h_area : triArea h.P h.Q h.R = 3 * triArea h.P h.F h.O) :
    ∀ p : Pt, p ∈ h.l ↔ p.y = (Real.sqrt 5 / 2) * (p.x + 1) := by
  have hC := q18_1 h.toQ18
  obtain ⟨⟨C, h_focus, _⟩, O, hO, k, hk, P, Q, R, F, hF, l, hl,
    ⟨hP_C, hP_l⟩, ⟨hQ_C, hQ_l⟩, hPQ, hQ_quad, ⟨hR_C, hR_line⟩, hR_ne⟩ := h
  dsimp only at h_area ⊢
  subst hO hF hl
  rw [h_focus] at hP_l hQ_l h_area ⊢
  -- Step 1: Central symmetry of C gives R = -P (i.e. t = 2 on line P O)
  obtain ⟨t, rfl⟩ := hR_line
  have hP_eq : P.x ^ 2 / 4 + P.y ^ 2 / 3 = 1 := (hC P).mp hP_C
  have hQ_eq : Q.x ^ 2 / 4 + Q.y ^ 2 / 3 = 1 := (hC Q).mp hQ_C
  have hR_eq : (P + t • (mkPt 0 0 - P)).x ^ 2 / 4 +
      (P + t • (mkPt 0 0 - P)).y ^ 2 / 3 = 1 := (hC _).mp hR_C
  have h1t2 : (1 - t) ^ 2 = 1 := by
    simp only [add_x, add_y, smul_x, smul_y, sub_x, sub_y, mkPt_x, mkPt_y] at hR_eq
    linear_combination hR_eq - (1 - t) ^ 2 * hP_eq
  have ht : t = 2 := by
    rcases sq_eq_one_iff.mp h1t2 with h1 | h2
    · have ht0 : t = 0 := by linarith
      exfalso; exact hR_ne (by simp [ht0])
    · linarith
  have hRx : (P + t • (mkPt 0 0 - P)).x = -P.x := by
    simp only [add_x, smul_x, sub_x, mkPt_x, ht]; ring
  have hRy : (P + t • (mkPt 0 0 - P)).y = -P.y := by
    simp only [add_y, smul_y, sub_y, mkPt_y, ht]; ring
  -- Step 2: Parametrise l as x = m * y - 1 with m = 1 / k, and get Vieta's formulas
  set m : ℝ := 1 / k
  have hmk : m * k = 1 := one_div_mul_cancel hk.ne'
  simp only [linePtSlope, Set.mem_setOf_eq, mkPt_x, mkPt_y] at hP_l hQ_l
  have hPx : P.x = m * P.y - 1 := by linear_combination -m * hP_l - (P.x + 1) * hmk
  have hQx : Q.x = m * Q.y - 1 := by linear_combination -m * hQ_l - (Q.x + 1) * hmk
  have hPy_ne_Qy : P.y ≠ Q.y := by
    intro heq
    exact hPQ (Pt.ext_xy (by rw [hPx, hQx, heq]) heq)
  have hP_quad : (3 * m ^ 2 + 4) * P.y ^ 2 - 6 * m * P.y - 9 = 0 := by
    rw [hPx] at hP_eq; linear_combination 12 * hP_eq
  have hQ_quad_eq : (3 * m ^ 2 + 4) * Q.y ^ 2 - 6 * m * Q.y - 9 = 0 := by
    rw [hQx] at hQ_eq; linear_combination 12 * hQ_eq
  have hsum : (3 * m ^ 2 + 4) * (P.y + Q.y) = 6 * m := by
    have h1 := mul_eq_zero.mp (show (P.y - Q.y) * ((3 * m ^ 2 + 4) * (P.y + Q.y) - 6 * m) = 0 by
      linear_combination hP_quad - hQ_quad_eq)
    linarith [h1.resolve_left (sub_ne_zero.mpr hPy_ne_Qy)]
  have hprod : (3 * m ^ 2 + 4) * (P.y * Q.y) = -9 := by
    have h1 := mul_eq_zero.mp (show (P.y - Q.y) * ((3 * m ^ 2 + 4) * (P.y * Q.y) + 9) = 0 by
      linear_combination Q.y * hP_quad - P.y * hQ_quad_eq)
    linarith [h1.resolve_left (sub_ne_zero.mpr hPy_ne_Qy)]
  have hPy_pos : 0 < P.y := by
    have hD_pos : 0 < 3 * m ^ 2 + 4 := by positivity
    have hPyQy_neg : P.y * Q.y < 0 := by nlinarith
    nlinarith [hQ_quad.2]
  -- Step 3: Simplify both triangle areas to get P.y = -2 * Q.y
  have harea_PFO : triArea P (mkPt (-1) 0) (mkPt 0 0) = P.y / 2 := by
    simp only [triArea, mkPt_x, mkPt_y]
    have : (-1 - P.x) * (0 - P.y) - (0 - P.x) * (0 - P.y) = P.y := by ring
    rw [this, abs_of_pos hPy_pos]
  have harea_PQR : triArea P Q (P + t • (mkPt 0 0 - P)) = P.y - Q.y := by
    simp only [triArea, hRx, hRy]
    have : (Q.x - P.x) * (-P.y - P.y) - (-P.x - P.x) * (Q.y - P.y) =
        2 * (P.y - Q.y) := by rw [hPx, hQx]; ring
    rw [this, abs_of_pos (by linarith [hQ_quad.2])]
    ring
  have hPy_eq : P.y = -2 * Q.y := by
    rw [harea_PQR, harea_PFO] at h_area
    linarith
  -- Step 4: Solve for m² = 4/5, hence k = √5 / 2, and conclude the equation of l
  have hm2 : m ^ 2 = 4 / 5 := by
    have h1 : (3 * m ^ 2 + 4) * Q.y = -6 * m := by rw [hPy_eq] at hsum; linarith
    have h2 : 2 * (3 * m ^ 2 + 4) * Q.y ^ 2 = 9 := by rw [hPy_eq] at hprod; linarith
    have h3 : 2 * ((3 * m ^ 2 + 4) * Q.y) ^ 2 = 2 * (-6 * m) ^ 2 := by rw [h1]
    have h4 : 2 * ((3 * m ^ 2 + 4) * Q.y) ^ 2 =
        (3 * m ^ 2 + 4) * (2 * (3 * m ^ 2 + 4) * Q.y ^ 2) := by ring
    rw [h4, h2] at h3
    ring_nf at h3
    linarith
  have hk2 : k ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
    have hmk2 : m ^ 2 * k ^ 2 = 1 := by rw [← mul_pow, hmk, one_pow]
    rw [hm2] at hmk2
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt 5 / 2 := by positivity
  have hk_val : k = Real.sqrt 5 / 2 := by nlinarith
  intro p
  simp only [linePtSlope, Set.mem_setOf_eq, mkPt_x, mkPt_y, hk_val, sub_zero, sub_neg_eq_add]

  