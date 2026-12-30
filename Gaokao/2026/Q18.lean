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
  simp only [Ellipse.eqt, Set.mem_ofPred_eq, ha2, hb2]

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
  simp only [linePtSlope, Set.mem_ofPred_eq, mkPt_x, mkPt_y] at hP_l hQ_l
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
    have hD_ne : (3 * m ^ 2 + 4 : ℝ) ≠ 0 := by positivity
    have hQy : Q.y = -6 * m / (3 * m ^ 2 + 4) := by
      rw [eq_div_iff hD_ne]
      rw [hPy_eq] at hsum; linarith
    have h2 : 2 * (3 * m ^ 2 + 4) * Q.y ^ 2 = 9 := by
      rw [hPy_eq] at hprod; linarith
    rw [hQy] at h2
    field_simp [hD_ne] at h2
    ring_nf at h2
    linarith
  have hk2 : k ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
    have hmk2 : m ^ 2 * k ^ 2 = 1 := by rw [← mul_pow, hmk, one_pow]
    rw [hm2] at hmk2
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt 5 / 2 := by positivity
  have hk_val : k = Real.sqrt 5 / 2 := by nlinarith
  intro p
  simp only [linePtSlope, Set.mem_ofPred_eq, mkPt_x, mkPt_y, hk_val, sub_zero, sub_neg_eq_add]


/- ========= Part (2)(ii) ========== -/

lemma inner_eq (u v : Pt) : @inner ℝ Pt _ u v = u.x * v.x + u.y * v.y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Pt.x, Pt.y]
  ring

lemma norm_sq_eq (u : Pt) : ‖u‖ ^ 2 = u.x ^ 2 + u.y ^ 2 := by
  have h := dist_eq_sqrt u 0
  rw [dist_zero_right] at h
  have h0x : (0 : Pt).x = 0 := rfl
  have h0y : (0 : Pt).y = 0 := rfl
  rw [h, h0x, h0y, Real.sq_sqrt (by positivity)]
  ring

/-- For two vectors u, v ∈ ℝ² with u · v > 0, tan (∠ u v) = |u × v| / (u · v). -/
lemma tan_angle_eq (u v : Pt) (hdot : 0 < u.x * v.x + u.y * v.y) :
    Real.tan (InnerProductGeometry.angle u v) =
      |u.x * v.y - u.y * v.x| / (u.x * v.x + u.y * v.y) := by
  have hu_pos : 0 < ‖u‖ := by
    by_contra h
    have h0 : ‖u‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg u)
    have hsq : u.x ^ 2 + u.y ^ 2 = 0 := by rw [← norm_sq_eq u, h0]; norm_num
    have hx : u.x = 0 := by nlinarith
    have hy : u.y = 0 := by nlinarith
    rw [hx, hy] at hdot; linarith
  have hv_pos : 0 < ‖v‖ := by
    by_contra h
    have h0 : ‖v‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg v)
    have hsq : v.x ^ 2 + v.y ^ 2 = 0 := by rw [← norm_sq_eq v, h0]; norm_num
    have hx : v.x = 0 := by nlinarith
    have hy : v.y = 0 := by nlinarith
    rw [hx, hy] at hdot; linarith
  set θ := InnerProductGeometry.angle u v
  have hcos : Real.cos θ = (u.x * v.x + u.y * v.y) / (‖u‖ * ‖v‖) := by
    rw [InnerProductGeometry.cos_angle, inner_eq]
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_le_pi u v)
  have hsin_sq : Real.sin θ ^ 2 = (|u.x * v.y - u.y * v.x| / (‖u‖ * ‖v‖)) ^ 2 := by
    have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, hcos, div_pow, div_pow, sq_abs]
    have hne : (‖u‖ * ‖v‖) ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [norm_sq_eq u, norm_sq_eq v]
    ring
  have hsin : Real.sin θ = |u.x * v.y - u.y * v.x| / (‖u‖ * ‖v‖) := by
    have hrhs : 0 ≤ |u.x * v.y - u.y * v.x| / (‖u‖ * ‖v‖) := by positivity
    nlinarith
  rw [Real.tan_eq_sin_div_cos, hsin, hcos]
  have hne1 : ‖u‖ * ‖v‖ ≠ 0 := by positivity
  field_simp [hne1, hdot.ne']

/-- Exact formula: for any configuration h : Q18Part2, tan ∠PQR = 4k + 3/k. -/
lemma tan_angle_PQR (h : Q18Part2) :
    Real.tan (EuclideanGeometry.angle h.P h.Q h.R) = 4 * h.k + 3 / h.k := by
  have hC := q18_1 h.toQ18
  obtain ⟨⟨C, h_focus, _⟩, O, hO, k, hk, P, Q, R, F, hF, l, hl,
    ⟨hP_C, hP_l⟩, ⟨hQ_C, hQ_l⟩, hPQ, hQ_quad, ⟨hR_C, hR_line⟩, hR_ne⟩ := h
  dsimp only
  subst hO hF hl
  rw [h_focus] at hP_l hQ_l
  -- Step 1: R = -P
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
  -- Step 2: Vieta's formulas with m = 1 / k
  set m : ℝ := 1 / k
  have hmk : m * k = 1 := one_div_mul_cancel hk.ne'
  simp only [linePtSlope, Set.mem_ofPred_eq, mkPt_x, mkPt_y] at hP_l hQ_l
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
  have hD_pos : 0 < 3 * m ^ 2 + 4 := by positivity
  have hPy_pos : 0 < P.y := by
    have hPyQy_neg : P.y * Q.y < 0 := by nlinarith
    nlinarith [hQ_quad.2]
  -- Step 3: Compute u = P - Q and v = R - Q
  set u : Pt := P - Q
  set v : Pt := (P + t • (mkPt 0 0 - P)) - Q
  have hux : u.x = P.x - Q.x := rfl
  have huy : u.y = P.y - Q.y := rfl
  have hvx : v.x = -(P.x + Q.x) := by simp only [v, sub_x, hRx]; ring
  have hvy : v.y = -(P.y + Q.y) := by simp only [v, sub_y, hRy]; ring
  have huy_eq : u.y = k * u.x := by
    rw [hux, huy]
    linear_combination hP_l - hQ_l
  have hux_pos : 0 < u.x := by
    have huy_pos : 0 < u.y := by linarith [hQ_quad.2]
    nlinarith
  have hvx_pos : 0 < v.x := by
    have hsum_x : (3 * m ^ 2 + 4) * v.x = 8 := by
      have : v.x = 2 - m * (P.y + Q.y) := by rw [hvx, hPx, hQx]; ring
      linear_combination (3 * m ^ 2 + 4) * this - m * hsum
    nlinarith
  -- Slope product relation: 4 * k * v.y = -3 * v.x
  have hslope_prod : 4 * k * v.y = -3 * v.x := by
    have hdiff : 3 * (P.x ^ 2 - Q.x ^ 2) + 4 * (P.y ^ 2 - Q.y ^ 2) = 0 := by
      linear_combination 12 * hP_eq - 12 * hQ_eq
    have h1 : 3 * u.x * v.x + 4 * u.y * v.y = 0 := by
      rw [hux, huy, hvx, hvy]
      linear_combination -hdiff
    have hfac : u.x * (3 * v.x + 4 * k * v.y) = 0 := by
      linear_combination h1 - 4 * v.y * huy_eq
    linarith [(mul_eq_zero.mp hfac).resolve_left hux_pos.ne']
  -- Dot product and cross product of u and v
  have hdot_eq : u.x * v.x + u.y * v.y = u.x * v.x / 4 := by
    have h4k : 4 * k * (u.x * v.x + u.y * v.y) = k * (u.x * v.x) := by
      linear_combination u.x * k * hslope_prod + 4 * k * v.y * huy_eq
    have : 4 * k * (u.x * v.x + u.y * v.y - u.x * v.x / 4) = 0 := by linear_combination h4k
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hdot_pos : 0 < u.x * v.x + u.y * v.y := by rw [hdot_eq]; positivity
  have hcross_eq : u.x * v.y - u.y * v.x = -((4 * k ^ 2 + 3) / (4 * k)) * (u.x * v.x) := by
    have h4k : 4 * k * (u.x * v.y - u.y * v.x) = -(4 * k ^ 2 + 3) * (u.x * v.x) := by
      linear_combination u.x * hslope_prod - 4 * k * v.x * huy_eq
    field_simp [hk.ne']
    linarith
  have habs_cross : |u.x * v.y - u.y * v.x| = (4 * k ^ 2 + 3) / (4 * k) * (u.x * v.x) := by
    rw [hcross_eq, neg_mul, abs_neg, abs_of_pos (by positivity)]
  -- Apply tan_angle_eq
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, tan_angle_eq u v hdot_pos,
    habs_cross, hdot_eq]
  have huv_ne : u.x * v.x ≠ 0 := by positivity
  field_simp [hk.ne', huv_ne]

/-- Lower bound: tan ∠PQR ≥ 4√3 for every valid configuration. -/
theorem q18_2_ii_ge (h : Q18Part2) :
    4 * Real.sqrt 3 ≤ Real.tan (EuclideanGeometry.angle h.P h.Q h.R) := by
  rw [tan_angle_PQR h]
  have hk := h.hk
  have hsq : 0 ≤ (2 * h.k - Real.sqrt 3) ^ 2 := sq_nonneg _
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul : 4 * Real.sqrt 3 * h.k ≤ (4 * h.k + 3 / h.k) * h.k := by
    rw [add_mul, div_mul_cancel₀ _ hk.ne']
    nlinarith
  exact le_of_mul_le_mul_right hmul hk

/-- Attainability: k = √3 / 2 achieves tan ∠PQR = 4√3. -/
theorem q18_2_ii_exists :
    ∃ h : Q18Part2, Real.tan (EuclideanGeometry.angle h.P h.Q h.R) = 4 * Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs7_gt1 : 1 < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  let C : Ellipse := ⟨2, Real.sqrt 3, hs3_pos, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hC_focus : C.leftFocus = mkPt (-1) 0 := by
    apply Pt.ext_xy
    · simp only [Ellipse.leftFocus, Ellipse.c, C, mkPt_x]
      rw [hs3, show (2 : ℝ) ^ 2 - 3 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · simp [Ellipse.leftFocus]
  have hC_ecc : C.eccentricity = 1 / 2 := by
    simp only [Ellipse.eccentricity, Ellipse.c, C]
    rw [hs3, show (2 : ℝ) ^ 2 - 3 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let k : ℝ := Real.sqrt 3 / 2
  let P : Pt := mkPt ((Real.sqrt 7 - 1) / 2) ((Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 7) / 4)
  let Q : Pt := mkPt ((-1 - Real.sqrt 7) / 2) ((Real.sqrt 3 - Real.sqrt 3 * Real.sqrt 7) / 4)
  let R : Pt := mkPt ((1 - Real.sqrt 7) / 2) (-(Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 7) / 4)
  refine ⟨{
    C := C
    h_focus := hC_focus
    h_ecc := hC_ecc
    O := mkPt 0 0
    hO := rfl
    k := k
    hk := by positivity
    P := P
    Q := Q
    R := R
    F := C.leftFocus
    hF := rfl
    l := linePtSlope C.leftFocus k
    hl := rfl
    hP := ⟨by
        simp only [Ellipse.eqt, Set.mem_ofPred_eq, C, P, mkPt_x, mkPt_y, hs3]
        ring_nf; rw [hs3, hs7]; ring
      , by
        simp only [linePtSlope, Set.mem_ofPred_eq, hC_focus, P, k, mkPt_x, mkPt_y]
        ring⟩
    hQ := ⟨by
        simp only [Ellipse.eqt, Set.mem_ofPred_eq, C, Q, mkPt_x, mkPt_y, hs3]
        ring_nf; rw [hs3, hs7]; ring
      , by
        simp only [linePtSlope, Set.mem_ofPred_eq, hC_focus, Q, k, mkPt_x, mkPt_y]
        ring⟩
    hPQ := by
      intro heq
      have hx := congrArg Pt.x heq
      simp only [P, Q, mkPt_x] at hx
      linarith
    hQ_quad := ⟨by simp only [Q, mkPt_x]; linarith, by simp only [Q, mkPt_y]; nlinarith⟩
    hR := ⟨by
        simp only [Ellipse.eqt, Set.mem_ofPred_eq, C, R, mkPt_x, mkPt_y, hs3]
        ring_nf; rw [hs3, hs7]; ring
      , ⟨2, Pt.ext_xy
        (by simp only [R, P, add_x, smul_x, sub_x, mkPt_x]; ring)
        (by simp only [R, P, add_y, smul_y, sub_y, mkPt_y]; ring)⟩⟩
    hR_ne := by
      intro heq
      have hy := congrArg Pt.y heq
      simp only [R, P, mkPt_y] at hy
      nlinarith
  }, ?_⟩
  rw [tan_angle_PQR]
  dsimp only [k]
  field_simp [hs3_pos.ne']
  nlinarith

/-- Q18 (2)(ii): The minimum value of tan ∠PQR is 4√3. -/
theorem q18_2_ii :
    IsLeast {t : ℝ | ∃ h : Q18Part2, t = Real.tan (EuclideanGeometry.angle h.P h.Q h.R)}
      (4 * Real.sqrt 3) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh⟩ := q18_2_ii_exists
    exact ⟨h, hh.symm⟩
  · rintro t ⟨h, rfl⟩
    exact q18_2_ii_ge h
  