import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-- **Q6:** If `f(x) = (x + 2) / (e^x + a)` has maximum value `1` on its domain, then `a = 1`. -/
theorem q6 (a : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x = (x + 2) / (Real.exp x + a))
    (hmax : IsGreatest (f '' {x | Real.exp x + a ≠ 0}) 1) :
    a = 1 := by
  -- Step 1: Pick `m` where `f(m) = 1`, giving `e^m + a = m + 2`
  obtain ⟨m, hden, hfm⟩ := hmax.1
  have ha_eq : Real.exp m + a = m + 2 := by
    have h := hfm
    rw [hf] at h
    linarith [(div_eq_iff hden).mp h]
  have hm_ne : m + 2 ≠ 0 := by rw [← ha_eq]; exact hden
  -- Step 2: Since the domain is open, `m` is a local maximum of `f`, so `f'(m) = 0`
  have hS_open : IsOpen {x : ℝ | Real.exp x + a ≠ 0} :=
    (isClosed_eq (Real.continuous_exp.add continuous_const) continuous_const).isOpen_compl
  have hloc : IsLocalMax f m := by
    filter_upwards [hS_open.mem_nhds hden] with x hx
    rw [hfm]
    exact hmax.2 ⟨x, hx, rfl⟩
  have hderiv : HasDerivAt f
      ((1 * (Real.exp m + a) - (m + 2) * Real.exp m) / (Real.exp m + a) ^ 2) m := by
    rw [funext hf]
    exact ((hasDerivAt_id m).add_const 2).div ((Real.hasDerivAt_exp m).add_const a) hden
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  have hnum : 1 * (Real.exp m + a) - (m + 2) * Real.exp m = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hden)
  -- Step 3: Substitute `e^m + a = m + 2` to get `(m + 2)(1 - e^m) = 0`
  have hfac : (m + 2) * (1 - Real.exp m) = 0 := by linear_combination hnum - ha_eq
  have hexp : Real.exp m = 1 := by
    have h1 : 1 - Real.exp m = 0 := (mul_eq_zero.mp hfac).resolve_left hm_ne
    linarith
  -- Step 4: Conclude `m = 0` and `a = 1`
  have hm0 : m = 0 := Real.exp_injective (by rw [hexp, Real.exp_zero])
  rw [hm0, Real.exp_zero] at ha_eq
  linarith