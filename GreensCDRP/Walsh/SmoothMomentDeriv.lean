module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-!
# W8a: two derivatives of a regularized `p`-th moment

Interface of helper item W8a (Run 035 plan, revision 2.1, §4.2; 2-smoothness of `L^p`, part 1).
Let `p ≥ 2`, `ε > 0`, `a, d ∈ L^p(P)` on a finite measure space, `X_u = a + u d` and
`h(u) = ∫ (X_u² + ε)^{p/2} dP`. The integrands of `h`, of

`h'(u) = ∫ p (X_u² + ε)^{p/2 - 1} X_u d dP` and
`h''(u) = ∫ p ((p - 2) (X_u² + ε)^{p/2 - 2} X_u² + (X_u² + ε)^{p/2 - 1}) d² dP`

are integrable, and `h`, `h'` have these derivatives at every `u` (differentiation under the
integral, dominated). The derivative declaration states, in its own conclusion, the integrability
of every integrand whose Bochner integral it writes: those of `h` and `h'` at every `v`, that of
`h''` at `u`.
-/

public section

namespace GreensCDRP

open MeasureTheory

private theorem scalar_bounds (p ε x d T : ℝ) (hp : 2 ≤ p) (hε : 0 < ε)
    (hT : 0 < T) (hx : |x| + ε + 1 ≤ T) (hd : |d| ≤ T) :
    |(x ^ 2 + ε) ^ (p / 2)| ≤ T ^ p ∧
    |p * (x ^ 2 + ε) ^ (p / 2 - 1) * x * d| ≤ p * T ^ p ∧
    |p * ((p - 2) * (x ^ 2 + ε) ^ (p / 2 - 2) * x ^ 2 +
      (x ^ 2 + ε) ^ (p / 2 - 1)) * d ^ 2| ≤ p * (p - 1) * T ^ p := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have hq : 0 ≤ p / 2 - 1 := by linarith
  have hB : 0 < x ^ 2 + ε := by positivity
  have hxT : |x| ≤ T := by linarith
  have hBT : x ^ 2 + ε ≤ T ^ 2 := by
    have habs := abs_nonneg x
    have hs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hpow (r : ℝ) (hr : 0 ≤ r) :
      (x ^ 2 + ε) ^ r ≤ T ^ (2 * r) := by
    calc
      (x ^ 2 + ε) ^ r ≤ (T ^ 2) ^ r := Real.rpow_le_rpow hB.le hBT hr
      _ = T ^ (2 * r) := by rw [Real.rpow_mul hT.le, Real.rpow_two]
  have hpow0 : (x ^ 2 + ε) ^ (p / 2) ≤ T ^ p := by
    convert hpow (p / 2) (by linarith) using 1
    congr 1
    ring
  have hpow1 : (x ^ 2 + ε) ^ (p / 2 - 1) ≤ T ^ (p - 2) := by
    convert hpow (p / 2 - 1) hq using 1
    congr 1
    ring
  have hmul : T ^ (p - 2) * T ^ 2 = T ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_add hT]
    congr 1
    ring
  have hxd : |x| * |d| ≤ T ^ 2 := by
    calc
      |x| * |d| ≤ T * T := mul_le_mul hxT hd (abs_nonneg _) hT.le
      _ = T ^ 2 := by ring
  have hd2 : d ^ 2 ≤ T ^ 2 := by nlinarith [sq_abs d, abs_nonneg d]
  have hlow : (x ^ 2 + ε) ^ (p / 2 - 2) * x ^ 2 ≤
      (x ^ 2 + ε) ^ (p / 2 - 1) := by
    calc
      (x ^ 2 + ε) ^ (p / 2 - 2) * x ^ 2 ≤
          (x ^ 2 + ε) ^ (p / 2 - 2) * (x ^ 2 + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hB.le _)
      _ = (x ^ 2 + ε) ^ (p / 2 - 1) := by
        rw [← Real.rpow_add_one hB.ne']
        congr 1
        ring
  have hinner : (p - 2) * (x ^ 2 + ε) ^ (p / 2 - 2) * x ^ 2 +
      (x ^ 2 + ε) ^ (p / 2 - 1) ≤ (p - 1) * T ^ (p - 2) := by
    calc
      _ ≤ (p - 2) * (x ^ 2 + ε) ^ (p / 2 - 1) +
          (x ^ 2 + ε) ^ (p / 2 - 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hp)]
      _ = (p - 1) * (x ^ 2 + ε) ^ (p / 2 - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rwa [abs_of_nonneg (Real.rpow_nonneg hB.le _)]
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0,
      abs_of_nonneg (Real.rpow_nonneg hB.le _)]
    calc
      _ = p * ((x ^ 2 + ε) ^ (p / 2 - 1) * (|x| * |d|)) := by ring
      _ ≤ p * (T ^ (p - 2) * T ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow1 hxd (by positivity) (by positivity)) hp0
      _ = _ := by rw [hmul]
  · rw [abs_of_nonneg (by positivity : 0 ≤ p * ((p - 2) *
      (x ^ 2 + ε) ^ (p / 2 - 2) * x ^ 2 +
      (x ^ 2 + ε) ^ (p / 2 - 1)) * d ^ 2)]
    calc
      _ ≤ p * ((p - 1) * T ^ (p - 2)) * T ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinner hp0) hd2
          (sq_nonneg _) (by positivity)
      _ = p * (p - 1) * (T ^ (p - 2) * T ^ 2) := by ring
      _ = _ := by rw [hmul]

private theorem envelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (p ε K : ℝ) (hp : 2 ≤ p) (hε : 0 < ε) (hK : 1 ≤ K)
    (a d : Ω → ℝ) (ha : MemLp a (ENNReal.ofReal p) P)
    (hd : MemLp d (ENNReal.ofReal p) P) :
    Integrable (fun ω => (|a ω| + K * |d ω| + ε + 1) ^ p) P ∧
    ∀ v : ℝ, |v| ≤ K → ∀ ω,
      |((a ω + v * d ω) ^ 2 + ε) ^ (p / 2)| ≤
        (|a ω| + K * |d ω| + ε + 1) ^ p ∧
      |p * ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 1) *
        (a ω + v * d ω) * d ω| ≤ p * (|a ω| + K * |d ω| + ε + 1) ^ p ∧
      |p * ((p - 2) * ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 2) *
        (a ω + v * d ω) ^ 2 + ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 1)) *
        d ω ^ 2| ≤ p * (p - 1) * (|a ω| + K * |d ω| + ε + 1) ^ p := by
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hT : MemLp (fun ω => |a ω| + K * |d ω| + ε + 1) (ENNReal.ofReal p) P := by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using!
      ((ha.norm.add (hd.norm.const_mul K)).add (memLp_const ε)).add (memLp_const 1)
  constructor
  · convert hT.integrable_norm_rpow' using 1
    ext ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ |a ω| + K * |d ω| + ε + 1), ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
  · intro v hv ω
    have hx : |a ω + v * d ω| ≤ |a ω| + K * |d ω| := by
      calc
        _ ≤ |a ω| + |v * d ω| := abs_add_le _ _
        _ = |a ω| + |v| * |d ω| := by rw [abs_mul]
        _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hv (abs_nonneg (d ω)))
    apply scalar_bounds p ε (a ω + v * d ω) (d ω)
      (|a ω| + K * |d ω| + ε + 1) hp hε
    · positivity
    · linarith
    · nlinarith [abs_nonneg (a ω), abs_nonneg (d ω)]

private theorem point_derivs (p ε a d u : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun v => ((a + v * d) ^ 2 + ε) ^ (p / 2))
      (p * ((a + u * d) ^ 2 + ε) ^ (p / 2 - 1) * (a + u * d) * d) u ∧
    HasDerivAt (fun v => p * ((a + v * d) ^ 2 + ε) ^ (p / 2 - 1) *
      (a + v * d) * d)
      (p * ((p - 2) * ((a + u * d) ^ 2 + ε) ^ (p / 2 - 2) * (a + u * d) ^ 2 +
        ((a + u * d) ^ 2 + ε) ^ (p / 2 - 1)) * d ^ 2) u := by
  have hx : HasDerivAt (fun v : ℝ => a + v * d) d u := by
    simpa only [one_mul, id_eq] using! ((hasDerivAt_id u).mul_const d).const_add a
  have hB : HasDerivAt (fun v : ℝ => (a + v * d) ^ 2 + ε)
      (2 * (a + u * d) * d) u := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (hx.pow 2).add_const ε
  have hne : (a + u * d) ^ 2 + ε ≠ 0 := ne_of_gt (by positivity)
  constructor
  · convert! hB.rpow_const (p := p / 2) (Or.inl hne) using 1
    ring
  · convert! (((hB.rpow_const (p := p / 2 - 1) (Or.inl hne)).const_mul p).mul hx).mul_const d using 1
    have he : p / 2 - 1 - 1 = p / 2 - 2 := by ring
    rw [he]
    ring

/-- W8a, integrability of the integrands of `h`, `h'` and `h''` at `u`. -/
theorem integrable_rpow_sq_add_mul_derivs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (p : ℝ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) (a d : Ω → ℝ)
    (ha : MemLp a (ENNReal.ofReal p) P) (hd : MemLp d (ENNReal.ofReal p) P) (u : ℝ) :
    Integrable (fun ω => ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2)) P ∧
      Integrable (fun ω => p * ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 1) *
        (a ω + u * d ω) * d ω) P ∧
      Integrable (fun ω => p * ((p - 2) * ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 2) *
        (a ω + u * d ω) ^ 2 + ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 1)) * d ω ^ 2) P := by
  have ham := ha.aestronglyMeasurable.aemeasurable
  have hdm := hd.aestronglyMeasurable.aemeasurable
  obtain ⟨hI, hbound⟩ := envelope P p ε (|u| + 1) hp hε
    (by nlinarith [abs_nonneg u]) a d ha hd
  have hb := hbound u (by linarith [abs_nonneg u])
  refine ⟨hI.mono' ?_ ?_, (hI.const_mul p).mono' ?_ ?_,
    (hI.const_mul (p * (p - 1))).mono' ?_ ?_⟩
  · exact (show AEMeasurable _ P from by fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using (hb ω).1
  · exact (show AEMeasurable _ P from by fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using (hb ω).2.1
  · exact (show AEMeasurable _ P from by fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using (hb ω).2.2

/-- W8a, derivatives: the integrands of `h` and `h'` are integrable at every `v` and that of `h''`
at `u`; `h` has derivative `h'(u)` and `h'` has derivative `h''(u)` at `u`. -/
theorem hasDerivAt_integral_rpow_sq_add_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (p : ℝ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) (a d : Ω → ℝ)
    (ha : MemLp a (ENNReal.ofReal p) P) (hd : MemLp d (ENNReal.ofReal p) P) (u : ℝ) :
    ((∀ v : ℝ, Integrable (fun ω => ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2)) P) ∧
      (∀ v : ℝ, Integrable (fun ω => p * ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 1) *
        (a ω + v * d ω) * d ω) P) ∧
      Integrable (fun ω => p * ((p - 2) * ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 2) *
        (a ω + u * d ω) ^ 2 + ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 1)) * d ω ^ 2) P) ∧
    HasDerivAt (fun v => ∫ ω, ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2) ∂P)
        (∫ ω, p * ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 1) * (a ω + u * d ω) * d ω ∂P) u ∧
      HasDerivAt (fun v => ∫ ω, p * ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 1) *
          (a ω + v * d ω) * d ω ∂P)
        (∫ ω, p * ((p - 2) * ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 2) * (a ω + u * d ω) ^ 2 +
          ((a ω + u * d ω) ^ 2 + ε) ^ (p / 2 - 1)) * d ω ^ 2 ∂P) u := by
  have hInt (v : ℝ) := integrable_rpow_sq_add_mul_derivs P p hp ε hε a d ha hd v
  refine ⟨⟨fun v => (hInt v).1, fun v => (hInt v).2.1, (hInt u).2.2⟩, ?_, ?_⟩
  · obtain ⟨hI, hbound⟩ := envelope P p ε (|u| + 1) hp hε
      (by nlinarith [abs_nonneg u]) a d ha hd
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball u 1)
      (F' := fun v ω => p * ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 1) *
        (a ω + v * d ω) * d ω)
      (bound := fun ω => p * (|a ω| + (|u| + 1) * |d ω| + ε + 1) ^ p)
      (Metric.ball_mem_nhds u zero_lt_one)
      (Filter.Eventually.of_forall fun v => (hInt v).1.aestronglyMeasurable)
      (hInt u).1 (hInt u).2.1.aestronglyMeasurable ?_ (hI.const_mul p) ?_).2
    · refine Filter.Eventually.of_forall fun ω v hv => ?_
      have hv' : |v - u| < 1 := by
        simpa only [Metric.mem_ball, Real.dist_eq] using hv
      have hvK : |v| ≤ |u| + 1 := by
        calc
          |v| = |(v - u) + u| := by congr 1; ring
          _ ≤ |v - u| + |u| := abs_add_le _ _
          _ ≤ |u| + 1 := by linarith
      simpa only [Real.norm_eq_abs] using (hbound v hvK ω).2.1
    · exact Filter.Eventually.of_forall fun ω v _ => (point_derivs p ε (a ω) (d ω) v hε).1
  · obtain ⟨hI, hbound⟩ := envelope P p ε (|u| + 1) hp hε
      (by nlinarith [abs_nonneg u]) a d ha hd
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball u 1)
      (F' := fun v ω => p * ((p - 2) * ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 2) *
        (a ω + v * d ω) ^ 2 + ((a ω + v * d ω) ^ 2 + ε) ^ (p / 2 - 1)) * d ω ^ 2)
      (bound := fun ω => (p * (p - 1)) * (|a ω| + (|u| + 1) * |d ω| + ε + 1) ^ p)
      (Metric.ball_mem_nhds u zero_lt_one)
      (Filter.Eventually.of_forall fun v => (hInt v).2.1.aestronglyMeasurable)
      (hInt u).2.1 (hInt u).2.2.aestronglyMeasurable ?_
      (hI.const_mul (p * (p - 1))) ?_).2
    · refine Filter.Eventually.of_forall fun ω v hv => ?_
      have hv' : |v - u| < 1 := by
        simpa only [Metric.mem_ball, Real.dist_eq] using hv
      have hvK : |v| ≤ |u| + 1 := by
        calc
          |v| = |(v - u) + u| := by congr 1; ring
          _ ≤ |v - u| + |u| := abs_add_le _ _
          _ ≤ |u| + 1 := by linarith
      simpa only [Real.norm_eq_abs] using (hbound v hvK ω).2.2
    · exact Filter.Eventually.of_forall fun ω v _ => (point_derivs p ε (a ω) (d ω) v hε).2

end GreensCDRP

end
