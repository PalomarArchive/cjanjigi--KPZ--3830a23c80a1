module

public import PathLaws.Polymer.OCY.TodaEntranceFiniteSweep
public import PathLaws.Polymer.OCY.Ensemble
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Estimates for the finite-start Toda entrance sweep -/

open MeasureTheory Set Filter
open scoped NNReal BigOperators Topology

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8 and `tendsto_integral_of_dominated_convergence`:
dominated pointwise convergence certifies the integrands and norm differences,
and gives a vanishing error controlling integrals over all time prefixes. -/
theorem dominated_integral_uniform_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ) (f b : α → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∀ n, Integrable (F n) μ) ∧
    (∀ n, Integrable (fun x => ‖F n x - f x‖) μ) ∧
    Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) ∧
    ∀ n (s : Set α), ‖(∫ x in s, F n x ∂μ) - ∫ x in s, f x ∂μ‖ ≤
      ∫ x, ‖F n x - f x‖ ∂μ := by
  -- The common bound passes to the almost-everywhere limit.
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hbx
    exact le_of_tendsto hx.norm (Filter.Eventually.of_forall hbx)
  have hf : Integrable f μ := hb.mono' (aestronglyMeasurable_of_tendsto_ae _ hF hlim) hfb
  have hFi (n : ℕ) : Integrable (F n) μ := hb.mono' (hF n) (hbound n)
  -- Dominated convergence applies to the norm of the difference.
  have hdiff : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => 2 * b x)
      (F := fun n x => ‖F n x - f x‖) (f := fun _ => 0)
      (fun n => ((hF n).sub hf.aestronglyMeasurable).norm) (hb.const_mul 2)
      (fun n => by
        filter_upwards [hbound n, hfb] with x hn hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc
          ‖F n x - f x‖ ≤ ‖F n x‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ 2 * b x := by linarith)
      (by
        filter_upwards [hlim] with x hx
        have hc : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
        simpa only [sub_self, norm_zero] using (hx.sub hc).norm)
    simpa only [integral_zero] using h
  refine ⟨hf, hFi, fun n => ((hFi n).sub hf).norm, hdiff, ?_⟩
  intro n s
  -- Each restricted integral is dominated by the full-horizon L¹ error.
  rw [← integral_sub (hFi n).restrict hf.restrict]
  calc
    ‖∫ x in s, (F n x - f x) ∂μ‖ ≤ ∫ x in s, ‖F n x - f x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖F n x - f x‖ ∂μ :=
      setIntegral_le_integral ((hFi n).sub hf).norm (ae_of_all _ fun _ => norm_nonneg _)

/-- O'Connell, Section 8 and `dominated_integral_uniform_error`: dominated
convergence certifies the integrands and controls every family of prefixes. -/
theorem dominated_integral_tendstoUniformlyOn_prefixes {α β : Type*}
    [MeasurableSpace α] (μ : Measure α) (F : ℕ → α → ℝ) (f b : α → ℝ)
    (A : β → Set α) (s : Set β)
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable b μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∀ n, Integrable (F n) μ) ∧ TendstoUniformlyOn
      (fun n u => ∫ x in A u, F n x ∂μ)
      (fun u => ∫ x in A u, f x ∂μ) atTop s := by
  -- One full-horizon L¹ error dominates the error on every prefix.
  obtain ⟨hf, hFi, _, herror, hprefix⟩ := dominated_integral_uniform_error μ F f b hF hb hbound hlim
  refine ⟨hf, hFi, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  filter_upwards [(Metric.tendsto_nhds.mp herror) δ hδ] with n hn u _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hn
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  rw [norm_sub_rev]
  exact (hprefix n (A u)).trans_lt hn

/-- O'Connell, Section 8 and `UniformContinuousOn.comp_tendstoUniformlyOn_eventually`:
uniform convergence survives logarithms when the factors stay in a compact
interval bounded away from zero. -/
theorem tendstoUniformlyOn_log_of_bounds {α : Type*} (s : Set α)
    (F : ℕ → α → ℝ) (f : α → ℝ) (c C : ℝ) (hc : 0 < c)
    (hF : ∀ᶠ n in atTop, ∀ x ∈ s, F n x ∈ Icc c C)
    (hf : ∀ x ∈ s, f x ∈ Icc c C)
    (h : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun n x => Real.log (F n x)) (fun x => Real.log (f x))
      atTop s := by
  -- Compactness makes the logarithm uniformly continuous away from zero.
  have hlog : UniformContinuousOn Real.log (Icc c C) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuousOn_log.mono fun _ hx => (hc.trans_le hx.1).ne')
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hF hf hlog h

/-- O'Connell, Section 8 and `sweepPrefix`: bounded centered initial rows
bound each initial sweep factor by positive multiples of the appropriate
power of the entrance parameter. -/
theorem sweepPrefix_exp_bounds (m : ℕ) (t : ℝ≥0) (x : Fin (m + 1) → ℝ)
    (p : C(Iic t, EuclideanSpace ℝ (Fin m))) (i : Fin m)
    (ε B D : ℝ) (hε : 0 < ε)
    (hx : ∀ j : Fin m, |x j.castSucc -
      ((m : ℝ) - 2 * j.1) * Real.log ε| ≤ B)
    (hp : ∀ j : Fin m, |p ⟨0, t.2⟩ j -
      ((m : ℝ) - 1 - 2 * j.1) * Real.log ε| ≤ D) :
    Real.exp (-((i.1 + 1 : ℕ) : ℝ) * (B + D)) * ε ^ (i.1 + 1) ≤
        Real.exp (sweepPrefix m t x p i) ∧
    Real.exp (sweepPrefix m t x p i) ≤
      Real.exp (((i.1 + 1 : ℕ) : ℝ) * (B + D)) * ε ^ (i.1 + 1) := by
  -- Each upper-minus-lower entry is one logarithmic power plus bounded error.
  have hentry (j : Fin m) :
      Real.log ε - (B + D) ≤ x j.castSucc - p ⟨0, t.2⟩ j ∧
      x j.castSucc - p ⟨0, t.2⟩ j ≤ Real.log ε + (B + D) := by
    have hu := abs_le.mp (hx j)
    have hl := abs_le.mp (hp j)
    constructor <;> nlinarith
  -- Summation over the prefix has exactly i+1 terms.
  have hlo := Finset.sum_le_sum (s := Finset.Iic i) (fun j _ => (hentry j).1)
  have hhi := Finset.sum_le_sum (s := Finset.Iic i) (fun j _ => (hentry j).2)
  simp only [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hlo hhi
  change _ ≤ sweepPrefix m t x p i at hlo
  change sweepPrefix m t x p i ≤ _ at hhi
  -- Exponentiating separates the bounded error and ε to the prefix length.
  have hexp : Real.exp (((i.1 + 1 : ℕ) : ℝ) * Real.log ε) = ε ^ (i.1 + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log hε]
  constructor
  · have h := Real.exp_le_exp.mpr hlo
    have heq : ((i.1 + 1 : ℕ) : ℝ) * (Real.log ε - (B + D)) =
        -((i.1 + 1 : ℕ) : ℝ) * (B + D) +
          ((i.1 + 1 : ℕ) : ℝ) * Real.log ε := by ring
    simp only [Nat.cast_add, Nat.cast_one] at heq hexp ⊢
    rw [heq, Real.exp_add, hexp] at h
    exact h
  · have h := Real.exp_le_exp.mpr hhi
    have heq : ((i.1 + 1 : ℕ) : ℝ) * (Real.log ε + (B + D)) =
        ((i.1 + 1 : ℕ) : ℝ) * (B + D) +
          ((i.1 + 1 : ℕ) : ℝ) * Real.log ε := by ring
    simp only [Nat.cast_add, Nat.cast_one] at heq hexp ⊢
    rw [heq, Real.exp_add, hexp] at h
    exact h

/-- O'Connell, Section 8 and `sweepCurrentNext`: at an interior descending
step the adjacent exponential is the lower-row ratio times the next factor. -/
theorem sweepCurrentNext_exp_interior (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 2) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1))))
    (w : C(Iic t, ℝ)) (i : Fin m) (u : Iic t) :
    Real.exp (sweepCurrentNext (m + 1) t x p w i.castSucc u - p u i.castSucc) =
      Real.exp (p u i.succ - p u i.castSucc) *
        sweepNormalizedFactor (m + 1) t x p w i.succ u := by
  -- The next free coordinate is the next lower path plus its outgoing log factor.
  have hp := sweepNormalizedFactor_pos (m + 1) t x p w i.succ u
  simp only [sweepCurrentNext, Fin.succ_castSucc, sweepFree, Fin.snoc_castSucc,
    ContinuousMap.add_apply, rowLower, ContinuousMap.coe_mk, sweepLog]
  rw [show p u i.succ + Real.log (sweepNormalizedFactor (m + 1) t x p w i.succ u) -
      p u i.castSucc = (p u i.succ - p u i.castSucc) +
        Real.log (sweepNormalizedFactor (m + 1) t x p w i.succ u) by ring,
    Real.exp_add, Real.exp_log hp]

/-- O'Connell, Section 8 and `sweepCurrentNext`: at the last descending step
the adjacent exponential uses the pinned driver and the initial trace shift. -/
theorem sweepCurrentNext_exp_last (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 2) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1))))
    (w : C(Iic t, ℝ)) (u : Iic t) :
    Real.exp (sweepCurrentNext (m + 1) t x p w (Fin.last m) u - p u (Fin.last m)) =
      Real.exp (w u - w ⟨0, t.2⟩ + ((∑ j, x j) - ∑ j, p ⟨0, t.2⟩ j) -
        p u (Fin.last m)) := by
  -- The last free coordinate carries no outgoing factor.
  simp only [sweepCurrentNext, Fin.succ_last, sweepFree, Fin.snoc_last,
    ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, add_zero]

/-- O'Connell, Section 8: the shifted power has its exact occupation-time
primitive, with the integrability certificate on the elapsed prefix. -/
theorem shifted_power_occupation (ε : ℝ) (i : ℕ) (u : ℝ≥0) :
    Integrable (fun v : Iic u => (ε + (v.1 : ℝ)) ^ i) (occupationTimeMeasure u) ∧
    (∫ v : Iic u, (ε + (v.1 : ℝ)) ^ i ∂occupationTimeMeasure u) =
      ((ε + (u : ℝ)) ^ (i + 1) - ε ^ (i + 1)) / (i + 1) := by
  -- Transfer the continuous polynomial from occupation time to the interval.
  have h := FeynmanKacRegularityAux.occupation_integral_eq_interval
    (fun r : ℝ => (ε + r) ^ i) (by fun_prop) u
  refine ⟨h.1, h.2.2.trans ?_⟩
  -- Translation reduces the primitive to the standard power formula.
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (u : ℝ))
      (fun r : ℝ => r ^ i) ε).trans
      (integral_pow i)

/-- O'Connell, Section 8: the shifted power is integrable, and its primitive
plus the initial power is bounded by multiples of the terminal power. -/
theorem shifted_power_occupation_bounds (ε : ℝ) (i : ℕ) (u : ℝ≥0)
    (hε : 0 ≤ ε) :
    Integrable (fun v : Iic u => (ε + (v.1 : ℝ)) ^ i) (occupationTimeMeasure u) ∧
    (ε + (u : ℝ)) ^ (i + 1) / (i + 1) ≤
        ε ^ (i + 1) + ∫ v : Iic u, (ε + (v.1 : ℝ)) ^ i ∂occupationTimeMeasure u ∧
    ε ^ (i + 1) + ∫ v : Iic u, (ε + (v.1 : ℝ)) ^ i ∂occupationTimeMeasure u ≤
      (ε + (u : ℝ)) ^ (i + 1) := by
  -- The terminal power dominates the initial power on the positive half-line.
  have hp : ε ^ (i + 1) ≤ (ε + (u : ℝ)) ^ (i + 1) :=
    pow_le_pow_left₀ hε (le_add_of_nonneg_right u.2) _
  have he : 0 ≤ ε ^ (i + 1) := pow_nonneg hε _
  have hn : (1 : ℝ) ≤ (i : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hd : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine ⟨(shifted_power_occupation ε i u).1, ?_⟩
  rw [(shifted_power_occupation ε i u).2]
  constructor <;> field_simp <;> nlinarith

/-- O'Connell, Section 8 and `shifted_power_occupation`: a nonnegative entrance
parameter and two-sided power bounds give a factor bounded below by coefficient
`c / (i + 1)` and above by `C` times the terminal power. -/
theorem occupation_shifted_power_comparison (ε a c C : ℝ) (i : ℕ) (u : ℝ≥0)
    (f : Iic u → ℝ) (hf : Integrable f (occupationTimeMeasure u))
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (ha₁ : c * ε ^ (i + 1) ≤ a) (ha₂ : a ≤ C * ε ^ (i + 1))
    (hlo : ∀ v, c * (ε + (v.1 : ℝ)) ^ i ≤ f v)
    (hhi : ∀ v, f v ≤ C * (ε + (v.1 : ℝ)) ^ i) :
    Integrable (fun v : Iic u => (ε + (v.1 : ℝ)) ^ i) (occupationTimeMeasure u) ∧
    c * ((ε + (u : ℝ)) ^ (i + 1) / (i + 1)) ≤
      a + ∫ v, f v ∂occupationTimeMeasure u ∧
    a + ∫ v, f v ∂occupationTimeMeasure u ≤ C * (ε + (u : ℝ)) ^ (i + 1) := by
  -- Integrate the two pointwise comparisons using the certified polynomial.
  have hb := shifted_power_occupation_bounds ε i u hε
  have hp := hb.1
  have hl := integral_mono (hp.const_mul c) hf hlo
  have hh := integral_mono hf (hp.const_mul C) hhi
  rw [integral_const_mul] at hl hh
  -- Combine initial and integral bounds with the exact power comparison.
  refine ⟨hp, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hb.2.1 hc
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hb.2.2 hC
    nlinarith

/-- O'Connell, Section 8 and `sweepNormalizedFactor_step`: the comparison
applies to the actual normalized factor of a descending finite-start sweep. -/
theorem sweepNormalizedFactor_shifted_power_bounds (m : ℕ) (t : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic t, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic t, ℝ)) (i : Fin m) (u : Iic t) (ε c C : ℝ)
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (ha₁ : c * ε ^ (i.1 + 1) ≤ Real.exp (sweepPrefix m t x p i))
    (ha₂ : Real.exp (sweepPrefix m t x p i) ≤ C * ε ^ (i.1 + 1))
    (hlo : ∀ v : Iic u.1, c * (ε + (v.1 : ℝ)) ^ i.1 ≤
      Real.exp (sweepCurrentNext m t x p w i ⟨v.1, v.2.trans u.2⟩ -
        p ⟨v.1, v.2.trans u.2⟩ i))
    (hhi : ∀ v : Iic u.1, Real.exp
      (sweepCurrentNext m t x p w i ⟨v.1, v.2.trans u.2⟩ -
        p ⟨v.1, v.2.trans u.2⟩ i) ≤ C * (ε + (v.1 : ℝ)) ^ i.1) :
    Integrable (fun v : Iic u.1 => (ε + (v.1 : ℝ)) ^ i.1) (occupationTimeMeasure u.1) ∧
    c * ((ε + (u.1 : ℝ)) ^ (i.1 + 1) / (i.1 + 1)) ≤
      sweepNormalizedFactor m t x p w i u ∧
    sweepNormalizedFactor m t x p w i u ≤ C * (ε + (u.1 : ℝ)) ^ (i.1 + 1) := by
  -- Substitute the exact finite-sweep factor identity into the general bound.
  have hs := sweepNormalizedFactor_step m t x p w i u
  rw [hs.2]
  exact occupation_shifted_power_comparison ε _ c C i.1 u.1 _ hs.1
    hε hc hC ha₁ ha₂ hlo hhi

private theorem exp_bounds_of_abs_sub_log (s y B : ℝ) (n : ℕ) (hs : 0 < s)
    (h : |y - (n : ℝ) * Real.log s| ≤ B) :
    Real.exp (-B) * s ^ n ≤ Real.exp y ∧ Real.exp y ≤ Real.exp B * s ^ n := by
  -- Exponentiate both sides after restoring the logarithmic center.
  have hpow (b : ℝ) : Real.exp (b + (n : ℝ) * Real.log s) =
      Real.exp b * s ^ n := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hs]
  rw [← hpow, ← hpow, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private theorem abs_log_sub_le_of_power_bounds (s a c C : ℝ) (n : ℕ)
    (hs : 0 < s) (hc : 0 < c) (hC : 0 < C)
    (hlo : c * s ^ n ≤ a) (hhi : a ≤ C * s ^ n) :
    |Real.log a - (n : ℝ) * Real.log s| ≤ |Real.log c| + |Real.log C| := by
  -- Positivity permits taking logarithms of both power bounds.
  have hl := Real.log_le_log (mul_pos hc (pow_pos hs _)) hlo
  have hh := Real.log_le_log (lt_of_lt_of_le (mul_pos hc (pow_pos hs _)) hlo) hhi
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hs.ne'), Real.log_pow] at hl
  rw [Real.log_mul hC.ne' (pow_ne_zero _ hs.ne'), Real.log_pow] at hh
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩

/-- O'Connell, Section 8 and `sweepNormalizedFactor_step`: bounded centered
inputs give a uniform logarithmic remainder for each descending factor. -/
theorem sweepLog_uniform_bounds (m : ℕ) (B D W : ℝ) :
    ∀ i : Fin (m + 1), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (t : ℝ≥0) (ε : ℝ) (x : Fin (m + 2) → ℝ)
        (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1)))) (w : C(Iic t, ℝ)),
        0 < ε →
        (∀ j : Fin (m + 1), |x j.castSucc -
          ((m : ℝ) + 1 - 2 * j.1) * Real.log ε| ≤ B) →
        (∀ u : Iic t, ∀ j : Fin (m + 1), |p u j -
          ((m : ℝ) - 2 * j.1) * Real.log (ε + (u.1 : ℝ))| ≤ D) →
        (∀ u : Iic t, |w u - w ⟨0, t.2⟩ + ((∑ j, x j) - ∑ j, p ⟨0, t.2⟩ j)| ≤ W) →
        ∀ u : Iic t, |sweepLog (m + 1) t x p w i u -
          ((i.1 + 1 : ℕ) : ℝ) * Real.log (ε + (u.1 : ℝ))| ≤ K := by
  -- A common comparison step combines the initial prefix and integrand bounds.
  have comparison (i : Fin (m + 1)) (E : ℝ) :
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ (t : ℝ≥0) (ε : ℝ) (x : Fin (m + 2) → ℝ)
          (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1)))) (w : C(Iic t, ℝ)),
          0 < ε →
          (∀ j : Fin (m + 1), |x j.castSucc -
            ((m : ℝ) + 1 - 2 * j.1) * Real.log ε| ≤ B) →
          (∀ j : Fin (m + 1), |p ⟨0, t.2⟩ j -
            ((m : ℝ) - 2 * j.1) * Real.log ε| ≤ D) →
          (∀ v : Iic t, |sweepCurrentNext (m + 1) t x p w i v - p v i -
            (i.1 : ℝ) * Real.log (ε + (v.1 : ℝ))| ≤ E) →
          ∀ u : Iic t, |sweepLog (m + 1) t x p w i u -
            ((i.1 + 1 : ℕ) : ℝ) * Real.log (ε + (u.1 : ℝ))| ≤ K := by
    let P : ℝ := ((i.1 + 1 : ℕ) : ℝ) * (B + D)
    let c := min (Real.exp (-P)) (Real.exp (-E))
    let C := max (Real.exp P) (Real.exp E)
    have hc : 0 < c := lt_min (Real.exp_pos _) (Real.exp_pos _)
    have hC : 0 < C := (Real.exp_pos P).trans_le (le_max_left _ _)
    have hn : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    refine ⟨|Real.log (c / (i.1 + 1))| + |Real.log C|, by positivity, ?_⟩
    intro t ε x p w hε hx hp hf u
    have hi := sweepPrefix_exp_bounds (m + 1) t x p i ε B D hε
      (by simpa only [Nat.cast_add, Nat.cast_one] using hx) (by
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hp)
    rw [neg_mul] at hi
    have hbounds (v : Iic t) := exp_bounds_of_abs_sub_log _ _ _ i.1
      (hε.trans_le (le_add_of_nonneg_right v.1.2)) (hf v)
    have h := sweepNormalizedFactor_shifted_power_bounds (m + 1) t x p w i u
      ε c C hε.le hc.le hC.le
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hε.le _)).trans hi.1)
      (hi.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.le _)))
      (fun v => (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (pow_nonneg (add_nonneg hε.le v.1.2) _)).trans
        (hbounds ⟨v.1, v.2.trans u.2⟩).1)
      (fun v => (hbounds ⟨v.1, v.2.trans u.2⟩).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg (add_nonneg hε.le v.1.2) _)))
    -- Take logarithms of the resulting factor bounds.
    change |Real.log (sweepNormalizedFactor (m + 1) t x p w i u) - _| ≤ _
    exact abs_log_sub_le_of_power_bounds _ _ _ _ (i.1 + 1)
      (hε.trans_le (le_add_of_nonneg_right u.1.2)) (div_pos hc hn) hC
      (by rw [div_mul_eq_mul_div, mul_div_assoc]; exact h.2.1) h.2.2
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    -- The last lower coordinate has center minus m times the logarithm.
    obtain ⟨K, hK, h⟩ := comparison (Fin.last m) (W + D)
    refine ⟨K, hK, fun t ε x p w hε hx hp hw => h t ε x p w hε hx
      (by simpa only [NNReal.coe_zero, add_zero] using hp ⟨0, t.2⟩) ?_⟩
    intro v
    have he := Real.exp_injective (sweepCurrentNext_exp_last m t x p w v)
    have hpv := abs_le.mp (hp v (Fin.last m))
    have hwv := abs_le.mp (hw v)
    rw [Fin.val_last] at hpv ⊢
    rw [he]
    exact abs_le.mpr ⟨by linarith [hpv.2, hwv.1], by linarith [hpv.1, hwv.2]⟩
  | cast i ih =>
    -- The successor factor contributes i+2 powers and the lower ratio loses two.
    obtain ⟨L, _, hL⟩ := ih
    obtain ⟨K, hK, h⟩ := comparison i.castSucc (D + D + L)
    refine ⟨K, hK, fun t ε x p w hε hx hp hw => h t ε x p w hε hx
      (by simpa only [NNReal.coe_zero, add_zero] using hp ⟨0, t.2⟩) ?_⟩
    intro v
    have he := sweepCurrentNext_exp_interior m t x p w i v
    rw [← Real.exp_log (sweepNormalizedFactor_pos (m + 1) t x p w i.succ v),
      ← Real.exp_add] at he
    have hv := Real.exp_injective he
    have hlo := abs_le.mp (hp v i.castSucc)
    have hhi := abs_le.mp (hp v i.succ)
    have hnext := abs_le.mp (hL t ε x p w hε hx hp hw v)
    change -L ≤ Real.log (sweepNormalizedFactor (m + 1) t x p w i.succ v) - _ ∧
      Real.log (sweepNormalizedFactor (m + 1) t x p w i.succ v) - _ ≤ L at hnext
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hlo hhi hnext ⊢
    rw [hv]
    exact abs_le.mpr ⟨by linarith [hhi.1, hlo.2, hnext.1],
      by linarith [hhi.2, hlo.1, hnext.2]⟩

/-- O'Connell, Section 8 and `sweepLog_uniform_bounds`: each adjacent
exponential is bounded by a constant times the corresponding shifted power. -/
theorem sweepCurrentNext_exp_uniform_bound (m : ℕ) (B D W : ℝ) (i : Fin (m + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0) (ε : ℝ) (x : Fin (m + 2) → ℝ)
      (p : C(Iic T, EuclideanSpace ℝ (Fin (m + 1)))) (w : C(Iic T, ℝ)),
      0 < ε →
      (∀ j : Fin (m + 1), |x j.castSucc -
        ((m : ℝ) + 1 - 2 * j.1) * Real.log ε| ≤ B) →
      (∀ u : Iic T, ∀ j : Fin (m + 1), |p u j -
        ((m : ℝ) - 2 * j.1) * Real.log (ε + (u.1 : ℝ))| ≤ D) →
      (∀ u : Iic T, |w u - w ⟨0, T.2⟩ + ((∑ j, x j) - ∑ j, p ⟨0, T.2⟩ j)| ≤ W) →
      ∀ u : Iic T, Real.exp (sweepCurrentNext (m + 1) T x p w i u - p u i) ≤
        C * (ε + (u.1 : ℝ)) ^ i.1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · -- The bounded scalar driver is divided by the last lower coordinate.
    refine ⟨Real.exp (W + D), Real.exp_pos _, ?_⟩
    intro T ε x p w hε _hx hp hw u
    have he := Real.exp_injective (sweepCurrentNext_exp_last m T x p w u)
    have hpu := hp u (Fin.last m)
    have hwu := hw u
    exact (exp_bounds_of_abs_sub_log _ _ _ _
      (add_pos_of_pos_of_nonneg hε u.1.2) (by
        rw [he, Fin.val_last] at ⊢
        rw [Fin.val_last] at hpu
        rw [show (m : ℝ) - 2 * m = -(m : ℝ) by ring] at hpu
        rw [neg_mul, sub_neg_eq_add] at hpu
        rw [sub_sub]
        exact (abs_sub _ _).trans (add_le_add hwu hpu))).2
  · -- The lower-coordinate ratio loses two powers and the successor supplies j+2.
    obtain ⟨L, _, hL⟩ := sweepLog_uniform_bounds m B D W j.succ
    refine ⟨Real.exp (D + D + L), Real.exp_pos _, ?_⟩
    intro T ε x p w hε hx hp hw u
    have he := sweepCurrentNext_exp_interior m T x p w j u
    rw [← Real.exp_log (sweepNormalizedFactor_pos (m + 1) T x p w j.succ u),
      ← Real.exp_add] at he
    let z := Real.log (ε + (u.1 : ℝ))
    let low := p u j.castSucc - ((m : ℝ) - 2 * j.1) * z
    let high := p u j.succ - ((m : ℝ) - 2 * ((j.1 : ℝ) + 1)) * z
    let next := Real.log (sweepNormalizedFactor (m + 1) T x p w j.succ u) -
      ((j.1 : ℝ) + 1 + 1) * z
    have hl : |low| ≤ D := hp u j.castSucc
    have hh : |high| ≤ D := by
      simpa only [high, z, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hp u j.succ
    have hs : |next| ≤ L := by
      simpa only [next, z, sweepLog, ContinuousMap.coe_mk, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
        hL T ε x p w hε hx hp hw u
    exact (exp_bounds_of_abs_sub_log _ _ _ _
      (add_pos_of_pos_of_nonneg hε u.1.2) (by
        rw [Real.exp_injective he]
        change |p u j.succ - p u j.castSucc +
          Real.log (sweepNormalizedFactor (m + 1) T x p w j.succ u) - j.1 * z| ≤ _
        rw [show p u j.succ - p u j.castSucc +
          Real.log (sweepNormalizedFactor (m + 1) T x p w j.succ u) - j.1 * z =
            high - low + next by dsimp only [high, low, next]; ring]
        exact (abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans (add_le_add hh hl)) hs))).2

/-- O'Connell, Section 8 and `sweepOutput`: the completed row has bounded
centered coordinates throughout the horizon, including at zero. The bound
depends only on the row length and input remainder bounds. -/
theorem sweepOutput_uniform_bounds (m : ℕ) (B D W : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (t : ℝ≥0) (ε : ℝ) (x : Fin (m + 2) → ℝ)
        (p : C(Iic t, EuclideanSpace ℝ (Fin (m + 1)))) (w : C(Iic t, ℝ)),
        0 < ε →
        (∀ j : Fin (m + 1), |x j.castSucc -
          ((m : ℝ) + 1 - 2 * j.1) * Real.log ε| ≤ B) →
        (∀ u : Iic t, ∀ j : Fin (m + 1), |p u j -
          ((m : ℝ) - 2 * j.1) * Real.log (ε + (u.1 : ℝ))| ≤ D) →
        (∀ u : Iic t, |w u - w ⟨0, t.2⟩ + ((∑ j, x j) - ∑ j, p ⟨0, t.2⟩ j)| ≤ W) →
        ∀ (u : Iic t) (j : Fin (m + 2)), |sweepOutput (m + 1) t x p w j u -
          ((m : ℝ) + 1 - 2 * j.1) * Real.log (ε + (u.1 : ℝ))| ≤ K := by
  -- A finite sum bounds the logarithmic remainder of every factor.
  choose L hL hlog using sweepLog_uniform_bounds m B D W
  let S := ∑ i, L i
  have hS (i : Fin (m + 1)) : L i ≤ S :=
    Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)
  have hS₀ : 0 ≤ S := (hL 0).trans (hS 0)
  refine ⟨|D| + |W| + 2 * S, by positivity, ?_⟩
  intro t ε x p w hε hx hp hw u j
  have hfactor (i : Fin (m + 1)) := abs_le.mp
    ((hlog i t ε x p w hε hx hp hw u).trans (hS i))
  have hlower (i : Fin (m + 1)) := abs_le.mp (hp u i)
  have hdriver := abs_le.mp (hw u)
  have hD := le_abs_self D
  have hW := le_abs_self W
  have hD₀ := abs_nonneg D
  have hW₀ := abs_nonneg W
  apply abs_le.mpr
  cases j using Fin.cases with
  | zero =>
    -- The first coordinate receives only its outgoing factor.
    have hl := hlower 0
    have hf := hfactor 0
    simp only [sweepOutput, Fin.cons_zero, sub_zero]
    simp only [sweepFree, ← Fin.castSucc_zero,
      Fin.snoc_castSucc, ContinuousMap.add_apply, rowLower, ContinuousMap.coe_mk, Fin.val_zero,
      Fin.val_castSucc, Nat.cast_zero, mul_zero, Nat.zero_add, Nat.cast_one] at hl hf ⊢
    constructor <;> linarith
  | succ i =>
    simp only [sweepOutput, Fin.cons_succ, ContinuousMap.add_apply, ContinuousMap.sub_apply]
    cases i using Fin.lastCases with
    | last =>
      -- The last coordinate is the scalar input minus the last factor.
      have hf := hfactor (Fin.last m)
      simp only [Fin.succ_last, sweepFree, Fin.snoc_last,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
        ContinuousMap.zero_apply, add_zero, Fin.val_last, Nat.cast_succ] at hf ⊢
      constructor <;> linarith
    | cast i =>
      -- The two adjacent factors shift the lower coordinate center up by one.
      have hl := hlower i.succ
      have hf := hfactor i.succ
      have hg := hfactor i.castSucc
      simp only [Fin.succ_castSucc, sweepFree, Fin.snoc_castSucc,
        rowLower, ContinuousMap.coe_mk, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one] at hl hf hg ⊢
      constructor <;> linarith

/-- O'Connell, Section 8 and `sweepOutput_uniform_bounds`: successive actual
finite-start row lifts inherit a centered bound depending only on their length
and the common initial and scalar-driver bounds. -/
theorem successive_rowLift_uniform_bounds (B W : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ≥0) (ε : ℝ)
      (x : ∀ k : ℕ, Fin (k + 1) → ℝ)
      (p : ∀ k : ℕ, C(Iic t, EuclideanSpace ℝ (Fin (k + 1))))
      (w : ℕ → C(Iic t, ℝ)),
      0 < ε →
      (∀ k, k ≤ n → ∀ (j : Fin (k + 1)), |x k j -
        ((k : ℝ) - 2 * j.1) * Real.log ε| ≤ B) →
      (∀ u : Iic t, |p 0 u 0| ≤ W) →
      (∀ k, k < n → ∀ (u : Iic t), |w k u - w k ⟨0, t.2⟩ +
        ((∑ j, x (k + 1) j) - ∑ j, p k ⟨0, t.2⟩ j)| ≤ W) →
      (∀ k, k < n → ∀ (u : Iic t) (j : Fin (k + 2)), p (k + 1) u j =
        rowLift (k + 1) t (x (k + 1)) (p k) (w k) u j) →
      ∀ (u : Iic t) (j : Fin (n + 1)), |p n u j -
        ((n : ℝ) - 2 * j.1) * Real.log (ε + (u.1 : ℝ))| ≤ K := by
  induction n with
  | zero =>
    -- The scalar row has no logarithmic entrance exponent.
    refine ⟨|W|, abs_nonneg W, ?_⟩
    intro t ε x p w _ _ hscalar _ _ u j
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    simpa only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, zero_mul] using
      (hscalar u).trans (le_abs_self W)
  | succ n ih =>
    -- The checked one-row estimate propagates the preceding row's bound.
    obtain ⟨D, _, hrow⟩ := ih
    obtain ⟨K, hK, hnext⟩ := sweepOutput_uniform_bounds n B D W
    refine ⟨K, hK, ?_⟩
    intro t ε x p w hε hx hscalar hw hrec u j
    have hp := hrow t ε x p w hε
      (fun k hk => hx k (Nat.le_trans hk (Nat.le_succ n))) hscalar
      (fun k hk => hw k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      (fun k hk => hrec k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have h := hnext t ε (x (n + 1)) (p n) (w n) hε
      (fun j => by simpa only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using
        (hx (n + 1) (le_refl _) j.castSucc)) hp (hw n (Nat.lt_succ_self n)) u j
    rw [hrec n (Nat.lt_succ_self n) u j]
    rw [rowLift_eq_sweepOutput]
    simpa only [Nat.cast_add, Nat.cast_one] using h

/-- O'Connell, Section 8 and `tendstoUniformlyOn_log_of_bounds`: a positive
primitive of a nonnegative integrand gives uniform logarithm convergence on
each compact positive window. -/
theorem tendstoUniformlyOn_log_of_positive_primitive
    (μ : Measure PositiveTime) (F : ℕ → PositiveTime → ℝ) (g : PositiveTime → ℝ)
    (T a : ℝ) (ha : 0 < a) (hg : ∀ u, 0 ≤ g u)
    (hA : ∀ u : PositiveTime, IntegrableOn g (Iic u) μ ∧ 0 < ∫ v in Iic u, g v ∂μ)
    (h : TendstoUniformlyOn F (fun u => ∫ v in Iic u, g v ∂μ)
      atTop {u | u.1 ≤ T}) :
    TendstoUniformlyOn (fun n u => Real.log (F n u))
      (fun u => Real.log (∫ v in Iic u, g v ∂μ)) atTop {u | a ≤ u.1 ∧ u.1 ≤ T} := by
  by_cases haT : a ≤ T
  · -- Nonnegative integrands order the prefix integrals by their endpoints.
    let A := fun u : PositiveTime => ∫ v in Iic u, g v ∂μ
    let c := A ⟨a, ha⟩ / 2
    let b := A ⟨T, ha.trans_le haT⟩
    have hc : 0 < c := half_pos (hA ⟨a, ha⟩).2
    have hmono : Monotone A := fun u v huv =>
      setIntegral_mono_set (hA v).1 (ae_of_all _ hg)
        (Eventually.of_forall (Iic_subset_Iic.mpr huv))
    have hwindow (u : PositiveTime) (hu : a ≤ u.1 ∧ u.1 ≤ T) :
        2 * c ≤ A u ∧ A u ≤ b := by
      have hlo : A ⟨a, ha⟩ ≤ A u := hmono hu.1
      exact ⟨by dsimp [c]; linarith, hmono hu.2⟩
    -- Uniform factor convergence keeps both arguments of log in a common compact interval.
    refine tendstoUniformlyOn_log_of_bounds _ F A c (b + c) hc ?_ ?_
      (h.mono fun _ hu => hu.2)
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h c hc] with n hn u hu
      have hdist := hn u hu.2
      rw [Real.dist_eq] at hdist
      have hb := abs_lt.mp hdist
      obtain ⟨hlo, hhi⟩ := hwindow u hu
      exact ⟨by linarith only [hb.2, hlo], by linarith only [hb.1, hhi]⟩
    · intro u hu
      obtain ⟨hlo, hhi⟩ := hwindow u hu
      exact ⟨by linarith only [hc, hlo], by linarith only [hc, hhi]⟩
  · -- A window with its left endpoint above the horizon is empty.
    exact Metric.tendstoUniformlyOn_iff.mpr (fun _ _ =>
      Eventually.of_forall fun _ _ hu => (haT (hu.1.trans hu.2)).elim)

/-- O'Connell, Section 8 and `Filter.Tendsto.bddAbove_range`: a finite family
of convergent sequences of continuous drivers is uniformly bounded. -/
theorem exists_uniform_bound_continuousMap {α ι : Type*} [TopologicalSpace α]
    [CompactSpace α] [Fintype ι] (w : ℕ → ι → C(α, ℝ)) (f : ι → C(α, ℝ))
    (h : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (f j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j u, |w n j u| ≤ B := by
  classical
  -- Sum the nonnegative bounds for the individual coordinates.
  have hb (j : ι) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖w n j‖ ≤ B := by
    obtain ⟨B, hB⟩ := (h j).norm.bddAbove_range
    exact ⟨B, (norm_nonneg (w 0 j)).trans (hB ⟨0, rfl⟩), fun n => hB ⟨n, rfl⟩⟩
  choose B hB hnorm using hb
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), fun n j u => ?_⟩
  have hpoint := (w n j).norm_coe_le_norm u
  rw [Real.norm_eq_abs] at hpoint
  exact hpoint.trans ((hnorm j n).trans
    (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_univ j)))

/-- O'Connell, Section 8 and `RowLiftAux.rowClamp`: clamping preserves elapsed time. -/
theorem rowClamp_elapsed (T : ℝ≥0) (r : ℝ) (hr : 0 ≤ r)
    (hT : r ≤ (T : ℝ)) : ((RowLiftAux.rowClamp T r).1 : ℝ) = r := by
  -- The minimum in the clamp selects the elapsed time.
  have h : r.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal r hr])
  change (↑(min r.toNNReal T) : ℝ) = r
  rw [min_eq_left h, Real.coe_toNNReal r hr]

end PathLaws.Polymer.OCY
