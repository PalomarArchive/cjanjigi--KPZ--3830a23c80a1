module

public import GreensCDRP.Setting.GreenFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Convergence.PartitionKernel
import GreensCDRP.GaussianAdapters.HeatKernel
import GaussianAnalysis.HeatKernel.GapBoxBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Interior Green test integrands

Integrability and parameter continuity for the numerator in `thm:polyreg(iii)`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter Topology

/-- At positive duration, the Green function is continuous in all its parameters,
as used in `thm:polyreg(iii)`. -/
theorem continuous_greenFunction_strict_parameters (z : NormalizedGreenFunction) :
    Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1} =>
      greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  -- Express the heat factor on its positive-duration domain.
  have heq (p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1}) :
      heat (p.1.2.2.2.1 - p.1.2.1) (p.1.2.2.2.2 - p.1.2.2.1) =
        (Real.sqrt (2 * Real.pi * (p.1.2.2.2.1 - p.1.2.1)))⁻¹ *
          Real.exp (-((p.1.2.2.2.2 - p.1.2.2.1) ^ 2) /
            (2 * (p.1.2.2.2.1 - p.1.2.1))) := by
    rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr p.2)), mul_one]
  simp only [greenFunction, heq, normalizedGreen]
  -- The heat factor and the continuous normalized field are continuous.
  refine Continuous.mul ?_ (z.continuous.comp ?_)
  · refine Continuous.mul (Continuous.inv₀ ?_ ?_) ?_
    · fun_prop
    · intro p
      exact (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (sub_pos.mpr p.2))).ne'
    · refine Real.continuous_exp.comp (Continuous.div ?_ ?_ ?_)
      · fun_prop
      · fun_prop
      · intro p
        exact mul_ne_zero (by norm_num) (sub_pos.mpr p.2).ne'
  · exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)

/-- For each integration variable the interior test integrand is continuous in
the parameters, even for a Borel test, as used in `thm:polyreg(iii)`. -/
theorem continuous_interior_green_test_integrand (z : NormalizedGreenFunction)
    (r : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} =>
      f a * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) := by
  -- Compose the two strict Green functions with the two legs.
  have hleft := (continuous_greenFunction_strict_parameters z).comp
    (show Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} =>
      (⟨(p.1.1, p.1.2.1, p.1.2.2.1, r, a), p.2.1⟩ :
        {q : ℝ × ℝ × ℝ × ℝ × ℝ // q.2.1 < q.2.2.2.1})) from
      Continuous.subtype_mk (by fun_prop) _)
  have hright := (continuous_greenFunction_strict_parameters z).comp
    (show Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} =>
      (⟨(p.1.1, r, a, p.1.2.2.2.1, p.1.2.2.2.2), p.2.2⟩ :
        {q : ℝ × ℝ × ℝ × ℝ × ℝ // q.2.1 < q.2.2.2.1})) from
      Continuous.subtype_mk (by fun_prop) _)
  exact (continuous_const.mul hleft).mul hright

/-- A fixed Borel test gives a measurable interior integrand in the integration
variable, as needed for the DCT step in `thm:polyreg(iii)`. -/
theorem measurable_interior_green_test_integrand (z : NormalizedGreenFunction)
    (r : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1}) :
    Measurable (fun a : ℝ =>
      f a * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) := by
  -- Restrict spatial continuity to each leg with its other endpoint fixed.
  have hleft := (continuous_heat_mul_rnField_space z p.1.2.1 r p.1.1 p.2.1).comp
    (continuous_id.prodMk (continuous_const (y := p.1.2.2.1)))
  have hright := (continuous_heat_mul_rnField_space z r p.1.2.2.2.1 p.1.1 p.2.2).comp
    ((continuous_const (y := p.1.2.2.2.2)).prodMk continuous_id)
  exact (hf.mul hleft.measurable).mul hright.measurable

/-- The Green kernel in either endpoint orientation has a uniform Gaussian envelope
on a positive-gap parameter box (`thm:polyreg(iii–iv)`, using `cor:growth`). -/
theorem exists_green_gap_envelope (z : NormalizedGreenFunction)
    (T B K δ : ℝ) (hT : 0 < T) (hK : 0 < K) (hδ : 0 < δ)
    (hgr : ∃ C : ℝ, 0 < C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
      s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
      |normalizedGreen z β s y t x h| ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s t β y a : ℝ) (h : s < t),
      s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
      y ∈ Icc (-K) K → δ ≤ t - s →
      |greenFunction z β s y t a h| ≤ D * Real.exp (-(a ^ 2 / (16 * T))) ∧
      |greenFunction z β s a t y h| ≤ D * Real.exp (-(a ^ 2 / (16 * T))) := by
  -- Absorb the spatial polynomial with the Gaussian gap-box estimate.
  obtain ⟨C, hC, hgrowth⟩ := hgr
  obtain ⟨H, hH, hheat⟩ :=
    GaussianAnalysis.gaussianPDFReal_gap_box_bounds T K δ hT hK hδ 4
  refine ⟨C * (1 + K ^ 4) * H, by positivity, ?_⟩
  intro s t β y a h hs ht hβ hy hgap
  have hτ : t - s ∈ Icc δ (2 * T) := ⟨hgap, by linarith [hs.1, ht.2]⟩
  have hh := (hheat (t - s) (t - s) y y a
    (sub_pos.mpr h).le (sub_pos.mpr h).le hτ hτ hy hy).1
  rw [← heat_eq_centered_gaussianPDFReal (sub_pos.mpr h)] at hh
  have hsym : heat (t - s) (a - y) = heat (t - s) (y - a) := by
    have he : (a - y) ^ 2 = (y - a) ^ 2 := by ring
    simp only [heat, he]
  have hy4 : |y| ^ 4 ≤ K ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy) 4
  have hw : 1 + |a| ^ 4 + |y| ^ 4 ≤ (1 + K ^ 4) * (1 + |a| ^ 4) := by
    nlinarith only [hy4, mul_nonneg (pow_nonneg hK.le 4)
      (pow_nonneg (abs_nonneg a) 4)]
  have hz₁ := hgrowth s y t a β h.le hs ht hβ
  have hz₂ := hgrowth s a t y β h.le hs ht hβ
  simp only [Real.rpow_ofNat] at hz₁ hz₂
  have hz₁' : |normalizedGreen z β s y t a h.le| ≤
      C * ((1 + K ^ 4) * (1 + |a| ^ 4)) :=
    hz₁.trans (mul_le_mul_of_nonneg_left hw hC.le)
  have hz₂' : |normalizedGreen z β s a t y h.le| ≤
      C * ((1 + K ^ 4) * (1 + |a| ^ 4)) := by
    apply hz₂.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [hw]
  have hbound (v : ℝ) (hv : |v| ≤ C * ((1 + K ^ 4) * (1 + |a| ^ 4))) :
      |heat (t - s) (y - a)| * |v| ≤
        C * (1 + K ^ 4) * H * Real.exp (-(a ^ 2 / (16 * T))) := by
    calc
      _ ≤ |heat (t - s) (y - a)| * (C * ((1 + K ^ 4) * (1 + |a| ^ 4))) :=
        mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = (C * (1 + K ^ 4)) * ((1 + |a| ^ 4) * |heat (t - s) (y - a)|) := by ring
      _ ≤ (C * (1 + K ^ 4)) * (H * Real.exp (-(a ^ 2 / (16 * T)))) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  constructor
  · simpa only [greenFunction, abs_mul, hsym] using hbound _ hz₁'
  · simpa only [greenFunction, abs_mul] using hbound _ hz₂'

/-- The interior Green test numerator is integrable and continuous in its
parameters for every fixed bounded Borel test (`thm:polyreg(iii)`). -/
theorem continuous_integral_green_at_interior
    (z : NormalizedGreenFunction) (r : ℝ) (f : ℝ → ℝ)
    (hgr : ∀ (T B : ℝ), 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (hf : Measurable f ∧ ∃ C : ℝ, ∀ a, |f a| ≤ C) :
    (∀ p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1},
      Integrable (fun a => f a *
        greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) volume) ∧
    Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1} =>
      ∫ a, f a * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) := by
  let j := fun (p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1})
      (a : ℝ) => f a * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2
  obtain ⟨M, hM⟩ := hf.2
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  -- Choose a common integrable Gaussian envelope near each interior point.
  have hlocal (p₀ : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1}) :
      ∃ bound : ℝ → ℝ, Integrable bound volume ∧
        ∀ᶠ p in 𝓝 p₀, ∀ a, |j p a| ≤ bound a := by
    let T := |p₀.1.2.1| + |p₀.1.2.2.2.1| + |r| + 2
    let B := |p₀.1.1| + 2
    let K := |p₀.1.2.2.1| + |p₀.1.2.2.2.2| + 2
    let δ := min (r - p₀.1.2.1) (p₀.1.2.2.2.1 - r) / 2
    have hT : 1 < T := by
      dsimp [T]
      linarith only [abs_nonneg p₀.1.2.1, abs_nonneg p₀.1.2.2.2.1, abs_nonneg r]
    have hT0 : 0 < T := lt_trans zero_lt_one hT
    have hB : 1 < B := by dsimp [B]; linarith only [abs_nonneg p₀.1.1]
    have hK : 0 < K := by dsimp [K]; positivity
    have hmin : 0 < min (r - p₀.1.2.1) (p₀.1.2.2.2.1 - r) :=
      lt_min (sub_pos.mpr p₀.2.1) (sub_pos.mpr p₀.2.2)
    have hδ : 0 < δ := half_pos hmin
    have hδs : δ < r - p₀.1.2.1 := by
      dsimp [δ]
      linarith only [min_le_left (r - p₀.1.2.1) (p₀.1.2.2.2.1 - r), hmin]
    have hδt : δ < p₀.1.2.2.2.1 - r := by
      dsimp [δ]
      linarith only [min_le_right (r - p₀.1.2.1) (p₀.1.2.2.2.1 - r), hmin]
    have hs₀ : |p₀.1.2.1| < T := by
      dsimp [T]; linarith only [abs_nonneg p₀.1.2.2.2.1, abs_nonneg r]
    have ht₀ : |p₀.1.2.2.2.1| < T := by
      dsimp [T]; linarith only [abs_nonneg p₀.1.2.1, abs_nonneg r]
    have hr : r ∈ Icc (-T) T := by
      have hrT : |r| < T := by
        dsimp [T]; linarith only [abs_nonneg p₀.1.2.1, abs_nonneg p₀.1.2.2.2.1]
      exact abs_le.mp hrT.le
    have hβ₀ : |p₀.1.1| < B := by dsimp [B]; linarith
    have hy₀ : |p₀.1.2.2.1| < K := by
      dsimp [K]; linarith only [abs_nonneg p₀.1.2.2.2.2]
    have hx₀ : |p₀.1.2.2.2.2| < K := by
      dsimp [K]; linarith only [abs_nonneg p₀.1.2.2.1]
    have hcs : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => |p.1.2.1|) := by fun_prop
    have hct : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => |p.1.2.2.2.1|) := by fun_prop
    have hcb : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => |p.1.1|) := by fun_prop
    have hcy : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => |p.1.2.2.1|) := by fun_prop
    have hcx : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => |p.1.2.2.2.2|) := by fun_prop
    have hcgs : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => r - p.1.2.1) := by fun_prop
    have hcgt : Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 < r ∧ r < p.2.2.2.1} => p.1.2.2.2.1 - r) := by fun_prop
    obtain ⟨D, hD, henv⟩ := exists_green_gap_envelope z T B K δ
      (lt_trans zero_lt_one hT) hK hδ (hgr T B hT hB)
    have hi : Integrable (fun a : ℝ => Real.exp (-(a ^ 2 / (16 * T)))) volume := by
      convert integrable_exp_neg_mul_sq (b := (16 * T)⁻¹) (by positivity) using 1
      ext a
      congr 1
      simp only [div_eq_mul_inv]
      ring
    refine ⟨fun a => (M * D * D) * Real.exp (-(a ^ 2 / (16 * T))),
      hi.const_mul _, ?_⟩
    filter_upwards [hcs.continuousAt.eventually (gt_mem_nhds hs₀),
      hct.continuousAt.eventually (gt_mem_nhds ht₀),
      hcb.continuousAt.eventually (gt_mem_nhds hβ₀),
      hcy.continuousAt.eventually (gt_mem_nhds hy₀),
      hcx.continuousAt.eventually (gt_mem_nhds hx₀),
      hcgs.continuousAt.eventually (lt_mem_nhds hδs),
      hcgt.continuousAt.eventually (lt_mem_nhds hδt)] with p hs ht hβ hy hx hgs hgt
    intro a
    have hg₁ := (henv p.1.2.1 r p.1.1 p.1.2.2.1 a p.2.1
      (abs_le.mp hs.le) hr (abs_le.mp hβ.le) (abs_le.mp hy.le) hgs.le).1
    have hg₂ := (henv r p.1.2.2.2.1 p.1.1 p.1.2.2.2.2 a p.2.2
      hr (abs_le.mp ht.le) (abs_le.mp hβ.le) (abs_le.mp hx.le) hgt.le).2
    have hE : Real.exp (-(a ^ 2 / (16 * T))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
    calc
      |j p a| = |f a| * |greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1| *
          |greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2| := by
        simp only [j, abs_mul]
      _ ≤ M * (D * Real.exp (-(a ^ 2 / (16 * T)))) *
          (D * Real.exp (-(a ^ 2 / (16 * T)))) :=
        mul_le_mul (mul_le_mul (hM a) hg₁ (abs_nonneg _) hM0) hg₂
          (abs_nonneg _) (by positivity)
      _ = ((M * D * D) * Real.exp (-(a ^ 2 / (16 * T)))) *
          Real.exp (-(a ^ 2 / (16 * T))) := by ring
      _ ≤ (M * D * D) * Real.exp (-(a ^ 2 / (16 * T))) :=
        mul_le_of_le_one_right (by positivity) hE
  -- The same envelope gives integrability, including at its center.
  constructor
  · intro p
    obtain ⟨bound, hi, hb⟩ := hlocal p
    apply hi.mono' (measurable_interior_green_test_integrand z r f hf.1 p).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun a => by
      simpa only [Real.norm_eq_abs] using (mem_of_mem_nhds hb) a
  · apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨bound, hi, hb⟩ := hlocal p
    -- Apply DCT with the test fixed and the Green parameters varying.
    apply MeasureTheory.continuousAt_of_dominated
      (bound := bound) (Filter.Eventually.of_forall fun q =>
        (measurable_interior_green_test_integrand z r f hf.1 q).aestronglyMeasurable)
      (hb.mono fun q hq => Filter.Eventually.of_forall fun a => ?_) hi
      (Filter.Eventually.of_forall fun a =>
        (continuous_interior_green_test_integrand z r f a).continuousAt)
    simpa only [Real.norm_eq_abs] using hq a

end GreensCDRP
end
