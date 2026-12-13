module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Polymer.Provider.M2MWeakConvergence
public import GreensCDRP.Convergence.InitialDataContinuity
public import GreensCDRP.Convergence.ICMPolynomialGaussianBound
public import GaussianAnalysis.HeatKernel.GaussianShiftBound
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.Convergence.DiracTestConvergence
import GreensCDRP.Setting.Provider.ICMMDirac
import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- Both Dirac-mixed CDRP polymer orientations are weakly continuous, as in
`thm:polyreg(i)`. -/
theorem continuous_m2mPolymer_dirac_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
      letI : TopologicalSpace ↥icm := TopologicalSpace.induced
        (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology
      ∀ (s t : ℝ) (h : s < t)
        (backward forward : ℝ × ℝ × ↥icm → PathLaw s t), (∀ p : ℝ × ℝ × ↥icm, ∃ Q,
          IsM2MPolymer (Z ω) p.1 s t h p.2.2.1 (Measure.dirac p.2.1) Q (backward p)) →
        (∀ p : ℝ × ℝ × ↥icm, ∃ Q,
          IsM2MPolymer (Z ω) p.1 s t h (Measure.dirac p.2.1) p.2.2.1 Q (forward p)) →
        Continuous backward ∧ Continuous forward := by
  filter_upwards [m2mPolymer_tendsto_of_tendstoVaguely_ae_provider Ω P W hW Z hZ] with ω hweak
  let _ : TopologicalSpace ↥icm := TopologicalSpace.induced
    (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology
  let _ : FirstCountableTopology ↥icm := firstCountableTopology_icm_subspace
  intro s t h backward forward hback hforw
  -- Reduce continuity to convergence along arbitrary parameter sequences.
  have hboth (pn : ℕ → ℝ × ℝ × ↥icm) (p : ℝ × ℝ × ↥icm)
      (hp : Tendsto pn atTop (𝓝 p)) :
      Tendsto (fun n => backward (pn n)) atTop (𝓝 (backward p)) ∧
      Tendsto (fun n => forward (pn n)) atTop (𝓝 (forward p)) := by
    have hβ := (continuous_fst : Continuous (fun q : ℝ × ℝ × ↥icm => q.1)).continuousAt.tendsto.comp hp
    have hx := (continuous_fst.comp continuous_snd :
      Continuous (fun q : ℝ × ℝ × ↥icm => q.2.1)).continuousAt.tendsto.comp hp
    have hμ := (continuous_snd.comp continuous_snd :
      Continuous (fun q : ℝ × ℝ × ↥icm => q.2.2)).continuousAt.tendsto.comp hp
    have hv := tendstoVaguely_of_tendsto_icm hμ
    have hd := tendstoVaguely_dirac hx
    -- A converging endpoint sequence is bounded; spend half the Gaussian exponent.
    obtain ⟨R, hR⟩ := exists_forall_le_of_cauchySeq hx.abs.cauchySeq
    have hR0 : 0 ≤ R := (abs_nonneg ((pn 0).2.1)).trans (hR 0)
    let c := 1 / (2 * (t - s))
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨C, hC, hshift⟩ := GaussianAnalysis.exists_shifted_gaussian_weight_bound
      25 (c / 2) c R (by norm_num) (by linarith) hc hR0
    let E (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal
      ((1 + |u| ^ (25 : ℝ)) * Real.exp (-(c / 2 * u ^ 2)))
    let G (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal
      ((1 + |x| ^ (25 : ℝ) + |y| ^ (25 : ℝ)) * Real.exp (-(c * (x-y)^2)))
    let D := ⨆ n : ℕ, ∫⁻ u, E u ∂(pn n).2.2.1
    have hD : D < ∞ := iSup_lintegral_polynomial_gauss_lt_top_of_tendsto_icm
      (fun n => (pn n).2.2) p.2.2 hμ 25 (c / 2) (by norm_num) (by positivity)
    have hsym (x y : ℝ) : G x y = G y x := by
      dsimp [G]
      rw [show (y - x)^2 = (x - y)^2 by ring]
      congr 1
      ring
    have hbound (n : ℕ) (u : ℝ) : G u (pn n).2.1 ≤ ENNReal.ofReal C * E u := by
      rw [← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal (hshift u _ (hR n))
    have hsingle (n : ℕ) : (∫⁻ u, G u (pn n).2.1 ∂(pn n).2.2.1) ≤
        ENNReal.ofReal C * D := by
      refine (lintegral_mono (hbound n)).trans ?_
      rw [lintegral_const_mul _ (by dsimp [E]; fun_prop)]
      exact mul_le_mul_right (le_iSup (fun j => ∫⁻ u, E u ∂(pn j).2.2.1) n) _
    -- The two orientations have the same symmetric Gaussian moment bound.
    have hb : (⨆ n : ℕ, ∫⁻ x, ∫⁻ y, G x y ∂(pn n).2.2.1
        ∂Measure.dirac (pn n).2.1) < ∞ := by
      refine lt_of_le_of_lt (b := ENNReal.ofReal C * D) ?_
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
      apply iSup_le
      intro n
      rw [lintegral_dirac]
      exact (lintegral_congr fun y => hsym _ y).le.trans (hsingle n)
    have hf : (⨆ n : ℕ, ∫⁻ x, ∫⁻ y, G x y ∂Measure.dirac (pn n).2.1
        ∂(pn n).2.2.1) < ∞ := by
      refine lt_of_le_of_lt (b := ENNReal.ofReal C * D) ?_
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
      apply iSup_le
      intro n
      simp_rw [lintegral_dirac]
      exact hsingle n
    have hpair (n : ℕ) := Provider.dirac_endpoints_mem_icmm (pn n).2.1 (pn n).2.1
      (pn n).2.2.1 (pn n).2.2.1 (pn n).2.2.2 (pn n).2.2.2 25
    have hlim := Provider.dirac_endpoints_mem_icmm p.2.1 p.2.1 p.2.2.1 p.2.2.1 p.2.2.2 p.2.2.2 25
    -- Apply prop:conv:weak to each characterized family.
    constructor
    · exact hweak s t p.1 h 25 (by norm_num)
        (fun n => (pn n).2.2.1) (fun n => Measure.dirac (pn n).2.1)
        p.2.2.1 (Measure.dirac p.2.1) (fun n => (pn n).1)
        (fun n => (hpair n).1) hlim.1 ⟨c, le_rfl, hb⟩ hv hd hβ
        (fun n => backward (pn n)) (backward p) (fun n => hback (pn n)) (hback p)
    · exact hweak s t p.1 h 25 (by norm_num)
        (fun n => Measure.dirac (pn n).2.1) (fun n => (pn n).2.2.1)
        (Measure.dirac p.2.1) p.2.2.1 (fun n => (pn n).1)
        (fun n => (hpair n).2) hlim.2 ⟨c, le_rfl, hf⟩ hd hv hβ
        (fun n => forward (pn n)) (forward p) (fun n => hforw (pn n)) (hforw p)
  exact ⟨continuous_iff_seqContinuous.mpr (fun pn p hp => (hboth pn p hp).1),
    continuous_iff_seqContinuous.mpr (fun pn p hp => (hboth pn p hp).2)⟩

end GreensCDRP
end
