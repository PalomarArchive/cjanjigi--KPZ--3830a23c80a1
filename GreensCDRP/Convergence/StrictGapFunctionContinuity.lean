module

public import GreensCDRP.Topology.ICM.Nonzero

public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Constructions
import GreensCDRP.Convergence.DiracSuperpositionLimit
import GreensCDRP.Convergence.ICMGaussianBound
import GreensCDRP.Convergence.InitialDataContinuity
import GreensCDRP.Convergence.LocallyUniformOutput
import GreensCDRP.Convergence.MeasureValuedJointContinuity
import GreensCDRP.Convergence.SuperpositionReadouts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Sequences

/-!
# Function-valued joint continuity on strictly ordered times

The Gaussian coordinates come from the measure-valued clause of `thm:jcont`. The compact
subsequence argument on lines 1556–1560 uses moving Dirac masses in `prop:conv`(i).
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped ENNReal

universe u

private theorem gaussian_integral_withDensity {d : ℝ → ℝ≥0∞}
    (hd : Continuous fun x => (d x).toReal) (hfin : ∀ x, d x < ∞) (a : ℝ) :
    (∫ x, Real.exp (-(a * x ^ 2)) ∂(volume.withDensity d)) =
      ∫ x, Real.exp (-(a * x ^ 2)) * (d x).toReal := by
  have hmeas : Measurable d := by
    rw [show d = (fun x => ENNReal.ofReal (d x).toReal) from
      funext fun x => (ENNReal.ofReal_toReal (hfin x).ne).symm]
    exact hd.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ hfin)]
  simp only [smul_eq_mul, mul_comm]

/-- The strict-gap function-valued clause of `thm:jcont`. -/
theorem Convergence.superposition_function_joint_continuous_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    let tM : TopologicalSpace ↥icm := icmNonzeroTopology
      ∀ᵐ ω ∂P,
        (∃ F G : (ℝ × ↥icm × ({q : ℝ × ℝ // q.1 < q.2})) → ↥cicm,
          (∀ q, (F q).1 =
              (fun x => (superposition (Z ω) q.1 q.2.2.1.1 q.2.2.1.2 x
                q.2.2.2 q.2.1.1).toReal) ∧
            (G q).1 =
              (fun y => (terminalSuperposition (Z ω) q.1 q.2.2.1.1 q.2.2.1.2 y
                q.2.2.2 q.2.1.1).toReal)) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 < q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 < q.2}) tM
            inferInstance)) cicmTopology F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 < q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 < q.2}) tM
            inferInstance)) cicmTopology G) := by
  intro Ω _ P _ W hW Z hZ
  dsimp only
  filter_upwards [Convergence.superposition_measure_joint_continuous_ae Ω P W hW Z hZ,
    tendsto_superpositions_of_tendstoVaguely_and_gaussian_bound_ae Ω P W hW Z hZ,
    isRnField_superposition_readout_ae Ω P W hW Z hZ] with ω hMeasure hDirac hRead
  let tM : TopologicalSpace ↥icm := icmNonzeroTopology
  let _ : TopologicalSpace ↥icm := tM
  let _ : TopologicalSpace ↥cicm := cicmTopology
  have : FirstCountableTopology ↥icm := firstCountableTopology_icm_subspace
  let X := ℝ × ↥icm × {q : ℝ × ℝ // q.1 < q.2}
  let Y := ℝ × ↥icm × {q : ℝ × ℝ // q.1 ≤ q.2}
  let incl (p : X) : Y := (p.1, p.2.1, ⟨p.2.2.1, p.2.2.2.le⟩)
  have hIncl : Continuous incl := by
    have hst : Continuous (fun p : X => p.2.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (hst.subtype_mk _))
  obtain ⟨FM, GM, hMval, hMF, hMG⟩ := hMeasure
  let F (p : X) : ↥cicm :=
    ⟨(fun x => (superposition (Z ω) p.1 p.2.2.1.1 p.2.2.1.2 x p.2.2.2 p.2.1.1).toReal),
      (hRead p.2.1 p.2.2.1.1 p.2.2.1.2 p.1 p.2.2.2).2.1⟩
  let G (p : X) : ↥cicm :=
    ⟨(fun x => (terminalSuperposition (Z ω) p.1 p.2.2.1.1 p.2.2.1.2 x p.2.2.2 p.2.1.1).toReal),
      (hRead p.2.1 p.2.2.1.1 p.2.2.1.2 p.1 p.2.2.2).2.2⟩
  have hFGauss (p : X) (a : ℝ) :
      (∫ x, Real.exp (-(a * x ^ 2)) ∂(FM (incl p)).1) =
        ∫ x, Real.exp (-(a * x ^ 2)) * (F p).1 x := by
    rw [(hMval (incl p)).1, initialMeasureEvolution, dite_eq_left p.2.2.2]
    exact gaussian_integral_withDensity (F p).2.1
      (fun x => ((hRead p.2.1 p.2.2.1.1 p.2.2.1.2 p.1 p.2.2.2).1 x).1.2) a
  have hGGauss (p : X) (a : ℝ) :
      (∫ x, Real.exp (-(a * x ^ 2)) ∂(GM (incl p)).1) =
        ∫ x, Real.exp (-(a * x ^ 2)) * (G p).1 x := by
    rw [(hMval (incl p)).2, terminalMeasureEvolution, dite_eq_left p.2.2.2]
    exact gaussian_integral_withDensity (G p).2.1
      (fun x => ((hRead p.2.1 p.2.2.1.1 p.2.2.1.2 p.1 p.2.2.2).1 x).2.2) a
  have hBoth (qn : ℕ → X) (q : X) (hqn : Tendsto qn atTop (𝓝 q)) :
      Tendsto (fun n => F (qn n)) atTop (𝓝 (F q)) ∧
        Tendsto (fun n => G (qn n)) atTop (𝓝 (G q)) := by
    have hμ : Tendsto (fun n => (qn n).2.1) atTop (𝓝 q.2.1) :=
      (continuous_fst.comp continuous_snd : Continuous (fun p : X => p.2.1)).continuousAt.tendsto.comp hqn
    have hβ : Tendsto (fun n => (qn n).1) atTop (𝓝 q.1) :=
      (continuous_fst : Continuous (fun p : X => p.1)).continuousAt.tendsto.comp hqn
    have hst : Tendsto (fun n => (qn n).2.2.1) atTop (𝓝 q.2.2.1) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd) :
        Continuous (fun p : X => p.2.2.1)).continuousAt.tendsto.comp hqn
    have hs : Tendsto (fun n => (qn n).2.2.1.1) atTop (𝓝 q.2.2.1.1) :=
      continuous_fst.continuousAt.tendsto.comp hst
    have ht : Tendsto (fun n => (qn n).2.2.1.2) atTop (𝓝 q.2.2.1.2) :=
      continuous_snd.continuousAt.tendsto.comp hst
    have hMoving (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) (xn : ℕ → ℝ) (x : ℝ)
        (hx : Tendsto xn atTop (𝓝 x)) :
        Tendsto (fun n => (F (qn (u n))).1 (xn n)) atTop (𝓝 ((F q).1 x)) ∧
          Tendsto (fun n => (G (qn (u n))).1 (xn n)) atTop (𝓝 ((G q).1 x)) :=
      hDirac q.2.2.1.1 q.2.2.1.2 q.1 x q.2.2.2
        (fun n => (qn (u n)).2.2.1.1) (fun n => (qn (u n)).2.2.1.2)
        (fun n => (qn (u n)).1) xn (fun n => (qn (u n)).2.2.2)
        (hs.comp hu) (ht.comp hu) (hβ.comp hu) hx (fun n => (qn (u n)).2.1) q.2.1
        (tendstoVaguely_of_tendsto_icm (hμ.comp hu))
        (iSup_lintegral_gauss_lt_top_of_tendsto_icm (hμ.comp hu))
    have hFM : Tendsto (fun n => FM (incl (qn n))) atTop (𝓝 (FM (incl q))) :=
      (hMF.comp hIncl).continuousAt.tendsto.comp hqn
    have hGM : Tendsto (fun n => GM (incl (qn n))) atTop (𝓝 (GM (incl q))) :=
      (hMG.comp hIncl).continuousAt.tendsto.comp hqn
    exact ⟨tendsto_cicm_of_locallyUniform_and_gaussian
      (fun _ hK => tendstoUniformlyOn_of_tendsto_along_subseq (F q).2.1 hK
        (fun u hu xn x hx => (hMoving u hu xn x hx).1))
      (fun a ha => by simpa only [hFGauss] using (tendsto_icm_subspace_iff.mp hFM).2 a ha),
      tendsto_cicm_of_locallyUniform_and_gaussian
        (fun _ hK => tendstoUniformlyOn_of_tendsto_along_subseq (G q).2.1 hK
          (fun u hu xn x hx => (hMoving u hu xn x hx).2))
        (fun a ha => by simpa only [hGGauss] using (tendsto_icm_subspace_iff.mp hGM).2 a ha)⟩
  refine ⟨F, G, (fun _ => ⟨rfl, rfl⟩), ?_, ?_⟩
  · exact continuous_iff_seqContinuous.mpr fun qn q hqn => (hBoth qn q hqn).1
  · exact continuous_iff_seqContinuous.mpr fun qn q hqn => (hBoth qn q hqn).2

end GreensCDRP

end
