module

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Convergence.EvolutionIntegrals
import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.InitialConditions.JointPointwiseContinuity
import GreensCDRP.InitialConditions.PartitionFinite
import GreensCDRP.InitialConditions.PreservationICM
import GreensCDRP.Topology.ICM.Basic
import Mathlib.Tactic

/-!
# The positive, finite CICM readouts of the two superpositions

The range and readout facts for `thm:jcont`(ii) use `prop:IC`(i),(ii),(iv) and
`rem:ICMMdelta`, arXiv:2208.11255v3, lines 316–318, 346–357, and 1556–1560.
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped ENNReal

universe u

private theorem toReal_mem_cicm_of_withDensity {F : ℝ → ℝ≥0∞} (hFm : Measurable F)
    (hFc : Continuous (fun x => (F x).toReal)) (hF : ∀ x, 0 < F x ∧ F x < ∞)
    (hν : volume.withDensity F ∈ icm) : (fun x => (F x).toReal) ∈ cicm := by
  refine ⟨hFc, fun x => ENNReal.toReal_pos (hF x).1.ne' (hF x).2.ne, fun a ha => ?_⟩
  have h := hν.2 a ha
  rw [lintegral_withDensity_eq_lintegral_mul _ hFm (by fun_prop)] at h
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h
  rw [Pi.mul_apply, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hF x).2.ne, mul_comm]

theorem isRnField_superposition_readout_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (μ : ↥icm) (s t β : ℝ) (h : s < t),
        (∀ x, (0 < superposition (Z ω) β s t x h μ.1 ∧
          superposition (Z ω) β s t x h μ.1 < ∞) ∧
          (0 < terminalSuperposition (Z ω) β s t x h μ.1 ∧
          terminalSuperposition (Z ω) β s t x h μ.1 < ∞)) ∧
        (fun x => (superposition (Z ω) β s t x h μ.1).toReal) ∈ cicm ∧
        (fun x => (terminalSuperposition (Z ω) β s t x h μ.1).toReal) ∈ cicm := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ,
    isRnField_superposition_withDensity_mem_icm Ω P W hW Z hZ,
    isRnField_superposition_joint_continuous_ae Ω P W hW Z hZ] with ω hFin hPres hCont
  intro μ s t β h
  have : SFinite μ.1 := sFinite_of_mem_icm_union_zero (Or.inl μ.2)
  have hPos (x : ℝ) : (0 < superposition (Z ω) β s t x h μ.1 ∧
      superposition (Z ω) β s t x h μ.1 < ∞) ∧
      (0 < terminalSuperposition (Z ω) β s t x h μ.1 ∧
      terminalSuperposition (Z ω) β s t x h μ.1 < ∞) := by
    have hp := GreensCDRP.Provider.dirac_endpoints_mem_icmm x x μ.1 μ.1 μ.2 μ.2 4
    constructor
    · simpa only [measurePartition_dirac_terminal] using hFin μ.1 (Measure.dirac x) hp.1 s t β h
    · simpa only [measurePartition_dirac_initial] using hFin (Measure.dirac x) μ.1 hp.2 s t β h
  let V (p : (ℝ × ℝ × ℝ) × ℝ) := if hp : p.1.1 < p.1.2.1 then
    (superposition (Z ω) p.2 p.1.1 p.1.2.1 p.1.2.2 hp μ.1).toReal else 0
  let U (p : (ℝ × ℝ × ℝ) × ℝ) := if hp : p.1.1 < p.1.2.1 then
    (terminalSuperposition (Z ω) p.2 p.1.1 p.1.2.1 p.1.2.2 hp μ.1).toReal else 0
  have hVU := hCont μ.1 μ.1 μ.2 μ.2 V U
    (fun _ hp => by dsimp only [V]; rw [dite_eq_left hp])
    (fun _ hp => by dsimp only [U]; rw [dite_eq_left hp])
  let j (x : ℝ) : (ℝ × ℝ × ℝ) × ℝ := ((s, t, x), β)
  have hj : Continuous j := by dsimp [j]; fun_prop
  have hj' (x : ℝ) : j x ∈ strictTimeOrderedTriples ×ˢ (univ : Set ℝ) := ⟨h, mem_univ _⟩
  have hFc : Continuous (fun x => (superposition (Z ω) β s t x h μ.1).toReal) := by
    simpa only [Function.comp_def, V, j, dite_eq_left h] using hVU.1.comp_continuous hj hj'
  have hGc : Continuous (fun x => (terminalSuperposition (Z ω) β s t x h μ.1).toReal) := by
    simpa only [Function.comp_def, U, j, dite_eq_left h] using hVU.2.comp_continuous hj hj'
  have hFm : Measurable (fun x => superposition (Z ω) β s t x h μ.1) := by
    rw [show (fun x => superposition (Z ω) β s t x h μ.1) =
      (fun x => ENNReal.ofReal (superposition (Z ω) β s t x h μ.1).toReal) from
        funext fun x => (ENNReal.ofReal_toReal (hPos x).1.2.ne).symm]
    exact hFc.measurable.ennreal_ofReal
  have hGm : Measurable (fun x => terminalSuperposition (Z ω) β s t x h μ.1) := by
    rw [show (fun x => terminalSuperposition (Z ω) β s t x h μ.1) =
      (fun x => ENNReal.ofReal (terminalSuperposition (Z ω) β s t x h μ.1).toReal) from
        funext fun x => (ENNReal.ofReal_toReal (hPos x).2.2.ne).symm]
    exact hGc.measurable.ennreal_ofReal
  exact ⟨hPos, toReal_mem_cicm_of_withDensity hFm hFc (fun x => (hPos x).1)
    (hPres μ.1 μ.1 μ.2 μ.2 s t β h).1,
    toReal_mem_cicm_of_withDensity hGm hGc (fun x => (hPos x).2)
      (hPres μ.1 μ.1 μ.2 μ.2 s t β h).2⟩

end GreensCDRP
end
