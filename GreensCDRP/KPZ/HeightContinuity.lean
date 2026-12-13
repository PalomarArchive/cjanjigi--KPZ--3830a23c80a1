module

public import GreensCDRP.Frozen.Assumptions.CKPZ
public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Constructions

import GreensCDRP.Convergence.JointContinuity
import GreensCDRP.Topology.CKPZ.ExpLog
import Mathlib.Tactic

/-!
# Hopf–Cole height continuity

`cor:KPZ`, by composing the forward map of `thm:jcont`(iii)
with the exponential and logarithm transformations.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Topology
open scoped ENNReal

universe u

/-- The ω-wise implication: guard (b) and part (iii) of `thm:jcont` give `cor:KPZ`. -/
private theorem kpz_of_jcont_iii (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hB : ∀ (f : ↥cicm) (s t x β : ℝ) (h : s < t),
      0 < superposition z β s t x h
        (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) ∧
      superposition z β s t x h
        (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) < ∞ ∧
      0 < terminalSuperposition z β s t x h
        (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) ∧
      terminalSuperposition z β s t x h
        (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) < ∞)
    (hIII : ∃ F G : (ℝ × ↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥cicm,
      (∀ (β : ℝ) (f : ↥cicm) (s t : ℝ) (h : s < t),
        (F (β, f, ⟨(s, t), h.le⟩)).1 =
            (fun x => (superposition z β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (f.1 y)))).toReal) ∧
          (G (β, f, ⟨(s, t), h.le⟩)).1 =
            (fun y => (terminalSuperposition z β s t y h
              (volume.withDensity (fun x => ENNReal.ofReal (f.1 x)))).toReal)) ∧
      (∀ (β : ℝ) (f : ↥cicm) (t : ℝ),
        (F (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1 ∧
          (G (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1) ∧
      @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
        inferInstance (@instTopologicalSpaceProd ↥cicm ({q : ℝ × ℝ // q.1 ≤ q.2}) cicmTopology
        inferInstance)) cicmTopology F ∧
      @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
        inferInstance (@instTopologicalSpaceProd ↥cicm ({q : ℝ × ℝ // q.1 ≤ q.2}) cicmTopology
        inferInstance)) cicmTopology G) :
    (∀ (f : ↥ckpz) (s t x β : ℝ) (h : s < t),
      0 < superposition z β s t x h
        (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) ∧
      superposition z β s t x h
        (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) < ∞) ∧
    ∃ F : (ℝ × ↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥ckpz,
      (∀ (β : ℝ) (f : ↥ckpz) (s t : ℝ) (h : s < t),
        (F (β, f, ⟨(s, t), h.le⟩)).1 =
          (fun x => Real.log ((superposition z β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y))))).toReal))) ∧
      (∀ (β : ℝ) (f : ↥ckpz) (s : ℝ), (F (β, f, ⟨(s, s), le_refl s⟩)).1 = f.1) ∧
      @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2}))
        inferInstance (@instTopologicalSpaceProd ↥ckpz ({q : ℝ × ℝ // q.1 ≤ q.2}) ckpzTopology
        inferInstance)) ckpzTopology F := by
  obtain ⟨F, G, hlt, hdiag, hF, -⟩ := hIII
  -- Exponentiate the initial height, evolve its density, then take the logarithm.
  refine ⟨fun f s t x β h => ?_, fun q => logCICM (F (q.1, expCKPZ q.2.1, q.2.2)), ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := hB (expCKPZ f) s t x β h
    exact ⟨h1, h2⟩
  · intro β f s t h
    funext x
    show Real.log ((F (β, expCKPZ f, ⟨(s, t), h.le⟩)).1 x) = _
    rw [(hlt β (expCKPZ f) s t h).1]
    rfl
  · intro β f s
    -- On the time diagonal, logarithm cancels exponentiation of the initial height.
    funext x
    show Real.log ((F (β, expCKPZ f, ⟨(s, s), le_refl s⟩)).1 x) = f.1 x
    rw [(hdiag β (expCKPZ f) s).1]
    exact Real.log_exp (f.1 x)
  · let _ : TopologicalSpace ↥cicm := cicmTopology
    let _ : TopologicalSpace ↥ckpz := ckpzTopology
    -- Compose the continuous exponential coordinates, density evolution, and logarithm.
    have hE : Continuous expCKPZ := continuous_expCKPZ
    have hΦ : Continuous (fun q : ℝ × ↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2}) =>
        (q.1, expCKPZ q.2.1, q.2.2)) :=
      continuous_fst.prodMk ((hE.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    have hFΦ : Continuous (fun q : ℝ × ↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2}) =>
        F (q.1, expCKPZ q.2.1, q.2.2)) := hF.comp hΦ
    exact continuous_logCICM.comp hFΦ

/-- `cor:KPZ`: the Hopf–Cole height evolution is almost surely jointly continuous,
including the time diagonal, by transporting `thm:jcont`(iii) through exp/log. -/
theorem KPZ.kpz_height_continuous_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P,
        (∀ (f : ↥ckpz) (s t x β : ℝ) (h : s < t),
          0 < superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) ∧
          superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y)))) < ∞) ∧
        ∃ F : (ℝ × ↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥ckpz,
          (∀ (β : ℝ) (f : ↥ckpz) (s t : ℝ) (h : s < t),
            (F (β, f, ⟨(s, t), h.le⟩)).1 =
              (fun x => Real.log ((superposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f.1 y))))).toReal))) ∧
          (∀ (β : ℝ) (f : ↥ckpz) (s : ℝ), (F (β, f, ⟨(s, s), le_refl s⟩)).1 = f.1) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥ckpz × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥ckpz ({q : ℝ × ℝ // q.1 ≤ q.2}) ckpzTopology
            inferInstance)) ckpzTopology F :=
  by
    intro Ω _ P _ W hW Z hZ
    filter_upwards [Convergence.superposition_joint_continuous_ae Ω P W hW Z hZ]
      with ω ⟨_hA, hB, _hMeasure, _hStrict, hIII⟩
    exact kpz_of_jcont_iii (Z ω) hB hIII

end GreensCDRP
end
