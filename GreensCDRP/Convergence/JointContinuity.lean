module

public import GreensCDRP.Topology.ICM.Nonzero

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Constructions
import GreensCDRP.Convergence.FunctionValuedDiagonalContinuity
import GreensCDRP.Convergence.InitialDataContinuity
import GreensCDRP.Convergence.MeasureValuedJointContinuity
import GreensCDRP.Convergence.StrictGapFunctionContinuity
import GreensCDRP.Convergence.SuperpositionReadouts
import GreensCDRP.InitialConditions.CICMInitialLimit

/-!
# Joint continuity of the solution semigroup

The three clauses and the finite-positive guards of `thm:jcont` hold on one probability-one
event. The diagonal function-data argument uses the uniform initial-condition estimate of
`prop:IC`(vi).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- `thm:jcont`: the solution evolution is jointly continuous on one event. -/
theorem Convergence.superposition_joint_continuous_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    let tM : TopologicalSpace ↥icm := icmNonzeroTopology
      ∀ᵐ ω ∂P,
        (∀ (μ : ↥icm) (s t x β : ℝ) (h : s < t),
          0 < superposition (Z ω) β s t x h μ.1 ∧
          superposition (Z ω) β s t x h μ.1 < ∞ ∧
          0 < terminalSuperposition (Z ω) β s t x h μ.1 ∧
          terminalSuperposition (Z ω) β s t x h μ.1 < ∞) ∧
        (∀ (f : ↥cicm) (s t x β : ℝ) (h : s < t),
          0 < superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) ∧
          superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) < ∞ ∧
          0 < terminalSuperposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) ∧
          terminalSuperposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) < ∞) ∧
        (∃ F G : (ℝ × ↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥icm,
          (∀ q, (F q).1 = initialMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2 ∧
            (G q).1 = terminalMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 ≤ q.2}) tM
            inferInstance)) tM F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 ≤ q.2}) tM
            inferInstance)) tM G) ∧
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
            inferInstance)) cicmTopology G) ∧
        (∃ F G : (ℝ × ↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥cicm,
          (∀ (β : ℝ) (f : ↥cicm) (s t : ℝ) (h : s < t),
            (F (β, f, ⟨(s, t), h.le⟩)).1 =
                (fun x => (superposition (Z ω) β s t x h
                  (volume.withDensity (fun y => ENNReal.ofReal (f.1 y)))).toReal) ∧
              (G (β, f, ⟨(s, t), h.le⟩)).1 =
                (fun y => (terminalSuperposition (Z ω) β s t y h
                  (volume.withDensity (fun x => ENNReal.ofReal (f.1 x)))).toReal)) ∧
          (∀ (β : ℝ) (f : ↥cicm) (t : ℝ),
            (F (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1 ∧
              (G (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥cicm ({q : ℝ × ℝ // q.1 ≤ q.2}) cicmTopology
            inferInstance)) cicmTopology F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥cicm ({q : ℝ × ℝ // q.1 ≤ q.2}) cicmTopology
            inferInstance)) cicmTopology G) :=
  by
    intro Ω _ P _ W hW Z hZ
    dsimp only
    filter_upwards [isRnField_superposition_readout_ae Ω P W hW Z hZ,
      Convergence.superposition_measure_joint_continuous_ae Ω P W hW Z hZ,
      Convergence.superposition_function_joint_continuous_ae Ω P W hW Z hZ,
      isRnField_superposition_cicm_initial_limit Ω P W hW Z hZ] with ω hRead hI hII hInit
    have hFinitePositive (μ : ↥icm) (s t x β : ℝ) (h : s < t) :
        0 < superposition (Z ω) β s t x h μ.1 ∧
        superposition (Z ω) β s t x h μ.1 < ∞ ∧
        0 < terminalSuperposition (Z ω) β s t x h μ.1 ∧
        terminalSuperposition (Z ω) β s t x h μ.1 < ∞ := by
      obtain ⟨⟨hFpos, hFfin⟩, hGpos, hGfin⟩ := (hRead μ s t β h).1 x
      exact ⟨hFpos, hFfin, hGpos, hGfin⟩
    refine ⟨hFinitePositive, ?_, hI, hII, ?_⟩
    · intro f s t x β h
      exact hFinitePositive
        ⟨volume.withDensity (fun y => ENNReal.ofReal (f.1 y)), withDensity_cicm_mem_icm f⟩
        s t x β h
    · exact cicm_joint_continuity_of_measure_clauses (Z ω) hFinitePositive hI hII hInit.2

end GreensCDRP

end
