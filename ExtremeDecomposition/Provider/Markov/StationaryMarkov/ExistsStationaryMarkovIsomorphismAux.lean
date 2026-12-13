module

public import ExtremeDecomposition.Frozen.Core.Barycentre.PreservesConvexStructure
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IsStationaryMarkovLaw
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
public import ExtremeDecomposition.Proofs.MarkovMarginalBind

/-!
The inverse in Dynkin §12.2 is the time-zero marginal. Path stationarity makes
all marginals equal, and (9.4) makes this common marginal stationary for the
one-step transition. Coordinate pushforward preserves the barycentre formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2: a stationary path law has the same marginal at every integer time. -/
theorem stationaryMarkovLaw_marginal_eq_zero {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (P : stationaryMarkovLaws p) (t : ℤ) :
    P.val.map (processCoordinate t) = P.val.map (processCoordinate (0 : ℤ)) := by
  have hcoord : Measurable (processCoordinate (E := fun _ : ℤ => E) 0) :=
    measurable_pi_apply 0
  -- Push the shift-invariance identity forward by the time-zero coordinate.
  apply Subtype.ext
  change (P.val : Measure (ℤ → E)).map (processCoordinate t) =
    (P.val : Measure (ℤ → E)).map (processCoordinate (0 : ℤ))
  calc
    _ = ((P.val : Measure (ℤ → E)).map (integerShift t)).map
        (processCoordinate (0 : ℤ)) := by
      rw [Measure.map_map hcoord (P.property.2 t).measurable]
      congr 1
      funext ω
      change ω t = ω (0 + t)
      rw [zero_add]
    _ = _ := by rw [(P.property.2 t).map_eq]

/-- Dynkin §12.2, using (9.4) at times zero and one: the time-zero marginal
of a stationary Markov path law is a stationary distribution. -/
theorem stationaryMarkovLaw_zero_marginal_mem {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (P : stationaryMarkovLaws p) :
    P.val.map (processCoordinate (0 : ℤ)) ∈ stationaryDistributions p := by
  -- The adjacent-time case of (9.4) identifies the one-step marginal transition.
  have hbind := markovLaw_marginal_bind (discreteTransitions p) P.val P.property.1
    (s := 0) (t := 1) (by decide)
  rw [stationaryMarkovLaw_marginal_eq_zero p P 1] at hbind
  have hkernel : discreteTransitions p 0 1 (by decide) = p.val := by
    simp only [discreteTransitions, sub_zero, Int.toNat_one, pow_one]
  rw [hkernel] at hbind
  -- Evaluate the bind identity to obtain the invariant-measure definition.
  intro A hA
  refine ⟨p.val.measurable_coe hA, ?_⟩
  exact (congrArg (fun μ : Measure E => μ A) hbind).symm.trans
    (Measure.bind_apply hA p.val.measurable.aemeasurable)

/-- Dynkin §§2.1 and 12.2: taking the time-zero marginal is measurable and
preserves arbitrary barycentres on the class of stationary Markov path laws. -/
theorem stationaryMarkovLaw_zero_marginal_preservesConvexStructure
    {E : Type*} [MeasurableSpace E] (p : MarkovKernel E) :
    PreservesConvexStructure (stationaryMarkovLaws p) (stationaryDistributions p)
      (fun P => ⟨P.val.map (processCoordinate (0 : ℤ)),
        stationaryMarkovLaw_zero_marginal_mem p P⟩) := by
  let R : stationaryMarkovLaws p → stationaryDistributions p := fun P =>
    ⟨P.val.map (processCoordinate (0 : ℤ)), stationaryMarkovLaw_zero_marginal_mem p P⟩
  have hcoord : Measurable (processCoordinate (E := fun _ : ℤ => E) 0) :=
    measurable_pi_apply 0
  -- The Giry pushforward is measurable, also on the two trace subtypes.
  have hR : Measurable R := by
    apply Measurable.subtype_mk
    apply Measurable.subtype_mk
    exact (Measure.measurable_map _ hcoord).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨hR, ?_⟩
  intro μ P hμ A hA
  have heval : Measurable (fun ν : stationaryDistributions p => (ν.val : Measure E) A) :=
    (Measure.measurable_coe hA).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  refine ⟨heval, ?_⟩
  -- Apply the path barycentre equation to the coordinate preimage of the event.
  have hpreimage := (hμ (processCoordinate (0 : ℤ) ⁻¹' A) (hA.preimage hcoord)).2
  calc
    ((R P).val : Measure E) A =
        (P.val : Measure (ℤ → E)) (processCoordinate (0 : ℤ) ⁻¹' A) :=
      ProbabilityMeasure.map_apply' P.val hcoord.aemeasurable hA
    _ = ∫⁻ Q : stationaryMarkovLaws p,
        (Q.val : Measure (ℤ → E)) (processCoordinate (0 : ℤ) ⁻¹' A)
        ∂(μ : Measure (stationaryMarkovLaws p)) := hpreimage
    _ = ∫⁻ Q : stationaryMarkovLaws p, ((R Q).val : Measure E) A
        ∂(μ : Measure (stationaryMarkovLaws p)) := by
      apply lintegral_congr
      intro Q
      exact (ProbabilityMeasure.map_apply' Q.val hcoord.aemeasurable hA).symm
    _ = ∫⁻ ν : stationaryDistributions p, (ν.val : Measure E) A
        ∂(μ.map R : Measure (stationaryDistributions p)) :=
      (lintegral_map heval hR).symm

end ExtremeDecomposition

end
