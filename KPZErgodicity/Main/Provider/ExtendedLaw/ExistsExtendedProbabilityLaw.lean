module

public import KPZErgodicity.Main.Provider.CesaroLaw.ExistsExtendedCesaroLimit
public import KPZErgodicity.Main.Busemann.CesaroLimitMarginals
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation
public import KPZErgodicity.Main.Busemann.CesaroPastSigma

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The extended probability law follows from `exists_extended_cesaro_limit_provider` and the Cesàro limit marginal, translation, independence, and future-pair properties. -/
theorem exists_extended_probability_law_provider
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (Q : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout T Q))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) (S : ℕ → ℝ),
        IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
        (∀ (T : ℝ) (Q : Set.Iio T),
          IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
            (hreadout T) (hkernel T) Q)) ∧
        (∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
          (hreadout T) (hkernel T) ν S) ∧
        ν.map extendedBase = P.1 ∧
        @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D) HermiteSobolev.HDual
          (extendedSigma ν) (HermiteSobolev.completedSigma P.1) extendedBase
          (extendedProbability ν) (HermiteSobolev.completedMeasure P.1) ∧
        (∀ r z : ℝ,
          @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D)
            (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) (extendedSigma ν)
            (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν)) ∧
        (∀ T : ℝ, Indep (extendedPastCocycles HermiteSobolev.HDual D T)
          (extendedFutureNoise ν W T) (extendedProbability ν)) ∧
        (∀ (T S : ℝ) (hST : S ≤ T) (lam : DenseSlopeIndex D),
          IdentDistrib (extendedFuturePair Z T lam)
            (fun p : BrownianStartSample HermiteSobolev.HDual =>
              (brownianFutureGreen (Z p.1) T,
                finiteStartIncrements S T hST (U (S, lam) p))) ν (P.1.prod BM)) ∧
        (∀ (T : ℝ) (lam : DenseSlopeIndex D) (z : ℝ),
          MeasurePreserving (futurePairSpatialTranslation T z)
            (ν.map (extendedFuturePair Z T lam)) (ν.map (extendedFuturePair Z T lam))) ∧
        ∀ (T : ℝ) (lam : DenseSlopeIndex D),
          is_spatially_ergodic_future_pair T (ν.map (extendedFuturePair Z T lam)) :=
by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- Choose the family, law, and sequence together, once for all clauses.
  obtain ⟨U, hreadout, hkernel, hU, ν, S, hν, hS, hprob, hweak⟩ :=
    exists_extended_cesaro_limit_provider ι P W hW Z hZ BM hBM D hdense
  let : IsProbabilityMeasure ν := hν
  -- Identify the base marginal and its completion.
  have hbase := cesaro_limit_map_extendedBase ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  have hcompleted := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  -- Transfer translation invariance and past-future independence to this law.
  have htranslation := extended_cesaro_limit_translation_measurePreserving ι V R P W hW
    hrecall Z hZ BM hBM D U hU hreadout hkernel ν S hS hweak
  have hindep := cesaro_limit_pastCocycles_indep_futureNoise P.1 W hW Z hZ BM hBM D
    U hU hreadout hkernel ν hbase S hS hweak
  -- The same weak limit has every future-pair law and its spatial properties.
  have hpair := fun T lam => cesaro_limit_futurePair_properties ι V R P W hW hrecall
    Z hZ BM hBM D T U hU (hreadout T) (hkernel T) ν S hS (hweak T) lam
  refine ⟨U, hreadout, hkernel, hU, ν, S, hν, hS, hprob, hweak, hbase,
    hcompleted, htranslation, hindep, ?_, ?_, ?_⟩
  · intro T S hST lam
    exact (hpair T lam).1 S hST
  · intro T lam z
    exact (hpair T lam).2.1 z
  · intro T lam
    exact (hpair T lam).2.2

end KPZErgodicity

end
