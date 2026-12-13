module

public import KPZErgodicity.Main.Busemann.CesaroLimitMarginals
public import KPZErgodicity.Main.Green.StationaryBusemannRationalLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

/-- The dense-slope spatial field of the extended law has the Brownian law,
by `finite_start_spatial_brownian_law_provider` and the future-pair certificate
of `exists_extended_probability_law_provider`. -/
theorem extended_dense_slope_spatial_brownian_law
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hpair : ∀ (T S : ℝ) (hST : S ≤ T) (lam : DenseSlopeIndex D),
      IdentDistrib (extendedFuturePair Z T lam)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T,
            finiteStartIncrements S T hST (U (S, lam) p))) ν (P.1.prod BM))
    (t : ℝ) (lam : DenseSlopeIndex D) :
    @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (extendedSigma ν) inferInstance inferInstance
      (fun p => ⟨fun q => extendedBusemann p lam ((t, q.1), (t, q.2)),
        (extendedBusemann p lam).continuous.comp (by fun_prop)⟩)
      (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Evaluate the second coordinate of the future pair at the fixed time.
  let E : FutureGreenCocycle t → C(ℝ × ℝ, ℝ) := fun a =>
    ⟨fun q => a.2 ((⟨t, le_rfl⟩, q.1), (⟨t, le_rfl⟩, q.2)),
      a.2.continuous.comp (by fun_prop)⟩
  have hE : Measurable E := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun a : FutureGreenCocycle t => a.2 ((⟨t, le_rfl⟩, q.1), (⟨t, le_rfl⟩, q.2)))
    exact (ContinuousMap.measurable_eval _).comp measurable_snd
  have hread := (hpair t t le_rfl lam).comp hE
  -- The readout is the literal spatial restriction on both sides.
  have hspatial : IdentDistrib
      (fun p : ExtendedSpace HermiteSobolev.HDual D =>
        (⟨fun q => extendedBusemann p lam ((t, q.1), (t, q.2)),
          (extendedBusemann p lam).continuous.comp (by fun_prop)⟩ : C(ℝ × ℝ, ℝ)))
      (fun p => finiteStartSpatialIncrements t t le_rfl (U (t, lam) p))
      ν (P.1.prod BM) := hread
  have hfinite := finite_start_spatial_brownian_law_provider P.1 W hW Z hZ BM hBM
    lam t t le_rfl (U (t, lam)) (hU t lam)
  have hraw := hspatial.trans hfinite
  -- Project the Brownian coordinate from the product law.
  have hb : Measurable (fun B : C(ℝ, ℝ) => brownianSpatialIncrements B lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun B : C(ℝ, ℝ) => B q.2 - B q.1 + (lam : ℝ) * (q.2 - q.1))
    fun_prop
  have hproj : IdentDistrib (fun p : BrownianStartSample HermiteSobolev.HDual =>
      brownianSpatialIncrements p.2 lam) (fun B => brownianSpatialIncrements B lam)
      (P.1.prod BM) BM := by
    refine ⟨hb.comp measurable_snd |>.aemeasurable, hb.aemeasurable, ?_⟩
    change Measure.map ((fun B => brownianSpatialIncrements B lam) ∘ Prod.snd) (P.1.prod BM) = _
    rw [← Measure.map_map hb measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hfinal := hraw.trans hproj
  -- Completion leaves the extended readout law unchanged.
  have hc := identDistrib_completion_source ν (IdentDistrib.refl hfinal.aemeasurable_fst)
  refine @IdentDistrib.mk (NullMeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) ν) _ _ _ _ _ _ _ _ _ hc.aemeasurable_fst hfinal.aemeasurable_snd ?_
  exact (map_completion_of_aemeasurable ν hfinal.aemeasurable_fst).trans hfinal.map_eq

end KPZErgodicity

end
