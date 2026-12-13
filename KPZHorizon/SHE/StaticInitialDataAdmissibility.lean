module

public import GreensCDRP.Frozen.SHE.SheInitialData
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import KPZErgodicity.Frozen.Main.StaticData.StationaryDatumMemInitialDataClassOfLocallyBoundedAboveLog
public import KPZErgodicity.Main.Data.StaticSufficiency

@[expose] public section

namespace KPZHorizon

open MeasureTheory Filter

/-- H `ZZf`, used in `thm:SHE_Buse_unique` (KH-E34): every positive Borel
profile in the full static class is admissible SHE initial data. -/
theorem she_initial_data_of_mem_static_initial_data_class
    {lam : ℝ} {g : ℝ → KPZErgodicity.AppendixC.PositiveReal}
    (hg : g ∈ KPZErgodicity.staticInitialDataClass lam) :
    GreensCDRP.she_initial_data (fun x => (g x : ℝ)) := by
  -- Static sufficiency supplies the sealed line-data conditions at every slope.
  have hstationary : KPZErgodicity.AppendixC.stationaryDatum g ∈
      KPZErgodicity.AppendixC.initialDataClass lam :=
    KPZErgodicity.stationary_datum_mem_initial_data_class_of_locally_bounded_above_log
      lam g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
  have htail := KPZErgodicity.eventually_log_tail_of_mem_initial_data_class
    lam (KPZErgodicity.AppendixC.stationaryDatum g) hstationary
  -- The negative-time filter is nontrivial, so one stationary slice gives a tail bound.
  have : NeBot KPZErgodicity.AppendixC.negativeInfinity := by
    apply NeBot.comap_of_range_mem (inferInstance : NeBot (atBot : Filter ℝ))
    rw [Subtype.range_coe_subtype]
    exact (eventually_lt_atBot (0 : ℝ)).mono fun _ hx => hx
  obtain ⟨r, C, R, hC, ht⟩ := htail.exists
  have hlog : ∀ x : ℝ, R ≤ |x| → Real.log (g x : ℝ) ≤ C * (1 + |x|) := ht
  -- The compact logarithmic bound gives local integrability of the original profile.
  have hlocal : LocallyIntegrable (fun x => (g x : ℝ)) volume :=
    KPZErgodicity.AppendixC.static_locallyIntegrable g hg.1 hg.2.1
  -- Subtype measurability and positivity, together with the tail, give SHE admissibility.
  refine ⟨hg.1.subtype_val.aemeasurable, fun x => (g x).property, ?_⟩
  intro a ha
  exact KPZErgodicity.gaussian_weight_integrable_of_log_tail
    g hg.1 hlocal C R hC hlog a ha

end KPZHorizon

end
