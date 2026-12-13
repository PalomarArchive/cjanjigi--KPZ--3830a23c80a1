module

public import KPZErgodicity.Frozen.Main.PolymerOrder.PolymerPathStochLe
public import KPZErgodicity.Main.Polymer.FiniteBoundaryStochMono
public import GreensCDRP.Polymer.Provider.M2MExistsUnique

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal

/-- `eq:stochmon`: ordered point endpoints and ordered terminal endpoints for
an ICM initial condition give ordered full polymer path laws. -/
theorem finite_polymer_stochastic_order_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t : ℝ) (hst : s < t) (u x v y : ℝ), u ≤ x → v ≤ y →
      (∀ Q R : GreensCDRP.PathLaw s t,
        GreensCDRP.IsP2PPolymer (Z ω) 1 s u t v hst Q →
        GreensCDRP.IsP2PPolymer (Z ω) 1 s x t y hst R →
          polymer_path_stoch_le s t Q R) ∧
      ∀ (f : ↥GreensCDRP.icm) (Q R : GreensCDRP.PathLaw s t),
        is_icm_dirac_polymer (Z ω) s t hst f.1 v Q →
        is_icm_dirac_polymer (Z ω) s t hst f.1 y R →
          polymer_path_stoch_le s t Q R := by
  classical
  filter_upwards [GreensCDRP.Provider.polymer_stochastic_monotonicity_ae Ω P W hW Z hZ,
    GreensCDRP.existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    GreensCDRP.existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ,
    icm_dirac_polymer_stoch_mono_ae_provider P W hW Z hZ,
    existsUnique_icm_dirac_polymer_ae_provider P W hW Z hZ] with ω ho hp hm hi hu
  intro s t hst u x v y hux hvy
  have hd (a : ℝ) : Measure.dirac a ∈ GreensCDRP.icm := by
    refine ⟨Measure.dirac_ne_zero, ?_⟩
    intro c _
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  choose H hH using fun a b => (hp s a t b 1 hst).exists
  -- Identify each point law with its double-Dirac mixture.
  have hasM (a b : ℝ) (Q : GreensCDRP.PathLaw s t)
      (hQ : GreensCDRP.IsP2PPolymer (Z ω) 1 s a t b hst Q) :
      ∃ K, GreensCDRP.IsM2MPolymer (Z ω) 1 s t hst
        (Measure.dirac a) (Measure.dirac b) K Q := by
    have hpair : (Measure.dirac a, Measure.dirac b) ∈ GreensCDRP.icmm 4 :=
      (GreensCDRP.Provider.dirac_endpoints_mem_icmm a b (Measure.dirac b)
        (Measure.dirac a) (hd b) (hd a) 4).2
    obtain ⟨M, hM, _⟩ := hm 1 s t hst (Measure.dirac a) (Measure.dirac b) hpair H hH
    have he : M = Q := (GreensCDRP.eq_p2p_of_isM2MPolymer_dirac hM).trans
      ((hp s a t b 1 hst).unique (hH a b) hQ)
    exact ⟨H, he ▸ hM⟩
  -- Continuous-test order extends to the stated Borel tests.
  have extend (Q R : GreensCDRP.PathLaw s t) (h : GreensCDRP.StochLE Q.toMeasure R.toMeasure) :
      polymer_path_stoch_le s t Q R := by
    refine ⟨h, ?_⟩
    intro F hF
    exact PathLaws.integral_increasing_borel_path_test_le_of_continuous Q R h.2.2
      F hF.1 hF.2.1 hF.2.2
  have refl (Q : GreensCDRP.PathLaw s t) : GreensCDRP.StochLE Q.toMeasure Q.toMeasure := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    intro F hb _
    obtain ⟨C, hC⟩ := hb
    have hint : Integrable F Q.toMeasure := Integrable.of_bound F.continuous.measurable.aestronglyMeasurable C
      (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hC X))
    exact ⟨hint, hint, le_rfl⟩
  constructor
  · intro Q R hQ hR
    -- Compare through the point law with endpoints (x,v).
    let T := H x v
    have hfirst : GreensCDRP.StochLE Q.toMeasure T.toMeasure := by
      rcases lt_or_eq_of_le hux with hlt | he
      · have haux := ho s t hst 1 v (v+1) (lt_add_one v) u x hlt
          ⟨Measure.dirac x, hd x⟩ ⟨Measure.dirac v, hd v⟩ Q T (H x v) (H x (v+1))
          (hasM u v Q hQ) (hasM x v T (hH x v))
          (hasM x v _ (hH x v)) (hasM x (v+1) _ (hH x (v+1)))
        exact haux.1
      · subst x
        have heq : Q = T := (hp s u t v 1 hst).unique hQ (hH u v)
        rw [heq]
        exact refl T
    have hsecond : GreensCDRP.StochLE T.toMeasure R.toMeasure := by
      rcases lt_or_eq_of_le hvy with hlt | he
      · have haux := ho s t hst 1 v y hlt x (x+1) (lt_add_one x)
          ⟨Measure.dirac x, hd x⟩ ⟨Measure.dirac v, hd v⟩
          (H x v) (H (x+1) v) T R
          (hasM x v _ (hH x v)) (hasM (x+1) v _ (hH (x+1) v))
          (hasM x v T (hH x v)) (hasM x y R hR)
        exact haux.2
      · subst y
        have heq : T = R := (hp s x t v 1 hst).unique (hH x v) hR
        rw [← heq]
        exact refl T
    have htrans : GreensCDRP.StochLE Q.toMeasure R.toMeasure := by
      refine ⟨inferInstance, inferInstance, ?_⟩
      intro F hb hmono
      obtain ⟨hQF, _, hQT⟩ := hfirst.2.2 F hb hmono
      obtain ⟨_, hRF, hTR⟩ := hsecond.2.2 F hb hmono
      exact ⟨hQF, hRF, hQT.trans hTR⟩
    exact extend Q R htrans
  · intro f Q R hQ hR
    -- Strict terminal order is supplied directly; equality is uniqueness.
    rcases lt_or_eq_of_le hvy with hlt | he
    · have h := hi s t hst f v y hlt Q R hQ hR
      exact ⟨h.1, fun F hF => h.2 F hF.1 hF.2.1 hF.2.2⟩
    · subst y
      have heq : Q = R := (hu s t hst f v).unique hQ hR
      rw [heq]
      exact extend R R (refl R)

end KPZErgodicity
