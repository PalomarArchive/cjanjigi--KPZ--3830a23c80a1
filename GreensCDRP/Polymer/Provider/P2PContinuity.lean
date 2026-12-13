module

public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Chaos.Positivity.Positive
public import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.Provider.P2PHolderMoment
public import GreensCDRP.Polymer.TightnessFromHolder
public import GreensCDRP.Polymer.GridScheffe
public import PathLaws.Convergence.Provider.WeakIdentification
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:polyexist(iv)`. At fixed times, the point-to-point law is weakly continuous in both endpoints and temperature. -/
theorem continuous_p2pPolymer_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t : ℝ) (h : s < t)
      (Q : ℝ × ℝ × ℝ → PathLaw s t), (∀ p : ℝ × ℝ × ℝ, IsP2PPolymer (Z ω) p.2.2 s p.2.1 t p.1 h (Q p)) →
      Continuous Q := by
  -- Intersect the simultaneous endpoint, moment, positivity, and composition events.
  filter_upwards [isP2PPolymer_pins_ae Ω P W hW Z hZ,
    p2pPolymer_lintegral_pathHolderSeminorm_le_ae_provider Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ,
    Provider.greenFunction_chapman_kolmogorov Ω P W hW Z hZ] with ω hpins hholder hpos hck
  intro s t h Q hQ
  -- Test continuity on a convergent sequence of endpoint-temperature triples.
  apply continuous_iff_seqContinuous.mpr
  intro p l hl
  obtain ⟨Cx, hx⟩ := (hl.fst_nhds.abs.bddAbove_range : BddAbove (range (fun n => |(p n).1|)))
  obtain ⟨Cy, hy⟩ := (hl.snd_nhds.fst_nhds.abs.bddAbove_range : BddAbove (range (fun n => |(p n).2.1|)))
  obtain ⟨Cb, hb⟩ := (hl.snd_nhds.snd_nhds.abs.bddAbove_range : BddAbove (range (fun n => |(p n).2.2|)))
  let R := max 0 (max Cx Cy)
  let B := max 2 Cb
  let T := max 2 (max |s| |t|)
  have hR : 0 ≤ R := le_max_left _ _
  have hxR (n : ℕ) : |(p n).1| ≤ R := (hx (mem_range_self n)).trans
    ((le_max_left Cx Cy).trans (le_max_right 0 _))
  have hyR (n : ℕ) : |(p n).2.1| ≤ R := (hy (mem_range_self n)).trans
    ((le_max_right Cx Cy).trans (le_max_right 0 _))
  have hbB (n : ℕ) : (p n).2.2 ∈ Icc (-B) B := abs_le.mp
    ((hb (mem_range_self n)).trans (le_max_right 2 Cb))
  have hsT : s ∈ Icc (-T) T := abs_le.mp
    ((le_max_left |s| |t|).trans (le_max_right 2 _))
  have htT : t ∈ Icc (-T) T := abs_le.mp
    ((le_max_right |s| |t|).trans (le_max_right 2 _))
  obtain ⟨K, hK, hbound⟩ := hholder T B (1/4) (1/2) (t-s)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (by norm_num) (by norm_num) (sub_pos.mpr h)
  -- The fixed-duration Holder estimate is uniform on this compact parameter box.
  have hmom (n : ℕ) : (∫⁻ X, pathHolderSeminorm (1/4) X ∂(Q (p n)).toMeasure) ≤
      ENNReal.ofReal (K * (1 + R ^ (26 : ℝ) + R ^ (26 : ℝ))) := by
    have hn := hbound (p n).2.2 s (p n).2.1 t (p n).1 h hsT htT (hbB n)
      le_rfl (Q (p n)) (hQ (p n))
    norm_num at hn ⊢
    apply hn.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    · exact hxR n
    · exact hyR n
  have hpin (n : ℕ) := hpins (p n).2.2 s (p n).2.1 t (p n).1 h (Q (p n)) (hQ (p n))
  -- Pins control the initial tails; the moment bound gives path tightness.
  have htight := isTightMeasureSet_of_eval_tail_of_holder_bound s t h.le
    (range (fun n => Q (p n))) (1/4) (by norm_num) (by
      intro ρ hρ
      refine ⟨R, hR, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hae : ∀ᵐ X ∂(Q (p n)).toMeasure, X ⟨s, le_rfl, h.le⟩ = (p n).2.1 :=
        (mem_ae_iff_prob_eq_one (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr (hpin n).1
      have hz : (Q (p n)).toMeasure {X | R < |X ⟨s, le_rfl, h.le⟩|} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hae] with X hX
        simpa only [mem_ofPred_eq, hX, not_lt] using hyR n
      rw [hz]
      exact bot_le) ⟨_, ENNReal.ofReal_lt_top, by
        rintro _ ⟨n, rfl⟩
        exact hmom n⟩
  -- Finite marginals converge by Scheffé’s argument, and identify the limit.
  apply PathLaws.tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals_provider s t
    (fun n => Q (p n)) (Q l)
  · simpa only [← range_comp'] using htight
  · apply tendsto_p2p_pathMarginal (Z ω) s t h p l hl
    · intro β s y t x hst
      exact hpos s y t x β hst.le
    · intro β s y r t x hsr hrt
      exact hck s y t x β r hsr hrt
    · intro n
      exact ⟨hQ (p n), hpin n⟩
    · exact hQ l
    · exact hpins l.2.2 s l.2.1 t l.1 h (Q l) (hQ l)

end GreensCDRP
end
