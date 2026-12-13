module

public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Polymer.Provider.M2MWeakConvergenceAux
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Convergence.MixtureInitialTails
public import GreensCDRP.Convergence.MixtureHolderTails
public import GreensCDRP.Polymer.TightnessFromHolder
public import GreensCDRP.Convergence.MixtureGridTestsWiring
public import PathLaws.Convergence.CompactProductTests
public import PathLaws.Convergence.Provider.WeakIdentification
public import Mathlib.MeasureTheory.Measure.Tight
import GreensCDRP.Convergence.FixedGapPartition
import GreensCDRP.Continuity.Provider.RnPolynomialBounds
import Mathlib.Tactic

/-! The assembly of tightness and finite-dimensional convergence in
`prop:conv:weak`, with the critical normalizer repair D6. -/

@[expose] public section
namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:conv:weak`, D6: vague boundary convergence with the critical Gaussian
moment bound gives weak convergence of the mixture path laws. -/
theorem m2mPolymer_tendsto_of_tendstoVaguely_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t) (p : ℝ≥0), 24 < p →
      ∀ (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ) (βn : ℕ → ℝ),
      (∀ n : ℕ, (μn n, ζn n) ∈ icmm p) → (μ, ζ) ∈ icmm p →
      (∃ a : ℝ, a ≤ 1 / (2 * (t - s)) ∧
        (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
            Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞) →
      TendstoVaguely μn μ → TendstoVaguely ζn ζ → Tendsto βn atTop (𝓝 β) →
      ∀ (Mn : ℕ → PathLaw s t) (M : PathLaw s t),
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) (βn n) s t h (μn n) (ζn n) Q (Mn n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ ζ Q M) →
        Tendsto Mn atTop (𝓝 M) := by
  classical
  -- Intersect the environment events before introducing boundary data.
  filter_upwards [Provider.normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    exists_uniform_mixture_holder_bound_ae Ω P W hW Z hZ,
    tendsto_mixture_fullGrid_compact_products_ae Ω P W hW Z hZ]
    with ω hgrowth hpins hholder htests
  intro s t β h p hp μn ζn μ ζ βn hmem hmem₀ hweight hμ hζ hβ Mn M hMn hM
  -- Use the simultaneous quartic upper bound for the endpoint tails.
  have hquartic : ∀ T B : ℝ, 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen (Z ω) β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    intro T B hT hB
    obtain ⟨C, hC, hbound⟩ := hgrowth T B (zero_lt_one.trans hT) (zero_lt_one.trans hB)
    refine ⟨C, hC, ?_⟩
    intro s y t x β hst hs ht hb
    obtain ⟨hl, hu⟩ := hbound s y t x β hst hs ht hb
    have hn : 0 ≤ normalizedGreen (Z ω) β s y t x hst :=
      le_trans (by positivity) hl
    rw [abs_of_nonneg hn]
    exact hu
  have hposn (n : ℕ) :
      0 < (measureToMeasurePartitionFunction (Z ω) (βn n) s t h (μn n) (ζn n)).toReal := by
    obtain ⟨Q, hQ⟩ := hMn n
    exact ENNReal.toReal_pos hQ.2.2.1.ne' hQ.2.2.2.1.ne
  -- First bound the normalizers below by compact-square mass times the kernel minimum.
  have hkernel := greenFunction_pos_of_poly_lower (Z ω) (by
    intro T B hT hB
    obtain ⟨C, hC, hbound⟩ := hgrowth T B hT hB
    exact ⟨C, hC, fun s y t x β h hs ht hb => (hbound s y t x β h hs ht hb).1⟩) s t h
  obtain ⟨c, hc, hcn⟩ := exists_pos_le_measurePartition_of_tendstoVaguely
    (Z ω) s t β h μn ζn μ ζ βn hμ hζ hmem₀.1.1 hmem₀.2.1.1 hβ hkernel hposn
  have hp' : (4 : ℝ) < p := by exact_mod_cast (show (4 : ℝ≥0) < p by linarith)
  -- Initial tails and a positive Hölder moment give path tightness.
  have hinitial := m2m_initial_tail_le_uniformly_of_lower_bound (Z ω) s t β h p hp'
    μn ζn βn hweight hμ.2.1 hζ.2.1 hβ Mn hMn hquartic c hc hcn
    (fun n y x Q hQ => hpins (βn n) s y t x h Q hQ)
  obtain ⟨η, C, hη, hC, hmoment⟩ := hholder s t β h p hp
    μn ζn μ ζ βn hmem hmem₀ hweight hμ hζ hβ Mn M hMn hM
  have htightImage := isTightMeasureSet_of_eval_tail_of_holder_bound
    s t h.le (range Mn) η hη
    (by
      intro ρ hρ
      obtain ⟨R, hR, ht⟩ := hinitial ρ hρ
      refine ⟨R, hR, ?_⟩
      rintro Q ⟨n, rfl⟩
      exact ht n)
    ⟨C, hC, by rintro Q ⟨n, rfl⟩; exact hmoment n⟩
  have htight : IsTightMeasureSet (range (fun n => (Mn n).toMeasure)) := by
    simpa only [← Set.range_comp', Function.comp_def] using htightImage
  -- The compact product tests use D6 normalizer convergence only in the final quotient.
  -- Identify the law on each endpoint-padded grid.
  have hgrid {k : ℕ} (τ : Fin (k + 2) → Icc s t) (hτ : StrictMono τ)
      (hl : τ 0 = ⟨s, le_rfl, h.le⟩)
      (hr : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩) :
      Tendsto (fun n => (Mn n).map (fun X i => X (τ i))) atTop
        (𝓝 (M.map (fun X i => X (τ i)))) := by
    have heval : Continuous (fun X : Path s t => fun i => X (τ i)) :=
      continuous_pi (fun i => continuous_eval_const (τ i))
    apply PathLaws.tendsto_probabilityMeasure_pi_fin_of_isTight_of_compact_products
    · simpa only [← Set.range_comp', Function.comp_def, ProbabilityMeasure.toMeasure_map]
        using htight.map heval
    · intro f hf
      have hfprod : Continuous (fun w : Fin (k + 2) → ℝ => ∏ i, f i (w i)) :=
        continuous_finsetProd _ (fun i _ => (hf i).1.comp (continuous_apply i))
      obtain ⟨hintn, hint, hlim⟩ := htests s t β h p hp μn ζn μ ζ βn
        hmem hmem₀ hweight hμ hζ hβ Mn M hMn hM τ hτ hl hr f hf
      refine ⟨fun n => ?_, ?_, ?_⟩
      · exact (integrable_map_measure hfprod.aestronglyMeasurable
          heval.measurable.aemeasurable).2 (hintn n)
      · exact (integrable_map_measure hfprod.aestronglyMeasurable
          heval.measurable.aemeasurable).2 hint
      · simpa only [ProbabilityMeasure.toMeasure_map,
          integral_map heval.measurable.aemeasurable hfprod.aestronglyMeasurable] using hlim
  -- Project the padded grid to the requested finite set, then apply path identification.
  apply PathLaws.tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals_provider
    s t Mn M htight
  intro A
  obtain ⟨k, τ, hτ, hl, hr, hA⟩ := exists_padded_grid h A
  let ι : A → Fin (k + 2) := fun u => Classical.choose (hA u)
  have hι (u : A) : τ (ι u) = u := Classical.choose_spec (hA u)
  let project : (Fin (k + 2) → ℝ) → A → ℝ := fun w u => w (ι u)
  have hc : Continuous project := continuous_pi (fun u => continuous_apply (ι u))
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ (hgrid τ hτ hl hr) hc
  have heval : Measurable (fun X : Path s t => fun i => X (τ i)) :=
    (continuous_pi (fun i => continuous_eval_const (τ i))).measurable
  have hmap (Q : PathLaw s t) :
      (Q.map (fun X i => X (τ i))).map project = Q.map (fun X (u : A) => X u) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hc.measurable heval]
    congr 1
    funext X u
    exact congrArg X (hι u)
  simpa only [hmap] using hproj

end GreensCDRP
end
