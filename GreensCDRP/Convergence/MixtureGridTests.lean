module

public import GreensCDRP.Polymer.Provider.P2PExistsUnique
public import GreensCDRP.Polymer.Provider.P2PContinuity
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.MixtureIntegralBounded
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Convergence.MixtureGridTestsAux
public import GreensCDRP.Convergence.FixedGapPartition
public import GreensCDRP.Continuity.Provider.RnPolynomialBounds
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import GreensCDRP.Polymer.InteriorGreenTest

/-!
# Compact full-grid tests for CDRP endpoint mixtures

The numerator and denominator argument in `prop:conv:weak`, with the endpoint
orientation fixed by L22. The endpoint factors stay inside the full product
expectation; pins give the same compact localization as factoring them out.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BoundedContinuousFunction CompactlySupported ENNReal NNReal
universe u

/-- Full-grid compact product expectations converge under the critical boundary
assumptions of `prop:conv:weak`, with the endpoint orientation of L22. -/
theorem tendsto_mixture_fullGrid_compact_products_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
        ∀ {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ →
        τ 0 = ⟨s, le_rfl, h.le⟩ → τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ →
        ∀ f : Fin (k + 2) → ℝ → ℝ, (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) →
        let g := fun X : Path s t => ∏ i, f i (X (τ i))
        (∀ n, Integrable g (Mn n).toMeasure) ∧ Integrable g M.toMeasure ∧
          Tendsto (fun n => ∫ X, g X ∂(Mn n).toMeasure) atTop (𝓝 (∫ X, g X ∂M.toMeasure)) := by
  classical
  -- Intersect the environment events before introducing any real parameters.
  filter_upwards [existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    continuous_p2pPolymer_ae_provider Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    Provider.normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ] with ω hex hcontinuous hpins hpoly
  intro s t β h p hp μn ζn μ ζ βn hmem hmem₀ hweight hμ hζ hβ Mn M hMn hM
    k τ _hτ hleft hright f hf
  dsimp only
  let g : Path s t → ℝ := fun X => ∏ i, f i (X (τ i))
  -- Compact coordinate tests give one bounded continuous path test, also for k = 0.
  let fc (i : Fin (k + 2)) : ℝ →ᵇ ℝ :=
    (⟨⟨f i, (hf i).1⟩, (hf i).2⟩ : C_c(ℝ, ℝ)).toBoundedContinuousFunction
  let fb (i : Fin (k + 2)) : Path s t →ᵇ ℝ := (fc i).compContinuous
    ⟨fun X : Path s t => X (τ i), continuous_eval_const (τ i)⟩
  let gb : Path s t →ᵇ ℝ := ∏ i, fb i
  have hgb : (gb : Path s t → ℝ) = g := by
    ext X
    exact BoundedContinuousFunction.prod_apply Finset.univ fb X
  have hgate : Measurable g ∧ ∃ C : ℝ, ∀ X, |g X| ≤ C := by
    rw [← hgb]
    exact ⟨gb.continuous.measurable, ‖gb‖, fun X => gb.norm_coe_le_norm X⟩
  -- Select the unique P2P family once for all temperatures and both endpoints.
  let Q (q : ℝ × ℝ × ℝ) : PathLaw s t := (hex s q.2.1 t q.1 q.2.2 h).choose
  have hQ (q : ℝ × ℝ × ℝ) : IsP2PPolymer (Z ω) q.2.2 s q.2.1 t q.1 h (Q q) :=
    (hex s q.2.1 t q.1 q.2.2 h).choose_spec.1
  have hQc : Continuous Q := hcontinuous s t h Q hQ
  let J (b : ℝ) (q : ℝ × ℝ) : ℝ := ∫ X, g X ∂(Q (q.2, q.1, b)).toMeasure
  have hJ : Continuous (Function.uncurry J) := by
    have hc : Continuous (fun q : ℝ × (ℝ × ℝ) => Q (q.2.2, q.2.1, q.1)) :=
      hQc.comp (by fun_prop)
    simpa only [J, ← hgb, Function.comp_def, Function.uncurry_def] using
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gb).comp hc
  -- Endpoint pins force this expectation to vanish off the two test supports.
  let K : Set (ℝ × ℝ) := tsupport (f 0) ×ˢ tsupport (f (Fin.last (k + 1)))
  have hK : IsCompact K := (hf 0).2.prod (hf (Fin.last (k + 1))).2
  have hJzero (b : ℝ) (q : ℝ × ℝ) (hq : q ∉ K) : J b q = 0 := by
    have hpin := hpins b s q.1 t q.2 h (Q (q.2, q.1, b)) (hQ (q.2, q.1, b))
    have hl : ∀ᵐ X ∂(Q (q.2, q.1, b)).toMeasure,
        X (⟨s, le_rfl, h.le⟩ : ↥(Icc s t)) = q.1 :=
      (mem_ae_iff_prob_eq_one
        (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).2 hpin.1
    have hr : ∀ᵐ X ∂(Q (q.2, q.1, b)).toMeasure,
        X (⟨t, h.le, le_rfl⟩ : ↥(Icc s t)) = q.2 :=
      (mem_ae_iff_prob_eq_one
        (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).2 hpin.2
    apply integral_eq_zero_of_ae
    filter_upwards [hl, hr] with X hl hr
    change (∏ i, f i (X (τ i))) = 0
    by_cases hqleft : q.1 ∈ tsupport (f 0)
    · have hqright : q.2 ∉ tsupport (f (Fin.last (k + 1))) :=
        fun hqr => hq ⟨hqleft, hqr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last (k + 1))) (by
        rw [hright, hr]
        exact image_eq_zero_of_notMem_tsupport hqright)
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by
        rw [hleft, hl]
        exact image_eq_zero_of_notMem_tsupport hqleft)
  -- The Green-weighted expectations converge locally uniformly on the compact box.
  let F (b : ℝ) (q : ℝ × ℝ) : ℝ := greenFunction (Z ω) b s q.1 t q.2 h * J b q
  have hF : Continuous (Function.uncurry F) := by
    exact ((continuous_greenFunction_strict_parameters (Z ω)).comp
      (show Continuous (fun q : ℝ × (ℝ × ℝ) =>
        (⟨(q.1, s, q.2.1, t, q.2.2), h⟩ :
          {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1})) from
        Continuous.subtype_mk (by fun_prop) _)).mul hJ
  have hFzero (b : ℝ) (q : ℝ × ℝ) (hq : q ∉ K) : F b q = 0 := by
    dsimp only [F]
    rw [hJzero b q hq, mul_zero]
  obtain ⟨hFn, hF₀, hnum⟩ :=
    tendsto_integral_prod_compact_parameter hμ hζ hβ F hF K hK hFzero
  -- Identify the mixture kernels with the selected unique P2P family.
  have hformula (b : ℝ) (ν ξ : Measure ℝ) (R : PathLaw s t)
      (hR : ∃ Q', IsM2MPolymer (Z ω) b s t h ν ξ Q' R) :
      Integrable g R.toMeasure ∧
        (∫ X, g X ∂R.toMeasure) =
          (measureToMeasurePartitionFunction (Z ω) b s t h ν ξ).toReal⁻¹ *
            ∫ y, ∫ x, F b (y, x) ∂ξ ∂ν := by
    obtain ⟨Q', hR⟩ := hR
    have heq (y x : ℝ) : Q' y x = Q (x, y, b) :=
      (hex s y t x b h).choose_spec.2 (Q' y x) (hR.2.1 y x)
    have hmix := integral_isM2MPolymer_of_bounded
      (Z ω) b s t h ν ξ Q' R hR g hgate
    refine ⟨hmix.2.1, ?_⟩
    simpa only [heq, F, J] using hmix.2.2.2.2
  let : IsLocallyFiniteMeasure μ := hμ.1
  let : IsLocallyFiniteMeasure ζ := hζ.1
  let : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  let : ∀ n, IsLocallyFiniteMeasure (ζn n) := hζ.2.1
  have hformula_n (n : ℕ) : (∫ X, g X ∂(Mn n).toMeasure) =
      (measureToMeasurePartitionFunction (Z ω) (βn n) s t h (μn n) (ζn n)).toReal⁻¹ *
        ∫ q, F (βn n) q ∂((μn n).prod (ζn n)) := by
    rw [(hformula _ _ _ _ (hMn n)).2, integral_prod _ (hFn n)]
  have hformula₀ : (∫ X, g X ∂M.toMeasure) =
      (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ).toReal⁻¹ * ∫ q, F β q ∂(μ.prod ζ) := by
    rw [(hformula _ _ _ _ hM).2, integral_prod _ hF₀]
  -- Divide the convergent compact numerator by the positive finite partition limit.
  have hquartic : ∀ T B : ℝ, 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen (Z ω) β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    intro T B hT hB
    obtain ⟨C, hC, hb⟩ := hpoly T B (zero_lt_one.trans hT) (zero_lt_one.trans hB)
    refine ⟨C, hC, ?_⟩
    intro s y t x b h hs ht hβ
    have hbounds := hb s y t x b h hs ht hβ
    have hpos : 0 ≤ normalizedGreen (Z ω) b s y t x h := by
      exact le_trans (by positivity) hbounds.1
    rw [abs_of_nonneg hpos]
    exact hbounds.2
  have hden := measurePartition_tendsto_critical (Z ω) s t β h p hp μn ζn μ ζ βn
    hmem hmem₀ hweight hμ hζ hβ hquartic
  obtain ⟨Q₀, hM₀⟩ := hM
  have hdenpos : 0 < (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ).toReal :=
    ENNReal.toReal_pos hM₀.2.2.1.ne' hM₀.2.2.2.1.ne
  refine ⟨fun n => (hformula _ _ _ _ (hMn n)).1,
    (hformula _ _ _ _ ⟨Q₀, hM₀⟩).1, ?_⟩
  change Tendsto (fun n => ∫ X, g X ∂(Mn n).toMeasure) atTop
    (𝓝 (∫ X, g X ∂M.toMeasure))
  have hrewrite : (fun n => ∫ X, g X ∂(Mn n).toMeasure) =
      (fun n => (measureToMeasurePartitionFunction (Z ω) (βn n) s t h (μn n) (ζn n)).toReal⁻¹ *
        ∫ q, F (βn n) q ∂((μn n).prod (ζn n))) := funext hformula_n
  rw [hrewrite, hformula₀]
  exact (hden.inv₀ hdenpos.ne').mul hnum

end GreensCDRP
