module

public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.EndpointGridMarginal
public import GreensCDRP.Polymer.MixtureIntegral
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Polymer.M2MFiniteDimLaw
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
import GreensCDRP.Convergence.PartitionKernel
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Finite-dimensional marginals of CDRP endpoint mixtures

The calculation in `eq:m2mpoly` tests the endpoint mixture on full grids,
cancels the point-to-point normalizer, and separates the endpoint coordinates
from the interior Lebesgue coordinates.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal

universe u

private theorem lintegral_endpoint_pi {k : ℕ} (μ ζ : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ζ] (f : (Fin (k + 2) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ q, f q ∂Measure.pi (fun i : Fin (k + 2) =>
      Fin.cases μ (fun j : Fin (k + 1) =>
        Fin.lastCases ζ (fun _ : Fin k => volume) j) i)) =
      ∫⁻ y, ∫⁻ x, ∫⁻ w : Fin k → ℝ,
        f (Fin.cons y (Fin.snoc w x)) ∂volume ∂ζ ∂μ := by
  -- Separate the initial coordinate, then the terminal coordinate.
  let ν : Fin (k + 1) → Measure ℝ :=
    fun j => Fin.lastCases ζ (fun _ : Fin k => volume) j
  have hν : ∀ j, SigmaFinite (ν j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [ν, Fin.lastCases_last] using (inferInstance : SigmaFinite ζ)
    · simpa only [ν, Fin.lastCases_castSucc] using
        (inferInstance : SigmaFinite (volume : Measure ℝ))
  let ρ : Fin (k + 2) → Measure ℝ := Fin.cases μ ν
  have hρ : ∀ i, SigmaFinite (ρ i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (inferInstance : SigmaFinite μ)
    · exact hν j
  have hfirst := (measurePreserving_piFinSuccAbove ρ 0).symm
  have hlast := (measurePreserving_piFinSuccAbove ν (Fin.last k)).symm
  have hcons : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (k + 2) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases measurable_fst (fun j => ?_) i
    simpa only [Fin.cons_succ, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd
  have hsnoc : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using
        (measurable_fst : Measurable (fun p : ℝ × (Fin k → ℝ) => p.1))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_snd
  change (∫⁻ q, f q ∂Measure.pi ρ) = _
  rw [hfirst.lintegral_map_equiv f]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero', Fin.zero_succAbove]
  change (∫⁻ p : ℝ × (Fin (k + 1) → ℝ), f (Fin.cons p.1 p.2)
    ∂μ.prod (Measure.pi ν)) = _
  have hfc : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => f (Fin.cons p.1 p.2)) :=
    hf.comp hcons
  rw [lintegral_prod _ hfc.aemeasurable]
  apply lintegral_congr
  intro y
  rw [hlast.lintegral_map_equiv (fun a => f (Fin.cons y a))]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_last', Fin.succAbove_last]
  simp only [ν, Fin.lastCases_last, Fin.lastCases_castSucc]
  change (∫⁻ p : ℝ × (Fin k → ℝ), f (Fin.cons y (Fin.snoc p.2 p.1))
    ∂ζ.prod (volume : Measure (Fin k → ℝ))) = _
  have hfs : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      f (Fin.cons y (Fin.snoc p.2 p.1))) :=
    hf.comp (hcons.comp (measurable_const.prodMk hsnoc))
  exact lintegral_prod _ hfs.aemeasurable

private theorem continuous_grid_green_product {k : ℕ}
    (z : NormalizedGreenFunction) (β : ℝ) (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ) :
    Continuous (fun q : Fin (k + 2) → ℝ => ∏ i : Fin (k + 1),
      heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc) *
        z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
          (hτ Fin.castSucc_lt_succ).le⟩, β)) := by
  refine continuous_finsetProd (f := fun (i : Fin (k + 1)) (q : Fin (k + 2) → ℝ) =>
    heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc) *
      z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β)) Finset.univ (fun i _ => ?_)
  have hpair : Continuous (fun q : Fin (k + 2) → ℝ => (q i.succ, q i.castSucc)) :=
    (continuous_apply i.succ).prodMk (continuous_apply i.castSucc)
  have hfactor := continuous_heat_mul_rnField_space z (τ i.castSucc) (τ i.succ) β
    (hτ Fin.castSucc_lt_succ)
  exact hfactor.comp hpair


/-- `prop:m2mbasic(i), internal marginal interface`. Internal: every characterized mixture has the endpoint-inclusive finite-dimensional law. -/
theorem m2mPolymer_finiteDimLaw_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
      (hPair : (μ, ζ) ∈ icmm 4) (M : PathLaw s t),
      (∃ Q, IsM2MPolymer (Z ω) β s t h μ ζ Q M) →
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
        (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t),
        ∃ hdenPos hdenFinite hpartitionField hstep,
          M.toMeasure.map (fun X i => X (τ i)) =
            m2mFiniteDimLaw (Z ω) β s t h μ ζ hPair τ hτ hs ht
              hdenPos hdenFinite hpartitionField hstep := by
  -- Choose one environment event before introducing any mixture or grid.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ] with ω hpos hpins
  intro β s t h μ ζ hPair M hM k τ hτ hs ht
  obtain ⟨Q, hM⟩ := hM
  have hp : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen (Z ω) β s y t x h.le :=
    fun s y t x h => hpos s y t x β h.le
  have hpartitionField : ∀ y x : ℝ, 0 < Z ω (⟨(s, y, t, x), h.le⟩, β) :=
    fun y x => hpos s y t x β h.le
  have hstep : ∀ (q : Fin (k + 2) → ℝ) (i : Fin (k + 1)),
      0 < Z ω (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β) :=
    fun q i => hpos _ _ _ _ β _
  refine ⟨hM.2.2.1, hM.2.2.2.1, hpartitionField, hstep, ?_⟩
  have : SigmaFinite μ := sigmaFinite_of_mem_icm_union_zero (Or.inl hPair.1)
  have : SigmaFinite ζ := sigmaFinite_of_mem_icm_union_zero (Or.inl hPair.2.1)
  let A := measureToMeasurePartitionFunction (Z ω) β s t h μ ζ
  let D : (Fin (k + 2) → ℝ) → ℝ := fun q => ∏ i : Fin (k + 1),
    heat ((τ i.succ).1 - (τ i.castSucc).1) (q i.succ - q i.castSucc) *
      Z ω (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β)
  have hDc : Continuous D := continuous_grid_green_product (Z ω) β
    (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)
  have hgrid : Measurable (fun X : Path s t => fun i => X (τ i)) :=
    Measurable.of_eval (fun i => (continuous_eval_const (τ i)).measurable)
  have hgrid_def : pathGrid τ = (fun X : Path s t => fun i => X (τ i)) := rfl
  have hleft : τ 0 = ⟨s, le_rfl, h.le⟩ := Subtype.ext hs
  have hright : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ := Subtype.ext ht
  -- Test the mixture on an arbitrary nonnegative full-grid function.
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hgrid,
    lintegral_isM2MPolymer_provider (Z ω) β s t h μ ζ Q M hM
      (fun X => f (fun i => X (τ i))) (hf.comp hgrid)]
  have hinner : ∀ y x : ℝ,
      ENNReal.ofReal (greenFunction (Z ω) β s y t x h) *
        (∫⁻ X, f (fun i => X (τ i)) ∂(Q y x : Measure (Path s t))) =
      ∫⁻ w : Fin k → ℝ, ENNReal.ofReal (D (Fin.cons y (Fin.snoc w x))) *
        f (Fin.cons y (Fin.snoc w x)) ∂volume := by
    intro y x
    -- Insert the pinned endpoints in the point-to-point marginal.
    have hfull := pathMarginal_eq_fullGrid_provider (Z ω) β s y t x h hp
      (Q y x) (hM.2.1 y x) (hpins β s y t x h (Q y x) (hM.2.1 y x))
      τ hτ hleft hright
    have hpad : Measurable (fun w : Fin k → ℝ =>
        (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases measurable_const (fun j => ?_) i
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_succ, Fin.snoc_last] using
          (measurable_const : Measurable (fun _ : Fin k → ℝ => x))
      · simpa only [Fin.cons_succ, Fin.snoc_castSucc] using (measurable_pi_apply j)
    have htest : Measurable (fun w : Fin k → ℝ =>
        f (Fin.cons y (Fin.snoc w x))) := hf.comp hpad
    have hG : 0 < greenFunction (Z ω) β s y t x h := by
      unfold greenFunction
      apply mul_pos _ (hp s y t x h)
      unfold heat
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
      exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
    have hdensity : Measurable (fun w : Fin k → ℝ =>
        ENNReal.ofReal (D (Fin.cons y (Fin.snoc w x)) /
          greenFunction (Z ω) β s y t x h)) :=
      ((hDc.measurable.comp hpad).div_const _).ennreal_ofReal
    have hfull_test := congrArg (fun L : Measure (Fin (k + 2) → ℝ) => ∫⁻ q, f q ∂L) hfull
    erw [pathMarginal, hgrid_def, lintegral_map hf hgrid,
      lintegral_map hf hpad] at hfull_test
    erw [hfull_test]
    simp only [p2pFiniteDimLaw, Function.comp_apply, hs, ht]
    change ENNReal.ofReal (greenFunction (Z ω) β s y t x h) *
      (∫⁻ w, f (Fin.cons y (Fin.snoc w x))
        ∂(volume : Measure (Fin k → ℝ)).withDensity (fun w =>
          ENNReal.ofReal (D (Fin.cons y (Fin.snoc w x)) /
            greenFunction (Z ω) β s y t x h))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hdensity htest]
    -- Cancel the strictly positive finite endpoint Green factor.
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro w
    dsimp only [Pi.mul_apply]
    rw [ENNReal.ofReal_div_of_pos hG, ← mul_assoc,
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hG).ne' ENNReal.ofReal_ne_top]
  simp_rw [hinner]
  -- Reindex to initial μ, terminal ζ, and interior Lebesgue measure.
  change A⁻¹ * (∫⁻ y, ∫⁻ x, ∫⁻ w : Fin k → ℝ,
    ENNReal.ofReal (D (Fin.cons y (Fin.snoc w x))) *
      f (Fin.cons y (Fin.snoc w x)) ∂volume ∂ζ ∂μ) =
    ∫⁻ q, f q ∂(Measure.pi (fun i : Fin (k + 2) =>
      Fin.cases μ (fun j : Fin (k + 1) =>
        Fin.lastCases ζ (fun _ : Fin k => volume) j) i)).withDensity
          (fun q => ENNReal.ofReal (D q) / A)
  rw [lintegral_withDensity_eq_lintegral_mul _
    (hDc.measurable.ennreal_ofReal.div_const A) hf,
    lintegral_endpoint_pi μ ζ _
      ((hDc.measurable.ennreal_ofReal.div_const A).mul hf)]
  simp only [Pi.mul_apply, ENNReal.div_eq_inv_mul, mul_assoc]
  have hA : A⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hM.2.2.1.ne'
  simp_rw [lintegral_const_mul' A⁻¹ _ hA]

end GreensCDRP
