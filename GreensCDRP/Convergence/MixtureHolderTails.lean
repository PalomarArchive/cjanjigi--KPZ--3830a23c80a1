module

public import GreensCDRP.Polymer.Provider.P2PHolderMoment
public import GreensCDRP.Polymer.MixtureIntegral
public import GreensCDRP.Convergence.MixtureHolderTailsAux
public import GreensCDRP.Convergence.FixedGapPartition
public import GreensCDRP.Polymer.HolderMeasurable
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.Convergence.PartitionKernel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Uniform mixture Hölder moments for prop:conv:weak, with correction L16. -/

@[expose] public section

namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped ENNReal NNReal
universe u

/-- `prop:conv:weak`, L16: the convergent critical-moment mixtures have one
uniform positive Hölder moment. -/
theorem exists_uniform_mixture_holder_bound_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
        ∃ (η : ℝ) (C : ℝ≥0∞), 0 < η ∧ C < ∞ ∧
          ∀ n, (∫⁻ X, pathHolderSeminorm η X ∂(Mn n).toMeasure) ≤ C := by
  -- Intersect the simultaneous field growth and P2P Hölder events.
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ,
    p2pPolymer_lintegral_pathHolderSeminorm_le_ae_provider Ω P W hW Z hZ] with ω hg hh
  intro s t β h p hp μn ζn μ ζ βn _hmem hmem₀ hweight hμ hζ hβ Mn _M hMn _hM
  -- L16 chooses parameters before applying the uniform P2P bound.
  have hpR : (24 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨η, ε, hη, hε, hdegree⟩ := exists_mixture_holder_exponents p hpR
  let q := (4 + 2 * ε) / (1 - 2 * η) + 16
  have hq : 0 ≤ q := by
    dsimp only [q]
    have hd : 0 < 1 - 2 * η := by linarith only [hη.2]
    have hn : 0 < 4 + 2 * ε := by linarith only [hε.1]
    have := div_pos hn hd
    linarith
  have hqp : q + 4 ≤ (p : ℝ) := by dsimp only [q]; linarith only [hdegree]
  obtain ⟨b, hb⟩ := hβ.abs.bddAbove_range
  let T := |s| + |t| + 2
  let B := |b| + 2
  have hT : 1 < T := by dsimp only [T]; linarith [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp only [B]; linarith [abs_nonneg b]
  have hs : s ∈ Icc (-T) T := by
    dsimp only [T]; constructor <;> linarith [le_abs_self s, neg_le_abs s, abs_nonneg t]
  have ht : t ∈ Icc (-T) T := by
    dsimp only [T]; constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg s]
  have hβbox (n : ℕ) : βn n ∈ Icc (-B) B := by
    apply abs_le.mp
    exact (hb (mem_range_self n)).trans (by dsimp only [B]; linarith [le_abs_self b])
  obtain ⟨K, hK, hholder⟩ := hh T B η ε (t - s) hT hB hη hε (sub_pos.mpr h)
  obtain ⟨G, hG, hgreen⟩ := hg T B (zero_lt_one.trans hT) (zero_lt_one.trans hB)
  -- The compact square and positive kernel minimum give the lower normalizer.
  have hkernel := greenFunction_pos_of_poly_lower (Z ω) (by
    intro T B hT hB
    obtain ⟨C, hC, hbound⟩ := hg T B hT hB
    exact ⟨C, hC, fun s y t x β h hs ht hb => (hbound s y t x β h hs ht hb).1⟩) s t h
  have hpos (n : ℕ) : 0 < (measureToMeasurePartitionFunction (Z ω) (βn n) s t h (μn n) (ζn n)).toReal := by
    obtain ⟨Q, hQ⟩ := hMn n
    exact ENNReal.toReal_pos hQ.2.2.1.ne' hQ.2.2.2.1.ne
  obtain ⟨c₀, hc₀, hcn⟩ := exists_pos_le_measurePartition_of_tendstoVaguely
    (Z ω) s t β h μn ζn μ ζ βn hμ hζ hmem₀.1.1 hmem₀.2.1.1 hβ hkernel hpos
  have hinv (n : ℕ) : (measureToMeasurePartitionFunction (Z ω) (βn n) s t h (μn n) (ζn n))⁻¹ ≤
      ENNReal.ofReal (c₀⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hc₀]
    exact ENNReal.inv_le_inv.mpr ((ENNReal.ofReal_le_ofReal (hcn n)).trans ENNReal.ofReal_toReal_le)
  -- The critical endpoint moment supplies a single finite bound.
  obtain ⟨a, ha, hD⟩ := hweight
  let D : ℝ≥0∞ := ⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
    ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
      Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n
  let H := (Real.sqrt (2 * Real.pi * (t - s)))⁻¹
  let c := 9 * G * K * H
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨η, ENNReal.ofReal (c₀⁻¹) * (ENNReal.ofReal c * D), hη.1,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD), ?_⟩
  intro n
  obtain ⟨Q, hQ⟩ := hMn n
  let : IsLocallyFiniteMeasure (μn n) := hμ.2.1 n
  let : IsLocallyFiniteMeasure (ζn n) := hζ.2.1 n
  let w := fun y x : ℝ => ENNReal.ofReal
    ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) * Real.exp (-(a * (x - y) ^ 2)))
  have hw : Measurable (Function.uncurry w) := by
    apply Continuous.measurable
    apply ENNReal.continuous_ofReal.comp
    fun_prop (disch := positivity)
  have hI : (∫⁻ y, ∫⁻ x, w y x ∂ζn n ∂μn n) ≤ D := by
    rw [lintegral_lintegral_swap hw.aemeasurable]
    exact le_iSup (fun k : ℕ => ∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
        Real.exp (-(a * (x - y) ^ 2))) ∂μn k ∂ζn k) n
  -- Integrate the P2P moment against the quartic Green endpoint weight.
  have hpoint (y x : ℝ) : ENNReal.ofReal (greenFunction (Z ω) (βn n) s y t x h) *
      (∫⁻ X, pathHolderSeminorm η X ∂(Q y x).toMeasure) ≤ ENNReal.ofReal c * w y x := by
    have hraw := hholder (βn n) s y t x h hs ht (hβbox n) le_rfl (Q y x) (hQ.2.1 y x)
    have hgrowth := (hgreen s y t x (βn n) h.le hs ht (hβbox n)).2
    have hheat : 0 ≤ heat (t - s) (x - y) := by
      unfold heat
      rw [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h))]
      positivity
    have hheatbound := heat_le_gaussian_weight_of_gap (sub_pos.mpr h) le_rfl ha (x - y)
    have hpoly := mixture_holder_endpoint_weight_le p q x y hq hqp
    have hreal : (heat (t - s) (x - y) *
        (G * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))) *
        (K * (1 + |x| ^ q + |y| ^ q)) ≤
        c * ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2))) := by
      calc
        _ = (G * K) * ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
          (1 + |x| ^ q + |y| ^ q)) * heat (t - s) (x - y) := by ring
        _ ≤ (G * K) * (9 * (1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ))) *
            (H * Real.exp (-(a * (x - y) ^ 2))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hG.le hK.le)
          · exact hheatbound
          · exact hheat
          · positivity
        _ = _ := by dsimp only [c]; ring
    calc
      _ ≤ ENNReal.ofReal (heat (t - s) (x - y) *
          (G * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))) *
          ENNReal.ofReal (K * (1 + |x| ^ q + |y| ^ q)) := by
        apply mul_le_mul'
        · apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hgrowth hheat
        · exact hraw
      _ = ENNReal.ofReal ((heat (t - s) (x - y) *
          (G * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))) *
          (K * (1 + |x| ^ q + |y| ^ q))) :=
        (ENNReal.ofReal_mul (mul_nonneg hheat (mul_nonneg hG.le (by positivity)))).symm
      _ ≤ ENNReal.ofReal (c * ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2)))) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by rw [ENNReal.ofReal_mul hc]
  rw [lintegral_isM2MPolymer_provider (Z ω) (βn n) s t h (μn n) (ζn n) Q (Mn n)
    hQ (pathHolderSeminorm η) (measurable_pathHolder s t η)]
  apply mul_le_mul' (hinv n)
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal c * w y x ∂ζn n ∂μn n :=
      lintegral_mono (fun y => lintegral_mono (hpoint y))
    _ = ENNReal.ofReal c * (∫⁻ y, ∫⁻ x, w y x ∂ζn n ∂μn n) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c * D := mul_le_mul' le_rfl hI

end GreensCDRP
