module

public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib
import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.GaussianAdapters.HeatKernel
import GaussianAnalysis.HeatKernel.PolynomialGaussianSmoothing

/-! Explosion beyond the Gaussian threshold (`prop:IC:ICMsharp`). -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

/-- The limit comparison in `prop:IC:ICMsharp`: on
`|u| ≤ R`, `ρ(τ, u − v) / (1 + |u|⁴ + |v|⁴)` dominates a multiple of `e^{−a v²}` for every
`a > 1/(2τ)`. -/
private theorem exp_mul_poly_le_heat {τ a R : ℝ} (hτ : 0 < τ) (ha : 1 / (2 * τ) < a)
    (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ, |u| ≤ R →
      c * Real.exp (-(a * v ^ 2)) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) ≤ heat τ (u - v) := by
  obtain ⟨c, hc, h⟩ := GaussianAnalysis.exp_poly_le_gaussianPDFReal (τ := NNReal.mk τ hτ.le)
    ((NNReal.coe_pos (r := NNReal.mk τ hτ.le)).1 hτ) ha hR
  refine ⟨c, hc, fun u v hu => ?_⟩
  rw [heat_eq_centered_gaussianPDFReal hτ]
  exact h u v hu

/-- A nonzero measure charges some interval `[-n, n]`. -/
private theorem exists_Icc_pos {ν : Measure ℝ} (hν : ν ≠ 0) :
    ∃ n : ℕ, 0 < ν (Set.Icc (-(n : ℝ)) n) := by
  by_contra hcon
  push Not at hcon
  apply hν
  have hU : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, Set.Icc (-(n : ℝ)) n := fun x _ => by
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact Set.mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  have h0 : ν (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = 0 :=
    measure_iUnion_null fun n => nonpos_iff_eq_zero.1 (hcon n)
  exact Measure.measure_univ_eq_zero.1 (measure_mono_null hU h0)

/-- `prop:IC:ICMsharp`: beyond the Gaussian threshold the two-measure partition function is infinite. -/
theorem isRnField_measurePartition_eq_top_of_gaussian_threshold :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (μ ζ : Measure ℝ)
        [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ],
        μ ≠ 0 → ζ ≠ 0 → ∀ (s t : ℝ) (h : s < t),
        ENNReal.ofReal (1 / (2 * (t - s))) <
          (⨆ (a : ℝ) (_ : 0 < a)
            (_ : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ) = ∞ ∨
              (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ) = ∞),
            ENNReal.ofReal a) →
          ∀ β : ℝ, measureToMeasurePartitionFunction (Z ω) β s t h μ ζ = ∞ := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ] with ω hω
  intro μ ζ _ _ hμ0 hζ0 s t h hthr β
  have hτ : 0 < t - s := sub_pos.2 h
  -- a bad Gaussian exponent strictly above the threshold
  obtain ⟨a, ha0, hbad, hlt⟩ : ∃ a : ℝ, 0 < a ∧
      ((∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ) = ∞ ∨
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ) = ∞) ∧
      1 / (2 * (t - s)) < a := by
    obtain ⟨a, ha⟩ := lt_iSup_iff.1 hthr
    obtain ⟨ha0, ha'⟩ := lt_iSup_iff.1 ha
    obtain ⟨hb, hlt⟩ := lt_iSup_iff.1 ha'
    exact ⟨a, ha0, hb, (ENNReal.ofReal_lt_ofReal_iff ha0).1 hlt⟩
  -- the reciprocal polynomial bound of `rem:nogo` at `(s, t, β)`
  set T : ℝ := max |s| |t| + 1 with hT_def
  obtain ⟨C, hC, hCb⟩ := hω T (|β| + 1) (by positivity) (by positivity)
  have hsT : s ∈ Set.Icc (-T) T :=
    ⟨by linarith [neg_abs_le s, le_max_left |s| |t|],
      by linarith [le_abs_self s, le_max_left |s| |t|]⟩
  have htT : t ∈ Set.Icc (-T) T :=
    ⟨by linarith [neg_abs_le t, le_max_right |s| |t|],
      by linarith [le_abs_self t, le_max_right |s| |t|]⟩
  have hβB : β ∈ Set.Icc (-(|β| + 1)) (|β| + 1) :=
    ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
  have hlow : ∀ y x : ℝ, C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤
      Z ω (⟨(s, y, t, x), h.le⟩, β) := fun y x => (hCb s y t x β h.le hsT htT hβB).1
  -- pointwise: the integrand dominates `C⁻¹ c e^{-a v²}` where `v` is the far variable
  have hpt : ∀ (c : ℝ), 0 < c → ∀ u v x y : ℝ,
      c * Real.exp (-(a * v ^ 2)) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) ≤
        heat (t - s) (x - y) →
      (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) = (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) →
      ENNReal.ofReal (C⁻¹ * c) * ENNReal.ofReal (Real.exp (-(a * v ^ 2))) ≤
        ENNReal.ofReal (heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) := by
    intro c hc u v x y hheat hw
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hW : 0 < 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) := by positivity
    have hheat' : c * Real.exp (-(a * v ^ 2)) ≤
        heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ := by
      rw [← hw] at hW ⊢
      rw [le_mul_inv_iff₀ hW]
      exact hheat
    have hh0 : 0 ≤ heat (t - s) (x - y) := HeatKernel.heat_nonneg _ _
    calc C⁻¹ * c * Real.exp (-(a * v ^ 2)) = C⁻¹ * (c * Real.exp (-(a * v ^ 2))) := by ring
      _ ≤ C⁻¹ * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hheat' (by positivity)
      _ = heat (t - s) (x - y) * (C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹) := by ring
      _ ≤ heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) :=
          mul_le_mul_of_nonneg_left (hlow y x) hh0
  rcases hbad with hμbad | hζbad
  · -- the initial measure is bad: the inner integral is infinite on a set of positive `ζ`-mass
    obtain ⟨n, hn⟩ := exists_Icc_pos hζ0
    obtain ⟨c, hc, hcb⟩ := exp_mul_poly_le_heat hτ hlt (Nat.cast_nonneg n)
    have hinner : ∀ x ∈ Set.Icc (-(n : ℝ)) n, superposition (Z ω) β s t x h μ = ∞ := by
      intro x hx
      refine top_le_iff.1 ?_
      calc ∞ = ENNReal.ofReal (C⁻¹ * c) *
            ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ := by
            rw [hμbad, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
        _ = ∫⁻ y : ℝ, ENNReal.ofReal (C⁻¹ * c) *
            ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ superposition (Z ω) β s t x h μ :=
            lintegral_mono fun y => hpt c hc x y x y (hcb x y (abs_le.2 hx)) rfl
    refine top_le_iff.1 ?_
    calc ∞ = ∫⁻ _x in Set.Icc (-(n : ℝ)) n, ∞ ∂ζ := by
          rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hn.ne']
      _ = ∫⁻ x in Set.Icc (-(n : ℝ)) n, superposition (Z ω) β s t x h μ ∂ζ :=
          (setLIntegral_congr_fun measurableSet_Icc hinner).symm
      _ ≤ ∫⁻ x, superposition (Z ω) β s t x h μ ∂ζ := setLIntegral_le_lintegral _ _
      _ = measureToMeasurePartitionFunction (Z ω) β s t h μ ζ := rfl
  · -- the terminal measure is bad: every inner integral dominates a Gaussian in `x`
    obtain ⟨n, hn⟩ := exists_Icc_pos hμ0
    obtain ⟨c, hc, hcb⟩ := exp_mul_poly_le_heat hτ hlt (Nat.cast_nonneg n)
    have hinner : ∀ x : ℝ, ENNReal.ofReal (C⁻¹ * c) * μ (Set.Icc (-(n : ℝ)) n) *
        ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ≤ superposition (Z ω) β s t x h μ := by
      intro x
      calc ENNReal.ofReal (C⁻¹ * c) * μ (Set.Icc (-(n : ℝ)) n) *
            ENNReal.ofReal (Real.exp (-(a * x ^ 2)))
          = ∫⁻ _y in Set.Icc (-(n : ℝ)) n, ENNReal.ofReal (C⁻¹ * c) *
              ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
            ring
        _ ≤ ∫⁻ y in Set.Icc (-(n : ℝ)) n, ENNReal.ofReal
              (heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ∂μ := by
            refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
            have hheat := hcb y x (abs_le.2 hy)
            have hsym : heat (t - s) (y - x) = heat (t - s) (x - y) := heat_sub_comm _ _ _
            rw [hsym] at hheat
            exact hpt c hc y x x y hheat (by ring)
        _ ≤ superposition (Z ω) β s t x h μ := setLIntegral_le_lintegral _ _
    have hconst : ENNReal.ofReal (C⁻¹ * c) * μ (Set.Icc (-(n : ℝ)) n) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hn.ne'
    refine top_le_iff.1 ?_
    calc ∞ = ENNReal.ofReal (C⁻¹ * c) * μ (Set.Icc (-(n : ℝ)) n) *
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ := by
          rw [hζbad, ENNReal.mul_top hconst]
      _ = ∫⁻ x : ℝ, ENNReal.ofReal (C⁻¹ * c) * μ (Set.Icc (-(n : ℝ)) n) *
          ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ :=
          (lintegral_const_mul _ ((by fun_prop : Continuous fun x : ℝ =>
            Real.exp (-(a * x ^ 2))).measurable.ennreal_ofReal)).symm
      _ ≤ ∫⁻ x, superposition (Z ω) β s t x h μ ∂ζ := lintegral_mono hinner
      _ = measureToMeasurePartitionFunction (Z ω) β s t h μ ζ := rfl

end GreensCDRP
end
