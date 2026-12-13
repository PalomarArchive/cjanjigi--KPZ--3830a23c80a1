module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib
import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.InitialConditions.CICMInitialLimit
import GreensCDRP.InitialConditions.PrintedGaussianTail
import GreensCDRP.Topology.CICM.Distance
import GreensCDRP.Topology.InitialDataNeighborhoods
import GaussianAnalysis.HeatKernel.PolynomialGaussianSmoothing

/-! The printed proof of `prop:IC` (vii), `eq:musat-1`–`eq:musat-4`, with the amended
D7 positive-function subtraction and L11 Gaussian convolution. The compact core uses (vi)
for the two fixed positive functions `f + exp(-x²)` and `exp(-x²)`; the tail retains the
printed `a/4` decay and `a/8` split, with the L10 neighbourhood and L12 tail domain. -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open Filter ProbabilityTheory Topology in
open scoped NNReal in
private theorem heat_eq_of_pos₃ {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    heat τ w = (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(w ^ 2) / (2 * τ)) := by
  delta heat
  rw [Set.indicator_of_mem (Set.mem_Ioi.2 hτ), mul_one]

open Filter ProbabilityTheory Topology in
open scoped NNReal in
private theorem continuous_heat₃ {τ : ℝ} (hτ : 0 < τ) : Continuous fun w : ℝ => heat τ w := by
  simp only [heat_eq_of_pos₃ hτ]
  fun_prop

open Filter ProbabilityTheory Topology in
open scoped NNReal in
private theorem heat_nonneg₃ {τ : ℝ} (hτ : 0 < τ) (w : ℝ) : 0 ≤ heat τ w := by
  rw [heat_eq_of_pos₃ hτ]
  positivity

open Filter ProbabilityTheory Topology in
open scoped NNReal in
private theorem heat_symm₃ {τ : ℝ} (hτ : 0 < τ) (w : ℝ) : heat τ (-w) = heat τ w := by
  rw [heat_eq_of_pos₃ hτ, heat_eq_of_pos₃ hτ, neg_sq]

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- Transfer a Gaussian convolution estimate to both orientations of the superposition. -/
private theorem superposition_density_gauss_le (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) {T B C : ℝ}
    (hC : 0 < C)
    (hz : ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
      β ∈ Set.Icc (-B) B →
      0 ≤ z (⟨(s, y, t, x), h⟩, β) ∧
        z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    {f : ℝ → ℝ} (hf : Continuous f) {A a : ℝ} (hA : 0 < A)
    (hfb : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2)))
    {τ₀ c : ℝ}
    (hgauss : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ τ : ℝ≥0, (τ : ℝ) ≤ τ₀ → ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 τ (x - y) *
        (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2)))) ≤
          ENNReal.ofReal (C₁ * Real.exp (-(c * y ^ 2)))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (s t β : ℝ) (h : s < t), s ∈ Set.Icc (-T) T →
      t ∈ Set.Icc (-T) T → β ∈ Set.Icc (-B) B → t - s ≤ τ₀ → ∀ y : ℝ,
        terminalSuperposition z β s t y h
            (volume.withDensity (fun x => ENNReal.ofReal (f x))) ≤
          ENNReal.ofReal (C' * Real.exp (-(c * y ^ 2))) ∧
        superposition z β s t y h
            (volume.withDensity (fun x => ENNReal.ofReal (f x))) ≤
          ENNReal.ofReal (C' * Real.exp (-(c * y ^ 2))) := by
  obtain ⟨C₁, hC₁, hG⟩ := hgauss
  refine ⟨C * A * C₁, by positivity, fun s t β h hs ht hβ hτ y => ?_⟩
  have hτp : 0 < t - s := sub_pos.2 h
  have hfm : Measurable fun x => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  -- the generic estimate for a kernel dominated by heat times the polynomial weight
  have key : ∀ K : ℝ → ℝ, Continuous K → (∀ x, 0 ≤ K x) →
      (∀ x, K x ≤ C * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))) →
      ∫⁻ x, ENNReal.ofReal (K x) ∂(volume.withDensity (fun x => ENNReal.ofReal (f x))) ≤
        ENNReal.ofReal (C * A * C₁ * Real.exp (-(c * y ^ 2))) := by
    intro K hK hK0 hKb
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm hK.measurable.ennreal_ofReal]
    calc ∫⁻ x, ((fun x => ENNReal.ofReal (f x)) * fun x => ENNReal.ofReal (K x)) x
        ≤ ∫⁻ x, ENNReal.ofReal (C * A) * ENNReal.ofReal
            (gaussianPDFReal 0 (NNReal.mk (t - s) hτp.le) (x - y) *
              (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2))) := by
          refine lintegral_mono fun x => ?_
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hfb x).1, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [← heat_eq_centered_gaussianPDFReal hτp]
          have hh := heat_nonneg₃ hτp (x - y)
          have hw : 0 ≤ 1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ) := by positivity
          calc f x * K x ≤ (A * Real.exp (-(a * x ^ 2))) *
                (C * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))) :=
                mul_le_mul (hfb x).2 (hKb x) (hK0 x) (by positivity)
            _ = C * A * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
                Real.exp (-(a * x ^ 2))) := by ring
      _ = ENNReal.ofReal (C * A) * ∫⁻ x, ENNReal.ofReal
            (gaussianPDFReal 0 (NNReal.mk (t - s) hτp.le) (x - y) *
              (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * A) * ENNReal.ofReal (C₁ * Real.exp (-(c * y ^ 2))) := by
          gcongr
          exact hG (NNReal.mk (t - s) hτp.le) hτ y
      _ = ENNReal.ofReal (C * A * C₁ * Real.exp (-(c * y ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hheat := continuous_heat₃ hτp
  refine ⟨key (fun x => heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) (by fun_prop)
    (fun x => mul_nonneg (heat_nonneg₃ hτp _) (hz s y t x β h.le hs ht hβ).1)
    (fun x => ?_), ?_⟩
  · calc heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)
        ≤ heat (t - s) (x - y) * (C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hz s y t x β h.le hs ht hβ).2 (heat_nonneg₃ hτp _)
      _ = C * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) := by ring
  · refine key (fun x => heat (t - s) (y - x) * z (⟨(s, x, t, y), h.le⟩, β)) (by fun_prop)
      (fun x => mul_nonneg (heat_nonneg₃ hτp _) (hz s x t y β h.le hs ht hβ).1)
      (fun x => ?_)
    have hsym : heat (t - s) (y - x) = heat (t - s) (x - y) := by
      rw [← heat_symm₃ hτp (x - y), neg_sub]
    calc heat (t - s) (y - x) * z (⟨(s, x, t, y), h.le⟩, β)
        ≤ heat (t - s) (y - x) * (C * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hz s x t y β h.le hs ht hβ).2 (heat_nonneg₃ hτp _)
      _ = C * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) := by
          rw [hsym]
          ring

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- Tonelli for the first display: the initial measure inside is exchanged with the terminal
density (the convention "Order of integration in (vii)"). -/
private theorem measurePartition_eq_lintegral_terminal (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (β s t : ℝ) (h : s < t) (ζ ν : Measure ℝ) [SFinite ζ] [SFinite ν] :
    measureToMeasurePartitionFunction z β s t h ζ ν = ∫⁻ y, terminalSuperposition z β s t y h ν ∂ζ := by
  have hτ : 0 < t - s := sub_pos.2 h
  have hheat := continuous_heat₃ hτ
  have hm : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (heat (t - s) (q.1 - q.2) * z (⟨(s, q.2, t, q.1), h.le⟩, β)) := by
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    fun_prop
  unfold measureToMeasurePartitionFunction superposition terminalSuperposition
  exact lintegral_lintegral_swap hm.aemeasurable

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- The three errors in `eq:musat-1`–`eq:musat-3` after the real readout: a pointwise bound by a
compact core plus a Gaussian tail integrates to the stated bound. -/
private theorem abs_lintegral_toReal_sub_integral_le {ζ : Measure ℝ} {F : ℝ → ℝ≥0∞}
    (hFm : Measurable F) (hFfin : ∀ y, F y < ∞) {f : ℝ → ℝ} (hfi : Integrable f ζ)
    {c D : ℝ} (hgi : Integrable (fun y => Real.exp (-(c * y ^ 2))) ζ)
    (hFb : ∀ y, (F y).toReal ≤ D * Real.exp (-(c * y ^ 2)))
    {S : Set ℝ} (hS : MeasurableSet S) (hSfin : ζ S ≠ ∞) {ε₁ E : ℝ}
    (hpt : ∀ y, |(F y).toReal - f y| ≤ ε₁ * S.indicator 1 y + E * Real.exp (-(c * y ^ 2))) :
    |(∫⁻ y, F y ∂ζ).toReal - ∫ y, f y ∂ζ| ≤
      ε₁ * ζ.real S + E * ∫ y, Real.exp (-(c * y ^ 2)) ∂ζ := by
  rw [← integral_toReal hFm.aemeasurable (ae_of_all _ hFfin)]
  have hFi : Integrable (fun y => (F y).toReal) ζ :=
    (hgi.const_mul D).mono' hFm.ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hFb y)
  have hind : Integrable (S.indicator (1 : ℝ → ℝ)) ζ :=
    (integrableOn_const hSfin).integrable_indicator hS
  have hbi : Integrable (fun y => ε₁ * S.indicator 1 y + E * Real.exp (-(c * y ^ 2))) ζ :=
    (hind.const_mul ε₁).add (hgi.const_mul E)
  rw [← integral_sub hFi hfi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbi (ae_of_all _ fun y => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact hpt y
  · rw [integral_add (hind.const_mul ε₁) (hgi.const_mul E), integral_const_mul,
      integral_const_mul, integral_indicator_one hS]

-- Routine CICM membership for the two fixed bounded positive functions in amended D7.
private theorem mem_cicm_of_bounded {g : ℝ → ℝ} (hg : Continuous g)
    (hgpos : ∀ y, 0 < g y) {M : ℝ} (hgb : ∀ y, g y ≤ M) : g ∈ cicm := by
  refine ⟨hg, hgpos, fun b hb => ?_⟩
  have hi : Integrable (fun y : ℝ => M * Real.exp (-(b * y ^ 2))) := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq hb).const_mul M
  refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) hi.lintegral_lt_top
  calc Real.exp (-(b * y ^ 2)) * g y ≤ Real.exp (-(b * y ^ 2)) * M :=
      mul_le_mul_of_nonneg_left (hgb y) (Real.exp_pos _).le
    _ = M * Real.exp (-(b * y ^ 2)) := mul_comm _ _

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- `prop:IC` (vii), `eq:musat-1`–`eq:musat-4`: the compact limit follows by positive-function
subtraction from (vi), and the tail uses the printed Gaussian exponents a/4 and a/8. -/
theorem isRnField_measurePartition_icm_initial_limit :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B → ∀ μ : ↥icm,
        ∀ f : ℝ → ℝ, Continuous f →
          (∃ A a : ℝ, 0 < A ∧ 0 < a ∧
            ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) →
          Integrable f μ.1 ∧
          (∀ (ζ : ↥icm) (s t β : ℝ) (h : s < t),
            let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
            measureToMeasurePartitionFunction (Z ω) β s t h ζ.1 ν < ∞ ∧
            measureToMeasurePartitionFunction (Z ω) β s t h ν ζ.1 < ∞) ∧
          ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
            ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
              ∀ (ζ : ↥icm) (s t β : ℝ) (h : s < t),
                icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δ →
                s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T → t - s < δ →
                β ∈ Set.Icc (-B) B →
                let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
                |(measureToMeasurePartitionFunction (Z ω) β s t h ζ.1 ν).toReal - (∫ y, f y ∂μ.1)| < ε ∧
                |(measureToMeasurePartitionFunction (Z ω) β s t h ν ζ.1).toReal - (∫ x, f x ∂μ.1)| < ε := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ,
    isRnField_superposition_cicm_initial_limit Ω P W hW Z hZ] with ω hω hlim
  intro T B hT hB μ f hf hfA
  obtain ⟨A, a, hA, ha, hfb⟩ := hfA
  have hf0 : ∀ y, 0 ≤ f y := fun y => (hfb y).1
  have habs : ∀ x, |f x| ≤ A * Real.exp (-(a * x ^ 2)) := fun x => by
    rw [abs_of_nonneg (hf0 x)]
    exact (hfb x).2
  have hint : ∀ ν : Measure ℝ, ν ∈ icm → Integrable f ν := fun ν hν =>
    ((integrable_exp_of_mem_icm_union_zero (Or.inl hν) ha).const_mul A).mono'
      hf.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact habs x)
  -- the polynomial field bound `rem:nogo`, as used by the tail estimate
  have hbox : ∀ T' B' : ℝ, 0 < T' → 0 < B' → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T') T' → t ∈ Set.Icc (-T') T' →
        β ∈ Set.Icc (-B') B' →
        0 ≤ Z ω (⟨(s, y, t, x), h⟩, β) ∧
          Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    intro T' B' hT' hB'
    obtain ⟨C, hC, hCb⟩ := hω T' B' hT' hB'
    refine ⟨C, hC, fun s y t x β h hs ht hβ => ⟨?_, (hCb s y t x β h hs ht hβ).2⟩⟩
    exact le_trans (by positivity) (hCb s y t x β h hs ht hβ).1
  refine ⟨hint μ.1 μ.2, fun ζ s t β h => ?_, fun φ ε hε => ?_⟩
  · -- finiteness of both partition functions
    intro ν
    have : SFinite ζ.1 := sFinite_of_mem_icm_union_zero (Or.inl ζ.2)
    set T' : ℝ := max |s| |t| + 1 with hT'_def
    have hsT : s ∈ Set.Icc (-T') T' :=
      ⟨by linarith [neg_abs_le s, le_max_left |s| |t|],
        by linarith [le_abs_self s, le_max_left |s| |t|]⟩
    have htT : t ∈ Set.Icc (-T') T' :=
      ⟨by linarith [neg_abs_le t, le_max_right |s| |t|],
        by linarith [le_abs_self t, le_max_right |s| |t|]⟩
    have hβB : β ∈ Set.Icc (-(|β| + 1)) (|β| + 1) :=
      ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
    obtain ⟨C, hC, hz⟩ := hbox T' (|β| + 1) (by positivity) (by positivity)
    obtain ⟨C₁, c, hC₁, hc, hconv⟩ :=
      GaussianAnalysis.lintegral_gaussianPDFReal_poly_exp_le ha (sub_pos.2 h)
    obtain ⟨C', hC', hG⟩ := superposition_density_gauss_le (Z ω) hC hz hf hA hfb
      ⟨C₁, hC₁, hconv⟩
    have hfinζ : ∫⁻ y, ENNReal.ofReal (C' * Real.exp (-(c * y ^ 2))) ∂ζ.1 < ∞ := by
      calc ∫⁻ y, ENNReal.ofReal (C' * Real.exp (-(c * y ^ 2))) ∂ζ.1
          = ∫⁻ y, ENNReal.ofReal C' * ENNReal.ofReal (Real.exp (-(c * y ^ 2))) ∂ζ.1 :=
            lintegral_congr fun y => ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal C' * ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * y ^ 2))) ∂ζ.1 :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ζ.2.2 c hc)
    refine ⟨?_, ?_⟩
    · rw [measurePartition_eq_lintegral_terminal]
      exact lt_of_le_of_lt (lintegral_mono fun y =>
        (hG s t β h hsT htT hβB le_rfl y).1) hfinζ
    · exact lt_of_le_of_lt (lintegral_mono fun y =>
        (hG s t β h hsT htT hβB le_rfl y).2) hfinζ
  · -- the limit
    obtain ⟨C, hC, hz⟩ := hbox T B hT hB
    -- `eq:musat-2`, amended L11: the shared Gaussian convolution gives a/4 decay.
    obtain ⟨C₁, hC₁, hconv⟩ := lintegral_gaussian_poly_exp_printed_le ha
    have hconv' : ∀ τ : ℝ≥0, (τ : ℝ) ≤ min (1 / 2) (1 / (2 * a)) → ∀ y : ℝ,
        (∫⁻ x, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 τ (x - y) *
          (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2)))) ≤
            ENNReal.ofReal (C₁ * Real.exp (-(a / 4 * y ^ 2))) := by
      intro τ hτ y
      by_cases hτ0 : τ = 0
      · subst hτ0
        simp only [ProbabilityTheory.gaussianPDFReal_zero_var, Pi.zero_apply, zero_mul,
          ENNReal.ofReal_zero, lintegral_zero]
        exact bot_le
      · exact hconv τ (pos_iff_ne_zero.2 hτ0) hτ y
    obtain ⟨C', hC', hG⟩ := superposition_density_gauss_le (Z ω) hC hz hf hA hfb
      ⟨C₁, hC₁, hconv'⟩
    set c : ℝ := a / 4 with hc_def
    set c₁ : ℝ := a / 8 with hc₁_def
    have hc₁ : 0 < c₁ := by positivity
    have hc₁c : 2 * c₁ ≤ c := by rw [hc₁_def, hc_def]; linarith
    have hc₁a : 2 * c₁ ≤ a := by rw [hc₁_def]; linarith
    obtain ⟨δm, Mm, hδm, hMm, hmom⟩ := icm_gaussian_moment_bounded_near φ μ c₁ hc₁
    -- the tail radius `n` (L12: the tail domain is `[-n, n]ᶜ`)
    have htend : Tendsto (fun n : ℕ => (C' + A) * Mm * Real.exp (-(c₁ * (n : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hc₁
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))).const_mul
        ((C' + A) * Mm)
      simpa using this
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
    set X : ℝ := Real.exp (c₁ * (n : ℝ) ^ 2) * Mm with hX_def
    have hX : 0 < X := by positivity
    set ε₁ : ℝ := ε / (3 * (X + 1)) with hε₁_def
    have hε₁ : 0 < ε₁ := by positivity
    have hε₁X : ε₁ * X < ε / 3 := by
      rw [hε₁_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    -- `eq:musat-1`, amended D7: apply (vi) to f+q and q, then subtract.
    let q : ℝ → ℝ := fun y => Real.exp (-(y ^ 2))
    have hq : Continuous q := by fun_prop
    have hqpos : ∀ y, 0 < q y := fun y => Real.exp_pos _
    have hq1 : ∀ y, q y ≤ 1 := fun y => Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg y))
    have hfA : ∀ y, f y ≤ A := fun y => (hfb y).2.trans
      (mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])))
    have hqc : q ∈ cicm := mem_cicm_of_bounded hq hqpos hq1
    have hfqc : (fun y => f y + q y) ∈ cicm := mem_cicm_of_bounded (hf.add hq)
      (fun y => add_pos_of_nonneg_of_pos (hf0 y) (hqpos y))
      (fun y => add_le_add (hfA y) (hq1 y))
    let q' : ↥cicm := ⟨q, hqc⟩
    let fq : ↥cicm := ⟨fun y => f y + q y, hfqc⟩
    obtain ⟨δfq, hδfq, hcorefq⟩ := hlim.2 B ((n : ℝ) + 1) T hB (by positivity) hT fq
      (ε₁ / 2) (by positivity)
    obtain ⟨δq, hδq, hcoreq⟩ := hlim.2 B ((n : ℝ) + 1) T hB (by positivity) hT q'
      (ε₁ / 2) (by positivity)
    have hadd : volume.withDensity (fun y => ENNReal.ofReal (f y + q y)) =
        volume.withDensity (fun y => ENNReal.ofReal (f y)) +
          volume.withDensity (fun y => ENNReal.ofReal (q y)) := by
      simp_rw [ENNReal.ofReal_add (hf0 _) (hqpos _).le]
      exact withDensity_add_left hf.measurable.ennreal_ofReal _
    have hcore : ∀ (s t y β : ℝ) (h : s < t), s ∈ Set.Icc (-T) T →
        t ∈ Set.Icc (-T) T → t - s < min δfq δq →
        y ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) → β ∈ Set.Icc (-B) B →
        |(terminalSuperposition (Z ω) β s t y h
          (volume.withDensity (fun x => ENNReal.ofReal (f x)))).toReal - f y| < ε₁ ∧
        |(superposition (Z ω) β s t y h
          (volume.withDensity (fun x => ENNReal.ofReal (f x)))).toReal - f y| < ε₁ := by
      intro s t y β h hs ht hst hy hβ
      have hcfq := hcorefq fq s t y β h (by rw [cicmDistance_self]; exact hδfq) hs ht
        (lt_of_lt_of_le hst (min_le_left _ _)) hy hβ
      have hcq := hcoreq q' s t y β h (by rw [cicmDistance_self]; exact hδq) hs ht
        (lt_of_lt_of_le hst (min_le_right _ _)) hy hβ
      have hfinq := hlim.1 q' s t y β h
      have hfinfq := hlim.1 fq s t y β h
      have hsubtract : ∀ (F Q G : ℝ≥0∞), F + Q = G → Q < ∞ → G < ∞ →
          |G.toReal - (f y + q y)| < ε₁ / 2 → |Q.toReal - q y| < ε₁ / 2 →
          |F.toReal - f y| < ε₁ := by
        intro F Q G he hQ hG hpos hqerr
        have hF : F ≠ ∞ := (lt_of_le_of_lt (le_self_add) (he.symm ▸ hG)).ne
        have her := ENNReal.toReal_add hF hQ.ne
        rw [he] at her
        rw [abs_lt] at hpos hqerr ⊢
        constructor <;> linarith
      constructor
      · apply hsubtract _ _ _ _ hfinq.2 hfinfq.2 hcfq.1 hcq.1
        change (∫⁻ x, _ ∂_) + (∫⁻ x, _ ∂_) = ∫⁻ x, _ ∂_
        rw [hadd, lintegral_add_measure]
      · apply hsubtract _ _ _ _ hfinq.1 hfinfq.1 hcfq.2 hcq.2
        change (∫⁻ x, _ ∂_) + (∫⁻ x, _ ∂_) = ∫⁻ x, _ ∂_
        rw [hadd, lintegral_add_measure]
    obtain ⟨-, htest⟩ := icm_gaussian_test_integral_near φ μ f hf ⟨A, a, hA, ha, habs⟩
    obtain ⟨δt, hδt, htest⟩ := htest (ε / 3) (by positivity)
    refine ⟨min (min δm δt) (min (min δfq δq) (min (1 / 2) (1 / (2 * a)))), by positivity,
      fun ζ s t β h hd hs ht hst hβ => ?_⟩
    intro ν
    have : SFinite ζ.1 := sFinite_of_mem_icm_union_zero (Or.inl ζ.2)
    have : IsFiniteMeasureOnCompacts ζ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero
      (Or.inl ζ.2)
    have hτp : 0 < t - s := sub_pos.2 h
    have hdm : icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δm :=
      lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_left _ _))
    have hdt : icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δt :=
      lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_right _ _))
    have hstc : t - s < min δfq δq := lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _))
    have hst1 : t - s ≤ min (1 / 2) (1 / (2 * a)) :=
      (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_right _ _))).le
    -- the Gaussian moment and the compact mass of `ζ` (L10)
    have hgi : Integrable (fun y => Real.exp (-(c₁ * y ^ 2))) ζ.1 :=
      integrable_exp_of_mem_icm_union_zero (Or.inl ζ.2) hc₁
    have hIζ : ∫ y, Real.exp (-(c₁ * y ^ 2)) ∂ζ.1 ≤ Mm := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        hgi.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hMm.le (hmom ζ hdm).le
    have hIζ0 : 0 ≤ ∫ y, Real.exp (-(c₁ * y ^ 2)) ∂ζ.1 :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hmass : ζ.1.real (Set.Icc (-(n : ℝ)) n) ≤ X :=
      (measureReal_Icc_le_exp_mul_integral hc₁.le hgi n).trans
        (mul_le_mul_of_nonneg_left hIζ (Real.exp_pos _).le)
    have hSfin : ζ.1 (Set.Icc (-(n : ℝ)) n) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    have htestζ := htest ζ hdt
    set E : ℝ := (C' + A) * Real.exp (-(c₁ * (n : ℝ) ^ 2)) with hE_def
    have hE : 0 ≤ E := by positivity
    have hEM : E * ∫ y, Real.exp (-(c₁ * y ^ 2)) ∂ζ.1 < ε / 3 := by
      calc E * ∫ y, Real.exp (-(c₁ * y ^ 2)) ∂ζ.1 ≤ E * Mm := mul_le_mul_of_nonneg_left hIζ hE
        _ = (C' + A) * Mm * Real.exp (-(c₁ * (n : ℝ) ^ 2)) := by rw [hE_def]; ring
        _ < ε / 3 := hn
    have hGb := hG s t β h hs ht hβ hst1
    -- the generic final estimate for either superposition `F`
    have hfinal : ∀ F : ℝ → ℝ≥0∞, Measurable F →
        (∀ y, F y ≤ ENNReal.ofReal (C' * Real.exp (-(c * y ^ 2)))) →
        (∀ y ∈ Set.Icc (-(n : ℝ)) n, |(F y).toReal - f y| < ε₁) →
        |(∫⁻ y, F y ∂ζ.1).toReal - ∫ y, f y ∂μ.1| < ε := by
      intro F hFm hFb hFc
      have hFfin : ∀ y, F y < ∞ := fun y => lt_of_le_of_lt (hFb y) ENNReal.ofReal_lt_top
      have hFr : ∀ y, (F y).toReal ≤ C' * Real.exp (-(c * y ^ 2)) := fun y =>
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hFb y)
      have hcc : ∀ y, Real.exp (-(c * y ^ 2)) ≤ Real.exp (-(c₁ * y ^ 2)) := fun y =>
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])
      have hpt : ∀ y, |(F y).toReal - f y| ≤
          ε₁ * (Set.Icc (-(n : ℝ)) n).indicator 1 y + E * Real.exp (-(c₁ * y ^ 2)) := by
        intro y
        by_cases hy : y ∈ Set.Icc (-(n : ℝ)) n
        · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
          have := hFc y hy
          have : 0 ≤ E * Real.exp (-(c₁ * y ^ 2)) := by positivity
          linarith
        · rw [Set.indicator_of_notMem hy, mul_zero, zero_add]
          have hny : (n : ℝ) ^ 2 ≤ y ^ 2 := by
            have : (n : ℝ) < |y| := by
              by_contra hc'
              push Not at hc'
              exact hy (abs_le.1 hc')
            rw [← sq_abs y]
            exact pow_le_pow_left₀ (Nat.cast_nonneg n) this.le 2
          have h2 : Real.exp (-(c * y ^ 2)) ≤
              Real.exp (-(c₁ * (n : ℝ) ^ 2)) * Real.exp (-(c₁ * y ^ 2)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
          have h3 : Real.exp (-(a * y ^ 2)) ≤
              Real.exp (-(c₁ * (n : ℝ) ^ 2)) * Real.exp (-(c₁ * y ^ 2)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
          have hF0 := (ENNReal.toReal_nonneg : 0 ≤ (F y).toReal)
          calc |(F y).toReal - f y| ≤ (F y).toReal + f y := by
                rw [abs_le]
                constructor <;> linarith [hf0 y]
            _ ≤ C' * Real.exp (-(c * y ^ 2)) + A * Real.exp (-(a * y ^ 2)) :=
                add_le_add (hFr y) (hfb y).2
            _ ≤ C' * (Real.exp (-(c₁ * (n : ℝ) ^ 2)) * Real.exp (-(c₁ * y ^ 2))) +
                A * (Real.exp (-(c₁ * (n : ℝ) ^ 2)) * Real.exp (-(c₁ * y ^ 2))) :=
                add_le_add (mul_le_mul_of_nonneg_left h2 hC'.le)
                  (mul_le_mul_of_nonneg_left h3 hA.le)
            _ = E * Real.exp (-(c₁ * y ^ 2)) := by rw [hE_def]; ring
      have hmain := abs_lintegral_toReal_sub_integral_le hFm hFfin (hint ζ.1 ζ.2) hgi
        (fun y => (hFr y).trans (mul_le_mul_of_nonneg_left (hcc y) hC'.le))
        measurableSet_Icc hSfin hpt
      have hm1 : ε₁ * ζ.1.real (Set.Icc (-(n : ℝ)) n) ≤ ε₁ * X :=
        mul_le_mul_of_nonneg_left hmass hε₁.le
      calc |(∫⁻ y, F y ∂ζ.1).toReal - ∫ y, f y ∂μ.1|
          ≤ |(∫⁻ y, F y ∂ζ.1).toReal - ∫ y, f y ∂ζ.1| +
            |(∫ y, f y ∂ζ.1) - ∫ y, f y ∂μ.1| := abs_sub_le _ _ _
        _ < ε := by linarith
    have hheat := continuous_heat₃ hτp
    have hνs : SFinite ν := by infer_instance
    refine ⟨?_, ?_⟩
    · -- first display: `∫∫ f(x) Z(t,x|s,y) dx ζ(dy)`
      rw [measurePartition_eq_lintegral_terminal]
      refine hfinal _ ?_ (fun y => (hGb y).1) (fun y hy => ?_)
      · have hm : Measurable fun q : ℝ × ℝ =>
            ENNReal.ofReal (heat (t - s) (q.2 - q.1) * Z ω (⟨(s, q.1, t, q.2), h.le⟩, β)) := by
          apply Measurable.ennreal_ofReal
          apply Continuous.measurable
          fun_prop
        exact hm.lintegral_prod_right'
      · have hy' : y ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact (hcore s t y β h hs ht hstc hy' hβ).1
    · -- second display: `∫∫ f(y) Z(t,x|s,y) dy ζ(dx)`
      refine hfinal _ ?_ (fun y => (hGb y).2) (fun y hy => ?_)
      · have hm : Measurable fun q : ℝ × ℝ =>
            ENNReal.ofReal (heat (t - s) (q.1 - q.2) * Z ω (⟨(s, q.2, t, q.1), h.le⟩, β)) := by
          apply Measurable.ennreal_ofReal
          apply Continuous.measurable
          fun_prop
        exact hm.lintegral_prod_right'
      · have hy' : y ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact (hcore s t y β h hs ht hstc hy' hβ).2

end GreensCDRP
end
