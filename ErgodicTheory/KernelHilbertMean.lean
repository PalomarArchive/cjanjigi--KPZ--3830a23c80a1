module

public import ErgodicTheory.ContinuousMean
public import ErgodicTheory.MarkovFixedFunctions

/-! Hilbert-space time means for an ergodic stationary Markov semigroup. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace ErgodicTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

/-- The Hilbert averages of an ergodic stationary Markov semigroup converge to
its invariant mean. This is the projection step of `dz-erg104` and `b560`. -/
theorem kernel_hilbert_mean
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup P K)
    (Q : Measure (ℝ → X)) (hQ : ErgodicTheory.IsErgodicStationaryPathLaw P K Q)
    (f : X → ℝ) (hf : MemLp f 2 (P : Measure X)) :
    Tendsto (fun R : PositiveRadius => hilbertAverage hK.operator (hf.toLp f) R
      (((hK.operator_continuous (hf.toLp f)).comp continuous_real_toNNReal).integrableOn_Icc))
      radiusAtTop
      (𝓝 (Lp.const 2 (P : Measure X) (∫ x, f x ∂(P : Measure X)))) := by
  -- Apply the Hilbert mean theorem to the kernel contraction semigroup.
  obtain ⟨_, p, hp, horth, hlim⟩ := continuous_mean hK.operator
    hK.operator_zero hK.operator_add hK.operator_norm hK.operator_continuous (hf.toLp f)
  -- The stationary path law makes every common fixed function constant.
  have hfix : ∀ t : ℝ≥0,
      (∀ᵐ x ∂(P : Measure X), Integrable p (K t x)) ∧
      (fun x => ∫ y, p y ∂K t x) =ᵐ[(P : Measure X)] p := by
    intro t
    have ht := hK.operator_coe t (Lp.memLp p)
    rw [Lp.toLp_coeFn] at ht
    exact ⟨ht.1, ht.2.symm.trans (Filter.EventuallyEq.of_eq (congrArg
      (fun v : Lp ℝ 2 (P : Measure X) => (v : X → ℝ)) (hp t)))⟩
  obtain ⟨c, hc⟩ := ErgodicTheory.kernel_fixed_constant P K hK Q hQ p (Lp.memLp p) hfix
  have hpc : p = Lp.const 2 (P : Measure X) c := by
    apply Lp.ext
    exact hc.trans (Lp.coeFn_const 2 (P : Measure X) c).symm
  -- Pair orthogonality with the constant one to identify the projection's value.
  let one : Lp ℝ 2 (P : Measure X) := Lp.const 2 (P : Measure X) 1
  have hone : ∀ t : ℝ≥0, hK.operator t one = one := by
    intro t
    let : IsMarkovKernel (K t) := hK.1 t
    apply Lp.ext
    have ht := hK.operator_coe t (Lp.memLp one)
    rw [Lp.toLp_coeFn] at ht
    filter_upwards [ht.2, Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := (P : Measure X)) (1 : ℝ),
      hK.ae_ae t (Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := (P : Measure X)) (1 : ℝ))] with x hx h1 hfiber
    rw [hx, h1]
    calc
      (∫ y, one y ∂K t x) = ∫ _ : X, (1 : ℝ) ∂K t x :=
        integral_congr_ae hfiber
      _ = 1 := by simp
  have ho := horth one hone
  have hi : (∫ x, f x ∂(P : Measure X)) - c = 0 := by
    rw [real_inner_comm, L2.inner_def] at ho
    have he : (fun x => inner ℝ (one x) ((hf.toLp f - p) x)) =ᵐ[(P : Measure X)]
        (fun x => f x - c) := by
      filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := (P : Measure X)) (1 : ℝ),
        Lp.coeFn_sub (hf.toLp f) p, hf.coeFn_toLp, hc] with x h1 hs hf' hc'
      rw [h1, hs, Pi.sub_apply, hf', hc']
      simp only [RCLike.inner_apply, conj_trivial, Function.const_apply, mul_one]
    rw [integral_congr_ae he, integral_sub (hf.integrable (by norm_num)) (integrable_const c)] at ho
    simpa only [integral_const, probReal_univ, one_smul] using ho
  have hcmean : c = ∫ x, f x ∂(P : Measure X) := (sub_eq_zero.mp hi).symm
  rwa [hpc, hcmean] at hlim

end ErgodicTheory
