module

public import ErgodicTheory.MarkovSemigroup
public import Mathlib.Dynamics.Ergodic.Function

/-! The common fixed space of an ergodic stationary Markov semigroup consists of constants. Application: `pr:bfP3`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace ErgodicTheory

variable {X : Type*}

/-- Translation of a state path, used in `pr:bfP3`. -/
def statePathShift (u : ℝ) (p : ℝ → X) : ℝ → X := fun t => p (t + u)

/-- A stationary state-path law with the prescribed two-time laws and ergodic
real-time translations, as used in `pr:bfP3`. -/
def IsErgodicStationaryPathLaw [MeasurableSpace X]
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (Q : Measure (ℝ → X)) : Prop :=
  IsProbabilityMeasure Q ∧
  (∀ u, Q.map (statePathShift u) = Q) ∧
  Q.map (fun p => p 0) = (P : Measure X) ∧
  (∀ t : ℝ≥0,
    Q.map (fun p => (p 0, p (t : ℝ))) = (P : Measure X) ⊗ₘ K t) ∧
  ∀ A : Set (ℝ → X), MeasurableSet A →
    (∀ u : ℝ, statePathShift u ⁻¹' A =ᵐ[Q] A) →
    Q A = 0 ∨ Q A = 1

private theorem fixed_fiber [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : IsStationaryMarkovSemigroup P K) (g : X → ℝ)
    (hg : MemLp g 2 (P : Measure X)) (t : ℝ≥0)
    (hfix : (fun x => ∫ y, g y ∂K t x) =ᵐ[(P : Measure X)] g) :
    ∀ᵐ x ∂(P : Measure X), ∀ᵐ y ∂K t x, g y = g x := by
  let : IsMarkovKernel (K t) := hK.1 t
  -- The stationary square identity gives a nonnegative discrepancy of mean zero.
  have hs := hK.integral_integral t hg.integrable_sq
  have hi : Integrable (fun x => (∫ y, g y ^ 2 ∂K t x) - g x ^ 2)
      (P : Measure X) := hs.2.1.sub hg.integrable_sq
  have hn : 0 ≤ᵐ[(P : Measure X)]
      (fun x => (∫ y, g y ^ 2 ∂K t x) - g x ^ 2) := by
    filter_upwards [hK.ae_memLp t hg, hfix] with x hx he
    have hv := variance_nonneg g (K t x)
    rw [variance_eq_sub hx, he] at hv
    exact hv
  have hz : (∫ x, (∫ y, g y ^ 2 ∂K t x) - g x ^ 2 ∂(P : Measure X)) = 0 := by
    rw [integral_sub hs.2.1 hg.integrable_sq, hs.2.2, sub_self]
  have hd := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  -- Zero variance in each transition fiber forces equality of the two values.
  filter_upwards [hK.ae_memLp t hg, hfix, hd] with x hx he hd
  have hv : variance g (K t x) = 0 := by
    rw [variance_eq_sub hx, he]
    exact hd
  filter_upwards [ae_eq_integral_of_variance_eq_zero hx hv] with y hy
  exact hy.trans he

/-- Common fixed functions of the transition kernels are constant under an
 ergodic stationary state-path law. This is the fixed-space step of `pr:bfP3`. -/
theorem kernel_fixed_constant
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : IsStationaryMarkovSemigroup P K)
    (Q : Measure (ℝ → X)) (hQ : IsErgodicStationaryPathLaw P K Q)
    (f : X → ℝ) (hf : MemLp f 2 (P : Measure X))
    (hfix : ∀ t : ℝ≥0,
      (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
      (fun x => ∫ y, f y ∂K t x) =ᵐ[(P : Measure X)] f) :
    ∃ c : ℝ, f =ᵐ[(P : Measure X)] (fun _ => c) := by
  let : IsProbabilityMeasure Q := hQ.1
  -- Choose a measurable representative before forming path level events.
  let g := hf.aestronglyMeasurable.mk f
  have hgM : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[(P : Measure X)] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : MemLp g 2 (P : Measure X) := (memLp_congr_ae hfg).mp hf
  have hgf : ∀ t : ℝ≥0, (fun x => ∫ y, g y ∂K t x) =ᵐ[(P : Measure X)] g := by
    intro t
    exact (hK.integral_congr t hf hfg).2.2.symm.trans ((hfix t).2.trans hfg)
  -- The two-time law transports the zero square discrepancy to positive times.
  have hpos : ∀ t : ℝ≥0, ∀ᵐ p ∂Q, g (p (t : ℝ)) = g (p 0) := by
    intro t
    let : IsMarkovKernel (K t) := hK.1 t
    have hj : ∀ᵐ z ∂((P : Measure X) ⊗ₘ K t), g z.2 = g z.1 :=
      Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun (hgM.comp measurable_snd) (hgM.comp measurable_fst))
        (fixed_fiber P K hK g hg t (hgf t))
    rw [← hQ.2.2.2.1 t] at hj
    exact ae_of_ae_map ((measurable_pi_apply 0).prodMk
      (measurable_pi_apply (t : ℝ))).aemeasurable hj
  -- Stationarity supplies the same equality at negative times.
  have hall : ∀ u : ℝ, ∀ᵐ p ∂Q, g (p u) = g (p 0) := by
    intro u
    by_cases hu : 0 ≤ u
    · simpa only [Real.coe_toNNReal u hu] using hpos (Real.toNNReal u)
    · have hnu : 0 ≤ -u := le_of_lt (neg_pos.mpr (lt_of_not_ge hu))
      have hm : Measurable (statePathShift u : (ℝ → X) → (ℝ → X)) :=
        Measurable.of_eval fun t => measurable_pi_apply (t + u)
      have hh := hpos (Real.toNNReal (-u))
      rw [← hQ.2.1 u] at hh
      have hh' := ae_of_ae_map hm.aemeasurable hh
      filter_upwards [hh'] with p hp
      simpa only [statePathShift, Real.coe_toNNReal (-u) hnu, neg_add_cancel,
        zero_add] using hp.symm
  -- Invariant level events have probability zero or one; countable separation
  -- then identifies one common real value.
  have hc : ∃ c : ℝ, (fun p : ℝ → X => g (p 0)) =ᵐ[Q] (fun _ => c) := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro U hU
    let A : Set (ℝ → X) := (fun p => g (p 0)) ⁻¹' U
    have hA : MeasurableSet A := hU.preimage (hgM.comp (measurable_pi_apply 0))
    have hinv : ∀ u : ℝ, statePathShift u ⁻¹' A =ᵐ[Q] A := by
      intro u
      filter_upwards [hall u] with p hp
      simp only [A, mem_preimage, statePathShift, zero_add, hp]
    rcases hQ.2.2.2.2 A hA hinv with hz | ho
    · right
      exact (measure_eq_zero_iff_ae_notMem.mp hz)
    · left
      have hz : Q Aᶜ = 0 := by rw [measure_compl hA (measure_ne_top Q A), ho, measure_univ, tsub_self]
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun p hp => by
        simpa only [A, mem_preimage, mem_compl_iff, not_not] using hp
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, hfg.trans ?_⟩
  have he : ∀ᵐ x ∂Q.map (fun p : ℝ → X => p 0), g x = c :=
    (ae_map_iff (measurable_pi_apply 0).aemeasurable
      (measurableSet_eq_fun hgM measurable_const)).mpr hc
  rwa [hQ.2.2.1] at he

end ErgodicTheory
