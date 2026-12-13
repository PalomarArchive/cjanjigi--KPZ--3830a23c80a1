module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin (9.2), (9.4): an ordered rectangle is obtained by conditioning its
strict future at the first coordinate and integrating over the first event. -/
theorem markovLaw_ordered_cylinder {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (p : TransitionKernels E)
    (P : ProbabilityMeasure (ProcessPath E)) (hP : P ∈ markovLaws p)
    (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)) :
    Measurable (fun x => cylinderKernel p A hA t ts ht x Set.univ) ∧
      (P : Measure (ProcessPath E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x, cylinderKernel p A hA t ts ht x Set.univ
          ∂((P.map (processCoordinate t) : Measure (E t)).restrict (A t)) := by
  classical
  let μ : Measure (ProcessPath E) := P
  let K := cylinderKernel p A hA t ts ht
  have hK : Measurable (fun x => K x Set.univ) := K.measurable_coe MeasurableSet.univ
  refine ⟨hK, ?_⟩
  -- The strict-future rectangle is measurable in the future product field.
  let B : Set (FuturePath E t) := {y | ∀ s : Set.Ioi t, s.val ∈ ts → y s ∈ A s.val}
  have hB : MeasurableSet B := by
    have heq : B = ⋂ s ∈ ts, {y | ∀ h : t < s, y ⟨s, h⟩ ∈ A s} := by
      ext y
      simp only [B, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h s hs hst => h ⟨s, hst⟩ hs, fun h s hs => h s.val hs s.property⟩
    rw [heq]
    refine ts.finite_toSet.measurableSet_biInter fun s _ => ?_
    have heq' : {y : FuturePath E t | ∀ h : t < s, y ⟨s, h⟩ ∈ A s} =
        ⋂ h : t < s, (fun y : FuturePath E t => y ⟨s, h⟩) ⁻¹' A s := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq']
    exact MeasurableSet.iInter fun h : t < s =>
      (hA s).preimage (measurable_pi_apply (⟨s, h⟩ : Set.Ioi t))
  have hfuture : Measurable (restrictFuture (E := E) t) :=
    Measurable.of_eval fun s => measurable_pi_apply s.val
  let C : Set (ProcessPath E) := processCoordinate t ⁻¹' A t
  have hcoord : Measurable (processCoordinate (E := E) t) := measurable_pi_apply t
  have hpast : pastLE E t ≤ (inferInstance : MeasurableSpace (ProcessPath E)) := by
    apply iSup_le
    intro s
    exact (measurable_pi_apply s.val).comap_le
  have hCpast : MeasurableSet[pastLE E t] C := by
    apply (MeasurableSpace.le_def.mp (le_iSup (fun s : Set.Iic t =>
      MeasurableSpace.comap (processCoordinate s.val) inferInstance) ⟨t, le_rfl⟩))
    exact ⟨A t, hA t, rfl⟩
  have hrectangle : {ω : ProcessPath E | ∀ s ∈ t :: ts, ω s ∈ A s} =
      restrictFuture t ⁻¹' B ∩ C := by
    ext ω
    simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, Set.mem_inter_iff,
      Set.mem_preimage, B, C, processCoordinate, restrictFuture]
    constructor
    · rintro ⟨hfirst, htail⟩
      exact ⟨fun s hs => htail s.val hs, hfirst⟩
    · rintro ⟨hfuture', hfirst⟩
      exact ⟨hfirst, fun s hs => hfuture' ⟨s, ht.rel_cons hs⟩ hs⟩
  -- Apply (9.4) on the first-coordinate event, which belongs to the past.
  obtain ⟨Q, hQ, hcond⟩ := hP t
  have hfinite (x : E t) : K x Set.univ ≠ ∞ := by
    rw [← hQ x ts ht A hA]
    exact measure_ne_top _ _
  have hbound (x : E t) : K x Set.univ ≤ 1 := by
    rw [← hQ x ts ht A hA]
    exact prob_le_one
  obtain ⟨hint, hce⟩ := hcond B hB
  have heval : (fun ω : ProcessPath E => ((Q (ω t) : Measure _) B).toReal) =
      (fun ω => (K (ω t) Set.univ).toReal) := by
    funext ω
    rw [hQ (ω t) ts ht A hA]
  have hreal : ∫ ω in C, (K (ω t) Set.univ).toReal ∂μ =
      (μ (restrictFuture t ⁻¹' B ∩ C)).toReal := by
    calc
      _ = ∫ ω in C, μ[(restrictFuture t ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
          pastLE E t] ω ∂μ := by
        apply integral_congr_ae
        exact ae_restrict_of_ae (hce.trans (Filter.EventuallyEq.of_eq heval)).symm
      _ = ∫ ω in C, (restrictFuture t ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ :=
        setIntegral_condExp hpast hint hCpast
      _ = _ := by
        rw [setIntegral_indicator (hB.preimage hfuture), integral_const]
        simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
        rw [Set.inter_comm]
  -- Convert the finite nonnegative evaluations back to lower integrals.
  have hlinfinite : (∫⁻ ω in C, K (ω t) Set.univ ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (by simp : (∫⁻ _ω in C, (1 : ℝ≥0∞) ∂μ) ≠ ∞)
    exact lintegral_mono fun ω => hbound (ω t)
  have hlin : μ (restrictFuture t ⁻¹' B ∩ C) =
      ∫⁻ ω in C, K (ω t) Set.univ ∂μ := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hlinfinite).mp
    exact hreal.symm.trans (integral_toReal
      (f := fun ω : ProcessPath E => K (ω t) Set.univ)
      (μ := μ.restrict C) (hK.comp hcoord).aemeasurable
      (ae_of_all _ fun ω => (hfinite (ω t)).lt_top))
  -- Push the remaining first-coordinate integral to its marginal.
  rw [hrectangle, hlin, ProbabilityMeasure.toMeasure_map P]
  exact (setLIntegral_map (hA t) hK hcoord).symm

end ExtremeDecomposition

end
