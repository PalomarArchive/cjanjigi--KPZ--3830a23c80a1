module

public import ExtremeDecomposition.Proofs.MarkovCylinderCheckArbitraryAux
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin (9.2)–(9.4): the ordered finite-dimensional formulas imply the
Markov conditional law, for an arbitrary linearly ordered time set. -/
theorem mem_markovLaws_of_ordered_cylinders_arbitrary {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (P : ProbabilityMeasure (ProcessPath E))
    (h : ∀ (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
      (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)),
      (P : Measure (ProcessPath E))
          (Set.ofPred (fun ω => ∀ s ∈ t :: ts, ω s ∈ A s)) =
        ∫⁻ x, cylinderKernel p A hA t ts ht x Set.univ
          ∂((P.map (processCoordinate t) : Measure (E t)).restrict (A t))) :
    P ∈ markovLaws p := by
  classical
  intro s
  -- Use the measurable future laws constructed from (9.2).
  obtain ⟨F, hFm, hF⟩ := exists_measurable_futureLaw p hp s
  refine ⟨F, hF, ?_⟩
  let μ : Measure (ProcessPath E) := P
  let r : ProcessPath E → ((t : Iic s) → E t.val) := fun ω t => ω t.val
  let G : Set (Set (ProcessPath E)) := {C | ∃ D ∈
    squareCylinders (fun t : Iic s => {A : Set (E t.val) | MeasurableSet A}), r ⁻¹' D = C}
  have hpast : pastLE E s ≤ (inferInstance : MeasurableSpace (ProcessPath E)) := by
    apply iSup_le
    intro t
    exact (measurable_pi_apply t.val).comap_le
  have hfuture : Measurable (restrictFuture (E := E) s) :=
    Measurable.of_eval fun t => measurable_pi_apply t.val
  have hcoord : Measurable (processCoordinate (E := E) s) := measurable_pi_apply s
  have hfamily : Measurable (fun ω : ProcessPath E =>
      (F (ω s) : Measure (FuturePath E s))) :=
    measurable_subtype_coe.comp (hFm.comp hcoord)
  have hpiFuture := isPiSystem_squareCylinders
    (fun t : Ioi s => MeasurableSpace.isPiSystem_measurableSet (α := E t.val))
    (fun _ => MeasurableSet.univ)
  have hpiPast : IsPiSystem G :=
    (isPiSystem_squareCylinders
      (fun t : Iic s => MeasurableSpace.isPiSystem_measurableSet (α := E t.val))
      (fun _ => MeasurableSet.univ)).comap r
  have hgenerate : pastLE E s = MeasurableSpace.generateFrom G := by
    calc
      pastLE E s = MeasurableSpace.comap r (inferInstance : MeasurableSpace ((t : Iic s) → E t.val)) := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
          MeasurableSpace.comap_comp]
        rfl
      _ = MeasurableSpace.generateFrom G := by
        rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]
        rfl
  have huniv : (univ : Set (ProcessPath E)) ∈ G := by
    refine ⟨univ, ⟨∅, fun _ => univ, ?_, ?_⟩, preimage_univ⟩
    · exact fun _ _ => MeasurableSet.univ
    · simp
  -- Extend the rectangle identity on the future generating π-system.
  have hrect : ∀ C ∈ G, ∀ B : Set (FuturePath E s), MeasurableSet B →
      μ (restrictFuture s ⁻¹' B ∩ C) =
        ∫⁻ ω in C, (F (ω s) : Measure (FuturePath E s)) B ∂μ := by
    rintro C ⟨D, ⟨J, A, hA, rfl⟩, rfl⟩
    have hAm : ∀ t, MeasurableSet (A t) := by
      simpa only [mem_univ_pi, mem_ofPred_eq] using hA
    have heq : (μ.restrict (r ⁻¹' (J : Set (Iic s)).pi A)).map (restrictFuture s) =
        (μ.restrict (r ⁻¹' (J : Set (Iic s)).pi A)).bind
          (fun ω => (F (ω s) : Measure (FuturePath E s))) := by
      apply ext_of_generate_finite _ generateFrom_squareCylinders.symm hpiFuture
      · rintro B ⟨K, B, hB, rfl⟩
        have hBm : ∀ t, MeasurableSet (B t) := by
          simpa only [mem_univ_pi, mem_ofPred_eq] using hB
        have hBset := MeasurableSet.pi K.countable_toSet (fun t _ => hBm t)
        rw [Measure.map_apply hfuture hBset,
          Measure.restrict_apply (hBset.preimage hfuture),
          Measure.bind_apply hBset hfamily.aemeasurable]
        exact past_future_rectangle_integral p P h s F hF J A hAm K B hBm
      · rw [Measure.map_apply hfuture MeasurableSet.univ,
          Measure.bind_apply MeasurableSet.univ hfamily.aemeasurable]
        simp only [preimage_univ, measure_univ, lintegral_one]
    intro B hB
    have he := congrArg (fun ν : Measure (FuturePath E s) => ν B) heq
    rw [Measure.map_apply hfuture hB,
      Measure.restrict_apply (hB.preimage hfuture),
      Measure.bind_apply hB hfamily.aemeasurable] at he
    exact he
  intro B hB
  let f : ProcessPath E → ℝ≥0∞ := fun ω => (F (ω s) : Measure (FuturePath E s)) B
  have hfm : Measurable f := (Measure.measurable_coe hB).comp hfamily
  have hpre : MeasurableSet (restrictFuture s ⁻¹' B) := hB.preimage hfuture
  -- Extend the same identity on the past generating π-system.
  have hlower (C : Set (ProcessPath E)) (hC : MeasurableSet[pastLE E s] C) :
      μ (restrictFuture s ⁻¹' B ∩ C) = ∫⁻ ω in C, f ω ∂μ := by
    have hbasic : ∀ C ∈ G, μ.restrict (restrictFuture s ⁻¹' B) C = μ.withDensity f C := by
      intro C hC'
      have hCm : MeasurableSet C := hpast _ (hgenerate ▸ MeasurableSpace.measurableSet_generateFrom hC')
      rw [Measure.restrict_apply hCm, withDensity_apply f hCm, Set.inter_comm]
      exact hrect C hC' B hB
    have he := ext_on_measurableSpace_of_generate_finite
      (inferInstance : MeasurableSpace (ProcessPath E)) G hbasic hpast hgenerate hpiPast
      (hbasic univ huniv) hC
    rw [Measure.restrict_apply (hpast _ hC),
      withDensity_apply f (hpast _ hC), Set.inter_comm] at he
    exact he
  -- The bounded, past-measurable evaluation is the conditional probability in (9.4).
  have hcoordPast : Measurable[pastLE E s] (processCoordinate (E := E) s) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun t : Iic s => MeasurableSpace.comap
      (processCoordinate t.val) (inferInstance : MeasurableSpace (E t.val))) ⟨s, le_rfl⟩
  have hmeval : Measurable (fun x : E s => (F x : Measure (FuturePath E s)) B) :=
    (Measure.measurable_coe hB).comp (measurable_subtype_coe.comp hFm)
  have hgm : Measurable[pastLE E s] (fun ω => (f ω).toReal) :=
    (hmeval.comp hcoordPast).ennreal_toReal
  have hfinite (ω : ProcessPath E) : f ω < ∞ := measure_lt_top _ _
  have hbound (ω : ProcessPath E) : f ω ≤ 1 := prob_le_one
  have hlinfinite : (∫⁻ ω, f ω ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp : (∫⁻ _ω : ProcessPath E, (1 : ℝ≥0∞) ∂μ) ≠ ∞)
      (lintegral_mono hbound)
  have hgint : Integrable (fun ω => (f ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hfm.aemeasurable hlinfinite
  have hint : Integrable ((restrictFuture s ⁻¹' B).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hpre
  refine ⟨hint, ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hpast hint
    (fun _ _ _ => hgint.integrableOn) _ hgm.stronglyMeasurable.aestronglyMeasurable
  intro C hC _
  calc
    (∫ ω in C, (f ω).toReal ∂μ) = (∫⁻ ω in C, f ω ∂μ).toReal :=
      integral_toReal hfm.aemeasurable (ae_of_all _ hfinite)
    _ = (μ (restrictFuture s ⁻¹' B ∩ C)).toReal := congrArg ENNReal.toReal (hlower C hC).symm
    _ = ∫ ω in C, (restrictFuture s ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [setIntegral_indicator hpre, integral_const]
      simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      rw [Set.inter_comm]

end ExtremeDecomposition

end
