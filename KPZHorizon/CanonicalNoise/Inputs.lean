module

public import KPZHorizon.CanonicalNoise.AuxiliaryInputs
public import PathLaws.Brownian.MeasureTransport
public import PathLaws.Brownian.IndependentCoordinates
public import HermiteSobolev.Frozen.ProbabilitySpace.ExistsProbabilitySpaceModel

/-! # Horizon inputs on the completed canonical product

G9 lifts the auxiliary Brownian inputs to the common completed product.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev PathLaws PathLaws.Queues

namespace KPZHorizon
attribute [local instance_reducible] NullMeasurableSpace

/-- The completed whole product carries the independent Brownian inputs bound
by the horizon multiline and queue theorems (Brownian tools, multiline
invariance, and queue transition law; sec:prob-space). -/
theorem exists_canonical_product_horizon_inputs_aux
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (Q : Measure (ℕ → C(ℝ, ℝ))) [IsProbabilityMeasure Q]
    (hInd : iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q)
    (hBrownian : ∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
      (fun b : ℕ → C(ℝ, ℝ) => b n) Q) :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
      inferInstanceAs (MeasurableSpace
        (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
    let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
      ∃ (B : HDual × (ℕ → C(ℝ, ℝ)) → PinnedPath)
        (Y : HDual × (ℕ → C(ℝ, ℝ)) → Fin n → PinnedPath)
        (D : HDual × (ℕ → C(ℝ, ℝ)) → ZeroSlopeDriver),
        Measurable B ∧ Measurable Y ∧ Measurable D ∧
        is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a ∧
        is_nu lam (Measure.map Y P) ∧ HasLaw Y (Measure.map Y P) P ∧
        IndepFun B Y P ∧ IsTwoSidedBrownianReal (fun ω => (D ω).1.1) P ∧
        IndepFun D Y P ∧ is_standard_driver_law (Measure.map D P) ∧
        (∀ i : Fin n,
          is_two_sided_brownian_with_drift (fun ω => (Y ω i).1) P 1 (lam.1 i) ∧
          IndepFun B (fun ω => Y ω i) P) ∧
        IndepFun (fun ω => (B ω, Y ω, D ω))
          (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.1) P := by
  let : IsProbabilityMeasure μ.val := μ.property.1
  let P₀ := μ.val.prod Q
  have hs := measurePreserving_snd (μ := μ.val) (ν := Q)
  have ms₀ : @Measurable (HDual × (ℕ → C(ℝ, ℝ))) (ℕ → C(ℝ, ℝ))
      (@NullMeasurableSpace.instMeasurableSpace _ inferInstance P₀) _ Prod.snd :=
    fun _ ht => (hs.measurable ht).nullMeasurableSet
  have hevent (t : Set (ℕ → C(ℝ, ℝ))) (ht : MeasurableSet t) :
      P₀ (Prod.snd ⁻¹' t) = Q t := by
    rw [← Measure.map_apply hs.measurable ht, hs.map_eq]
  have hind {E : Type} [MeasurableSpace E]
      (f : (ℕ → C(ℝ, ℝ)) → E) (mf : Measurable f) :=
    (PathLaws.indepFun_completion_iff P₀
      (fun ω => f ω.2) (fun ω => ω.1)).mpr
      (indepFun_prod measurable_id mf).symm
  let : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
    inferInstanceAs (MeasurableSpace
      (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
  let P := P₀.completion
  have hP : IsProbabilityMeasure P :=
    ⟨(Measure.completion_apply P₀ Set.univ).trans (measure_univ : P₀ Set.univ = 1)⟩
  let := hP
  -- The completed second projection still has exactly the prescribed law.
  have ms : Measurable (Prod.snd : HDual × (ℕ → C(ℝ, ℝ)) → _) :=
    ms₀
  have hs' : MeasurePreserving Prod.snd P Q := by
    refine ⟨ms, ?_⟩
    apply Measure.ext
    intro t ht
    rw [Measure.map_apply ms ht, Measure.completion_apply]
    exact hevent t ht
  have law {E : Type} [MeasurableSpace E]
      (f : (ℕ → C(ℝ, ℝ)) → E) (mf : Measurable f) :
      IdentDistrib f (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => f ω.2) Q P := by
    refine ⟨mf.aemeasurable, (mf.comp ms).aemeasurable, ?_⟩
    exact (Measure.map_map mf ms).symm.trans
      (congrArg (Measure.map f) hs'.map_eq) |>.symm
  refine ⟨hP, Measure.completion.isComplete P₀, ?_⟩
  intro n lam a
  -- Lift the H13 witnesses together, preserving every marginal and joint law.
  obtain ⟨B, Y, D, mB, mY, mD, hB, hν, hY, hBY, hD, hDY, hdriver⟩ :=
    exists_auxiliary_horizon_inputs Q hInd hBrownian n lam a
  have lY := law Y mY
  have lD := law D mD
  have hBY' := indepFun_of_identDistrib_pair hBY (law _ (mB.prodMk mY))
  have hDY' := indepFun_of_identDistrib_pair hDY (law _ (mD.prodMk mY))
  refine ⟨(fun ω => B ω.2), (fun ω => Y ω.2), (fun ω => D ω.2),
    mB.comp ms, mY.comp ms, mD.comp ms,
    brownian_drift_of_identDistrib hB
      (law _ (measurable_subtype_coe.comp mB)),
    lY.map_eq ▸ hν, hasLaw_map (mY.comp ms).aemeasurable, hBY',
    hD.of_identDistrib (law _ (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp mD))), hDY', lD.map_eq ▸ hdriver, ?_, ?_⟩
  · intro i
    have hyi := (brownian_map_iff Q Y mY _
      (measurable_subtype_coe.comp (measurable_pi_apply i)) 1 (lam.1 i)).mp
        (hν.2.2 i)
    exact ⟨brownian_drift_of_identDistrib hyi (law _
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp mY))),
      hBY'.comp measurable_id (measurable_pi_apply i)⟩
  · -- Product independence separates the whole triple from the noise coordinate.
    exact hind _ (mB.prodMk (mY.prodMk mD))

/-- Horizon stochastic inputs exist unconditionally on a canonical completed
whole product (Brownian tools, multiline invariance; sec:prob-space). -/
theorem exists_completed_horizon_model_aux :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (Q : Measure (ℕ → C(ℝ, ℝ))),
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (let P₀ := μ.val.prod Q
       letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
         inferInstanceAs (MeasurableSpace
           (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
       let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
         ∃ (B : HDual × (ℕ → C(ℝ, ℝ)) → PinnedPath)
           (Y : HDual × (ℕ → C(ℝ, ℝ)) → Fin n → PinnedPath)
           (D : HDual × (ℕ → C(ℝ, ℝ)) → ZeroSlopeDriver),
           Measurable B ∧ Measurable Y ∧ Measurable D ∧
           is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a ∧
           is_nu lam (Measure.map Y P) ∧ HasLaw Y (Measure.map Y P) P ∧
           IndepFun B Y P ∧ IsTwoSidedBrownianReal (fun ω => (D ω).1.1) P ∧
           IndepFun D Y P ∧ is_standard_driver_law (Measure.map D P) ∧
           (∀ i : Fin n,
             is_two_sided_brownian_with_drift (fun ω => (Y ω i).1) P 1 (lam.1 i) ∧
             IndepFun B (fun ω => Y ω i) P) ∧
           IndepFun (fun ω => (B ω, Y ω, D ω))
             (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.1) P) := by
  -- Choose the canonical model and the auxiliary Brownian law once.
  obtain ⟨ι, _, _, μ, _⟩ := exists_probability_space_model
  obtain ⟨Q, hQ, hInd, hBrownian⟩ :=
    exists_independent_two_sided_brownian_coordinates_aux
  let := hQ
  exact ⟨ι, μ, Q, hQ, hInd, hBrownian,
    exists_canonical_product_horizon_inputs_aux ι μ Q hInd hBrownian⟩

end KPZHorizon
