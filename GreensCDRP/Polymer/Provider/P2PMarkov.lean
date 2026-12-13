module

public import GreensCDRP.Polymer.Provider.P2PMarkovAux
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.EndpointFamilyMeasurable
public import GreensCDRP.Polymer.SegmentCylinderFactorization
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer

/-!
# CDRP conditional segment law

The endpoint-family density argument supplies the Borel kernel in
`prop:polyexist(iii)`. Cylinder factorization and two generating-class
extensions identify its conditional expectation.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

universe u

/-- The segment endpoint pair is measurable from the outside σ-algebra in
`prop:polyexist(iii)`, which includes both segment endpoints. -/
theorem measurable_segment_endpoints {s u v t : ℝ}
    (hsu : s < u) (huv : u < v) (hvt : v < t) :
    @Measurable _ _ (outsidePathSigma hsu huv hvt) inferInstance
      (fun X : Path s t =>
        (X ⟨u, hsu.le, (huv.trans hvt).le⟩,
          X ⟨v, (hsu.trans huv).le, hvt.le⟩)) := by
  have hu : @Measurable _ _ (outsidePathSigma hsu huv hvt) (borel ℝ)
      (fun X : Path s t => X ⟨u, hsu.le, (huv.trans hvt).le⟩) := by
    apply Measurable.of_comap_le
    unfold outsidePathSigma
    exact le_sup_of_le_left (le_iSup
      (fun r : ↥(Icc s u) => (borel ℝ).comap (fun X : Path s t =>
        X ⟨r.1, r.2.1, r.2.2.trans (huv.trans hvt).le⟩))
      ⟨u, hsu.le, le_rfl⟩)
  have hv : @Measurable _ _ (outsidePathSigma hsu huv hvt) (borel ℝ)
      (fun X : Path s t => X ⟨v, (hsu.trans huv).le, hvt.le⟩) := by
    apply Measurable.of_comap_le
    unfold outsidePathSigma
    exact le_sup_of_le_right (le_iSup
      (fun r : ↥(Icc v t) => (borel ℝ).comap (fun X : Path s t =>
        X ⟨r.1, (hsu.trans huv).le.trans r.2.1, r.2.2⟩))
      ⟨v, le_rfl, hvt.le⟩)
  exact hu.prodMk hv

/-- For the segment kernel in `prop:polyexist(iii)`, a bounded Borel test has
integrable restrictions and an outside-measurable, integrable prediction.
The setwise-measurability premise is the segment-kernel interface. -/
theorem p2p_segment_prediction_measurable {s u v t : ℝ}
    (hsu : s < u) (huv : u < v) (hvt : v < t)
    (Q : PathLaw s t) (Qseg : ℝ → ℝ → PathLaw u v)
    (hkernel : ∀ A : Set (Path u v), MeasurableSet A →
      Measurable (fun p : ℝ × ℝ => (Qseg p.1 p.2).toMeasure A))
    (F : Path u v → ℝ) (hF : Measurable F)
    (hbounded : ∃ C : ℝ, ∀ X, |F X| ≤ C) :
    let test : Path s t → ℝ := fun X => F (restrictPath hsu.le hvt.le X)
    let predicted : Path s t → ℝ := fun X =>
      ∫ Y, F Y ∂(Qseg (X ⟨u, hsu.le, (huv.trans hvt).le⟩)
        (X ⟨v, (hsu.trans huv).le, hvt.le⟩)).toMeasure
    (∀ a b : ℝ, Integrable F (Qseg a b).toMeasure) ∧
      Integrable test Q.toMeasure ∧
      @Measurable _ _ (outsidePathSigma hsu huv hvt) inferInstance predicted ∧
      Integrable predicted Q.toMeasure := by
  obtain ⟨C, hC⟩ := hbounded
  have hnorm : ∀ X, ‖F X‖ ≤ C := fun X => (Real.norm_eq_abs (F X)).trans_le (hC X)
  -- Probability mass one makes every uniformly bounded measurable test integrable.
  have hsegment : ∀ a b, Integrable F (Qseg a b).toMeasure := fun a b =>
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hnorm)
  have htest : Integrable (fun X => F (restrictPath hsu.le hvt.le X)) Q.toMeasure :=
    Integrable.of_bound (hF.comp (measurable_restrictPath hsu.le hvt.le)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun X => hnorm _)
  -- Setwise measurability bundles the endpoint laws as a kernel.
  let κ : Kernel (ℝ × ℝ) (Path u v) :=
    ⟨fun p => (Qseg p.1 p.2).toMeasure,
      Measure.measurable_of_measurable_coe _ hkernel⟩
  have hprediction : Measurable (fun p : ℝ × ℝ => ∫ Y, F Y ∂(Qseg p.1 p.2).toMeasure) :=
    hF.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
  -- The prediction depends only on the two outside-measurable endpoints.
  have houtside := hprediction.comp (measurable_segment_endpoints hsu huv hvt)
  refine ⟨hsegment, htest, houtside, ?_⟩
  refine Integrable.of_bound
    (houtside.mono (outsidePathSigma_le hsu huv hvt) le_rfl).aestronglyMeasurable C ?_
  apply Filter.Eventually.of_forall
  intro X
  simpa using norm_integral_le_of_norm_le_const
    (μ := (Qseg (X ⟨u, hsu.le, (huv.trans hvt).le⟩)
      (X ⟨v, (hsu.trans huv).le, hvt.le⟩)).toMeasure)
    (Filter.Eventually.of_forall hnorm)

/-- In `prop:polyexist(iii)`, conditioning on the outside path gives the
segment's endpoint law, with integrable test and prediction functions. -/
theorem p2pPolymer_condExp_segment_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s y u₀ v₀ t x : ℝ)
      (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t) (Q : PathLaw s t),
      IsP2PPolymer (Z ω) β s y t x (hsu.trans (huv.trans hvt)) Q → ∀ (Qseg : ℝ → ℝ → PathLaw u₀ v₀),
        (∀ a b : ℝ, IsP2PPolymer (Z ω) β u₀ a v₀ b huv (Qseg a b)) →
      ∀ F : Path u₀ v₀ → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        let ambient : MeasurableSpace (Path s t) := inferInstance
        let outside := outsidePathSigma hsu huv hvt
        letI : MeasurableSpace (Path s t) := ambient
        let test : Path s t → ℝ := fun X => F (restrictPath hsu.le hvt.le X)
        let predicted : Path s t → ℝ := fun X =>
          ∫ Y, F Y ∂(Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
            (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure
        outside ≤ ambient ∧ (∀ a b : ℝ, Integrable F (Qseg a b).toMeasure) ∧
        Integrable test Q.toMeasure ∧ @Measurable _ _ outside inferInstance predicted ∧
        condExp outside Q.toMeasure test =ᵐ[Q.toMeasure] predicted := by
  classical
  -- Fix the simultaneous endpoint-pin event before choosing any parameters.
  filter_upwards [isP2PPolymer_pins_ae Ω P W hW Z hZ] with ω hpins
  intro β s y u₀ v₀ t x hsu huv hvt Q hQ Qseg hQseg F hF hbounded
  dsimp only
  have hm := outsidePathSigma_le hsu huv hvt
  -- The supplied segment family is Borel by its finite-dimensional densities.
  have hkernel := measurable_p2pPolymer_endpoint_family (Z ω) β u₀ v₀ huv Qseg hQseg
    (fun a b => hpins β u₀ a v₀ b huv (Qseg a b) (hQseg a b))
  -- Boundedness gives integrability and an outside-measurable prediction.
  obtain ⟨hFi, htest, hpredm, hpredi⟩ :=
    p2p_segment_prediction_measurable hsu huv hvt Q Qseg hkernel F hF hbounded
  let κ : Kernel (Path s t) (Path u₀ v₀) :=
    ⟨fun X => (Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
      (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure,
      (Measure.measurable_of_measurable_coe _ hkernel).comp
        ((measurable_segment_endpoints hsu huv hvt).mono hm le_rfl)⟩
  let : IsMarkovKernel κ := ⟨fun X => by
    change IsProbabilityMeasure (Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
      (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure
    infer_instance⟩
  -- The two outside intervals give one finite-coordinate generating class.
  let time : ↥(Icc s u₀) ⊕ ↥(Icc v₀ t) → ↥(Icc s t) :=
    Sum.elim (fun r => ⟨r.1, r.2.1, r.2.2.trans (huv.trans hvt).le⟩)
      (fun r => ⟨r.1, (hsu.trans huv).le.trans r.2.1, r.2.2⟩)
  let e := fun j (X : Path s t) => X (time j)
  let C : Set (Set (Path s t)) := {E | ∃ (n : ℕ)
    (τ : Fin n → ↥(Icc s u₀) ⊕ ↥(Icc v₀ t)) (B : Set (Fin n → ℝ)),
    MeasurableSet B ∧ E = (fun X => fun i => e (τ i) X) ⁻¹' B}
  have htime (j : ↥(Icc s u₀) ⊕ ↥(Icc v₀ t)) :
      (time j).1 ≤ u₀ ∨ v₀ ≤ (time j).1 := by
    rcases j with r | r
    · exact Or.inl r.2.2
    · exact Or.inr r.2.1
  have houtside : outsidePathSigma hsu huv hvt = ⨆ j, (borel ℝ).comap (e j) := by
    rw [iSup_sum]
    rfl
  have hgen : outsidePathSigma hsu huv hvt = MeasurableSpace.generateFrom C :=
    houtside.trans (iSup_comap_eq_generateFrom_finEval e)
  have hpi : IsPiSystem C := isPiSystem_finEval_preimages e
  have hcylinder (E : Set (Path s t)) (hE : E ∈ C) :
      ∃ (n : ℕ) (τ : Fin n → ↥(Icc s t)) (B : Set (Fin n → ℝ)),
        (∀ i, (τ i).1 ≤ u₀ ∨ v₀ ≤ (τ i).1) ∧ MeasurableSet B ∧
          E = (fun X => fun i => X (τ i)) ⁻¹' B := by
    obtain ⟨n, τ, B, hB, hE⟩ := hE
    exact ⟨n, fun i => time (τ i), B, fun i => htime (τ i), hB, hE⟩
  -- First extend the segment cylinders to every bounded Borel segment test.
  have hbasic (E : Set (Path s t)) (hE : E ∈ C) :
      (∫ X in E, F (restrictPath hsu.le hvt.le X) ∂Q.toMeasure) =
        ∫ X in E, ∫ Y, F Y ∂κ X ∂Q.toMeasure := by
    refine (integral_kernel_eq_of_finEval (Q.toMeasure.restrict E) κ
      (restrictPath hsu.le hvt.le) (measurable_restrictPath hsu.le hvt.le)
      (fun r (Y : Path u₀ v₀) => Y r) ContinuousMap.borel_eq_iSup_comap_eval
      ?_ F hF hbounded).2.2.2
    intro A hA
    obtain ⟨n, τ, B, hB, hA⟩ := hA
    have hFA : ∃ (n : ℕ) (τ : Fin n → ↥(Icc u₀ v₀)) (B : Set (Fin n → ℝ)),
        MeasurableSet B ∧ A.indicator (fun _ => (1 : ℝ)) =
          fun Y => B.indicator (fun _ => (1 : ℝ)) (fun i => Y (τ i)) := by
      refine ⟨n, τ, B, hB, ?_⟩
      rw [hA]
      rfl
    obtain ⟨hi, ht, hp, hEq⟩ :=
      p2p_segment_setIntegral_cylinders (Z ω) β s y u₀ v₀ t x hsu huv hvt
      Q Qseg hQ (hpins β s y t x (hsu.trans (huv.trans hvt)) Q hQ)
      (fun a b => ⟨hQseg a b, hpins β u₀ a v₀ b huv (Qseg a b) (hQseg a b)⟩)
      hkernel (A.indicator (fun _ => (1 : ℝ))) E hFA (hcylinder E hE)
    exact ⟨fun X => hi (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
      (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩), ht.integrableOn, hp.integrableOn, hEq⟩
  -- Then extend the outside cylinders to the full outside σ-algebra.
  have huniv : (univ : Set (Path s t)) ∈ C :=
    ⟨0, Fin.elim0, univ, MeasurableSet.univ, rfl⟩
  have hall := setIntegral_eq_of_generateFrom hm hgen hpi htest hpredi hbasic
    (by simpa only [setIntegral_univ, κ, Kernel.coe_mk] using hbasic univ huniv)
  -- The tested identity and outside measurability identify conditional expectation.
  refine ⟨hm, hFi, htest, hpredm, ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm htest
    (fun E _ _ => hpredi.integrableOn)
    (fun E hE _ => (hall E hE).symm)
    hpredm.stronglyMeasurable.aestronglyMeasurable).symm

end GreensCDRP
