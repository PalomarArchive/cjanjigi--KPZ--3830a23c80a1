module

public import KPZHorizon.SHE.StaticTupleEvolution
public import Mathlib.Probability.IdentDistrib

/-! Continuous realization of invariant SHE density tuples in H `thm:SHE_Buse_unique`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H `ZZf` and the stationarity step of `thm:SHE_Buse_unique`, with KH-E34:
an invariant positive static density tuple has one measurable continuous
realization, and every continuous positive-time Green ratio has its path law. -/
theorem exists_measurable_continuous_initial_tuple_of_invariant_ratio_law
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (β : PathLaws.Queues.PositiveTemperature) (k : ℕ) (lam : Fin k → ℝ)
    (g : Ω → Fin k → ℝ → KPZErgodicity.AppendixC.PositiveReal)
    (hg : ∀ i : Fin k, Measurable (fun p : Ω × ℝ => g p.1 i p.2))
    (hclass : ∀ᵐ ω ∂μ, ∀ i : Fin k,
      g ω i ∈ KPZErgodicity.staticInitialDataClass (lam i))
    (hstat :
      let j : C(ℝ, Fin k → ℝ) → (ℝ → Fin k → ℝ) := fun f x i => f x i
      let σ := MeasurableSpace.map j (borel C(ℝ, Fin k → ℝ))
      ∀ t : ℝ, 0 < t → ∀ U : Ω → C(ℝ, Fin k → ℝ),
        (∀ᵐ ω ∂μ, ∀ (y : ℝ) (i : Fin k),
          ∃ (h₀ : 0 < t) (hᵧ : 0 < t),
            let num := fun x : ℝ => (g ω i x : ℝ) *
              GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t, y), hᵧ⟩
            let den := fun x : ℝ => (g ω i x : ℝ) *
              GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t, 0), h₀⟩
            Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
              U ω y i = (∫ x, num x) / (∫ x, den x)) →
          @IdentDistrib Ω Ω (ℝ → Fin k → ℝ) inferInstance inferInstance σ
            (fun ω => j (U ω)) (fun ω x i => (g ω i x : ℝ)) μ μ) :
    ∃ G : Ω → C(ℝ, Fin k → ℝ), Measurable G ∧
      (∀ᵐ ω ∂μ, ∀ (x : ℝ) (i : Fin k), G ω x i = (g ω i x : ℝ)) ∧
      ∀ t : ℝ, 0 < t → ∀ U : Ω → C(ℝ, Fin k → ℝ),
        (∀ᵐ ω ∂μ, ∀ (y : ℝ) (i : Fin k),
          ∃ (h₀ : 0 < t) (hᵧ : 0 < t),
            let num := fun x : ℝ => (g ω i x : ℝ) *
              GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t, y), hᵧ⟩
            let den := fun x : ℝ => (g ω i x : ℝ) *
              GreensCDRP.sheGreen (Z ω) β.1 ⟨(0, x, t, 0), h₀⟩
            Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
              U ω y i = (∫ x, num x) / (∫ x, den x)) →
          IdentDistrib U G μ μ := by
  classical
  let j : C(ℝ, Fin k → ℝ) → (ℝ → Fin k → ℝ) := fun f x i => f x i
  let : MeasurableSpace (ℝ → Fin k → ℝ) :=
    MeasurableSpace.map j (borel C(ℝ, Fin k → ℝ))
  -- The final sigma algebra makes the injective inclusion a measurable embedding.
  have hinj : Function.Injective j := by
    intro f f' h
    ext x i
    exact congrFun (congrFun h x) i
  have hj : MeasurableEmbedding j := by
    refine ⟨hinj, ?_, ?_⟩
    · intro s hs
      exact hs
    · intro s hs
      change MeasurableSet (j ⁻¹' (j '' s))
      rwa [hinj.preimage_image]
  -- Apply stationarity to the actual common-noise evolution at deterministic time one.
  obtain ⟨V, _, hV⟩ :=
    exists_normalized_she_tuple_of_mem_static_initial_data_class μ W hW Z hZ β k lam g hg hclass
  let one : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hid : IdentDistrib (fun ω => j (V one ω))
      (fun ω x i => (g ω i x : ℝ)) μ μ :=
    hstat 1 zero_lt_one (V one) (hV.mono fun ω hω => hω one)
  -- Equality of pushforwards transfers support on continuous tuples to the initial data.
  have hrange : ∀ᵐ ω ∂μ, (fun x i => (g ω i x : ℝ)) ∈ Set.range j :=
    hid.ae_mem_snd hj.measurableSet_range
      (Filter.Eventually.of_forall fun ω => ⟨V one ω, rfl⟩)
  -- The same law supplies a.e. measurability for the final sigma algebra, so it lifts.
  let F : Ω → C(ℝ, Fin k → ℝ) :=
    fun ω => hj.invFun (fun x i => (g ω i x : ℝ))
  have hFm : AEMeasurable F μ :=
    hj.measurable_invFun.comp_aemeasurable hid.aemeasurable_snd
  let G : Ω → C(ℝ, Fin k → ℝ) := hFm.mk F
  have hFG : F =ᵐ[μ] G := hFm.ae_eq_mk
  -- On one full event the measurable modification includes back to every density value.
  have hinclude : ∀ᵐ ω ∂μ, j (G ω) = fun x i => (g ω i x : ℝ) := by
    filter_upwards [hrange, hFG] with ω hω heq
    obtain ⟨f, hf⟩ := hω
    rw [← heq]
    change j (hj.invFun (fun x i => (g ω i x : ℝ))) = _
    rw [← hf, hj.leftInverse_invFun f]
  refine ⟨G, hFm.measurable_mk, ?_, ?_⟩
  · filter_upwards [hinclude] with ω hω
    intro x i
    exact congrFun (congrFun hω x) i
  · intro t ht U hU
    -- Lift each stationary ratio law through the same measurable inverse.
    have hpath := (hstat t ht U hU).comp hj.measurable_invFun
    have hleft : (hj.invFun ∘ fun ω => j (U ω)) = U :=
      funext fun ω => hj.leftInverse_invFun (U ω)
    change IdentDistrib (hj.invFun ∘ fun ω => j (U ω)) F μ μ at hpath
    rw [hleft] at hpath
    -- The right side is the fixed measurable modification chosen above.
    exact hpath.trans (IdentDistrib.of_ae_eq hFm hFG)

end KPZHorizon

end
