module

public import KPZErgodicity.Main.Evolution.MeasureFlow
public import KPZErgodicity.Main.Evolution.SHECocycleAux
public import KPZErgodicity.CanonicalNoise.WhiteNoiseBase
public import GreensCDRP.Topology.CICM.Basic
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Topology.ContinuousMap.Compact
public import KPZErgodicity.Frozen.Main.SHECocycle.SHECocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocycleAeEq
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-- `phi-def`: the normalized physical evolution has a continuous measurable
cocycle realization on the standing noise base, unique modulo a common null event.
The metric, base, and cocycle are outputs; no physical-solution or continuity
claim is introduced as a premise. -/
-- ERRATUM KE16: fixed-time measurability uses the completed slab interface.
theorem she_cocycle_exists_ae_unique_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) :
    ∃ (B : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle B),
      is_she_cocycle M B D ∧
      ∀ E : SHECocycle B, is_she_cocycle M B E → she_cocycle_ae_eq D E := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  let : PolishSpace AppendixCExtension.State :=
    AppendixCExtension.normalized_profile_polish.1
  -- Construct the prescribed white-noise base from the model's temporal shifts.
  obtain ⟨B, htheta, hslab, hdegenerate⟩ := exists_whiteNoiseBase_of_timeShifts
    M.probability M.noise M.whiteNoise M.noiseShift M.shift_zero M.shift_add
      M.shiftPreserving M.noise_covariance
  -- The normalized Polish slice admits a metric with precisely its existing topology.
  let d : MetricSpace AppendixCExtension.State :=
    TopologicalSpace.metrizableSpaceMetric AppendixCExtension.State
  have hd : d.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace AppendixCExtension.State) := by rfl
  have hreg := AppendixCExtension.physical_solution_regular_ae_provider M
  -- Extend the literal evolution by identity on its exceptional null set.
  let φ : ℝ≥0 → Ω → AppendixCExtension.State → AppendixCExtension.State :=
    fun t ω f => if h : AppendixCExtension.IsRegularSample M ω then
      AppendixCExtension.sols M 0 ⟨t, t.2⟩ ⟨ω, h⟩ f else f
  have hzero : ∀ ω f, φ 0 ω f = f := by
    intro ω f
    dsimp only [φ]
    split_ifs with h
    · exact AppendixCExtension.sols_initial M 0 ⟨ω, h⟩ f
    · rfl
  -- Each fixed-time map is measurable on the completed slab times the state space.
  have hmeas : ∀ t : ℝ≥0, Measurable[(B.slab 0 (t : ℝ)).prod inferInstance]
      (fun z : Ω × AppendixCExtension.State => φ t z.1 z.2) := by
    intro t
    by_cases ht : 0 < t
    · have htR : 0 < (t : ℝ) := by exact_mod_cast ht
      have hbad : MeasurableSet {ω | ¬ AppendixCExtension.IsRegularSample M ω} :=
        measurableSet_of_null (ae_iff.mp hreg)
      have hbadA : MeasurableSet[B.slab 0 (t : ℝ)]
          {ω | ¬ AppendixCExtension.IsRegularSample M ω} :=
        B.slab_null 0 t _ (by exact_mod_cast t.2) hbad (ae_iff.mp hreg)
      have hgoodA : MeasurableSet[B.slab 0 (t : ℝ)] {ω | AppendixCExtension.IsRegularSample M ω} :=
        hbadA.of_compl
      let : MeasurableSpace (Ω × AppendixCExtension.State) :=
        (B.slab 0 (t : ℝ)).prod inferInstance
      let R : Set (Ω × AppendixCExtension.State) :=
        {z | AppendixCExtension.IsRegularSample M z.1}
      have hR : MeasurableSet R := hgoodA.preimage measurable_fst
      have hs : Measurable[AppendixCExtension.sampleProductField M
          ((B.slab 0 (t : ℝ)).prod inferInstance)]
          (fun z : AppendixCExtension.Sample M × AppendixCExtension.State =>
            AppendixCExtension.sols M 0 ⟨t, t.2⟩ z.1 z.2) := by
        have hS := congrArg (fun m : MeasurableSpace Ω =>
          m.prod (inferInstance : MeasurableSpace AppendixCExtension.State))
          (hslab 0 t (by exact_mod_cast htR))
        have hSP := congrArg (AppendixCExtension.sampleProductField M) hS
        exact (AppendixCExtension.middle_slab_sols_measurable M 0 t ht).mono hSP.ge le_rfl
      have hp : Measurable[_, AppendixCExtension.sampleProductField M
          ((B.slab 0 (t : ℝ)).prod inferInstance)]
          (fun z : R => ((⟨z.1.1, z.2⟩ : AppendixCExtension.Sample M), z.1.2)) := by
        rw [measurable_iff_comap_le, AppendixCExtension.sampleProductField,
          MeasurableSpace.comap_comp]
        exact measurable_subtype_coe.comap_le
      have hinside := hs.comp hp
      have houtside : Measurable (fun z : (Rᶜ : Set (Ω × AppendixCExtension.State)) => z.1.2) :=
        measurable_subtype_coe.snd
      exact hinside.dite houtside hR
    · have hz : t = 0 := le_antisymm (le_of_not_gt ht) (bot_le : 0 ≤ t)
      subst t
      have heq : (fun z : Ω × AppendixCExtension.State => φ 0 z.1 z.2) =
          (fun z => z.2) := funext (fun z => hzero z.1 z.2)
      rw [heq]
      exact measurable_snd
  -- Companion joint continuity survives normalization on one common event.
  have hcont : ∀ᵐ ω ∂M.probability, Continuous
      (fun p : ℝ≥0 × AppendixCExtension.State => φ p.1 ω p.2) := by
    filter_upwards [hreg, AppendixCExtension.continuous_sols_time_state_ae M]
      with ω hω hc
    have heq : (fun p : ℝ≥0 × AppendixCExtension.State => φ p.1 ω p.2) =
        (fun p => AppendixCExtension.sols M 0 ⟨p.1, p.1.2⟩ ⟨ω, hω⟩ p.2) := by
      funext p
      exact dite_eq_left hω
    rw [heq]
    exact hc hω
  -- CK8 and fixed-shift covariance give the cocycle identity on regular samples.
  have hcoc : ∀ s t : ℝ≥0, ∀ᵐ ω ∂M.probability, ∀ f,
      φ (s + t) ω f = φ t (B.theta (s : ℝ) ω) (φ s ω f) := by
    intro s t
    have hshift := (M.shiftPreserving (s : ℝ)).quasiMeasurePreserving.ae hreg
    filter_upwards [hreg, hshift, AppendixCExtension.sols_shift_cocycle_ae M s t]
      with ω hω hω' hc
    intro f
    rw [htheta]
    simp only [φ, dite_eq_left hω, dite_eq_left hω']
    exact hc hω hω' f
  let D : SHECocycle B := ⟨d, {
    phi := φ
    phi_measurable := hmeas
    phi_continuous := by simpa only [hd] using hcont
    phi_zero := hzero
    cocycle := hcoc }⟩
  -- Positive finite physical integrals characterize the constructed realization.
  have hphysical : is_she_cocycle M B D := by
    refine ⟨hd, htheta, hslab, hdegenerate, ?_⟩
    filter_upwards [hreg, AppendixCExtension.physical_solution_integral_ae_provider M]
      with ω hω hint
    intro t ht f
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    have hvalue (x : ℝ) : GreensCDRP.she_solution_value (M.green ω) 1 0 t x ht f.1.1
        (AppendixCExtension.physicalSolution M 0 ⟨t, t.2⟩ ω f.1 x).toReal := by
      have hi := hint 0 f.1 t ht x
      simp only [AppendixCExtension.physicalSolution, dite_eq_left htR,
        AppendixCExtension.density] at hi ⊢
      have hidata : GreensCDRP.she_initial_data f.1.1 :=
        ⟨f.1.2.1.measurable.aemeasurable, f.1.2.2.1,
          fun _ ha => GreensCDRP.integrable_cicm f.1 ha⟩
      refine ⟨hidata, ?_, ?_, hi.1, ?_, ?_, hi.2.2.2⟩
      · exact hi.2.1
      · exact hi.2.2.1
      · exact ENNReal.toReal_pos hi.2.1.ne' hi.2.2.1.ne
      · rfl
    refine ⟨_, hvalue 0, fun x => ⟨_, hvalue x, ?_⟩⟩
    change (φ t ω f).1.1 x = _
    rw [show φ t ω f = AppendixCExtension.sols M 0 ⟨t, t.2⟩ ⟨ω, hω⟩ f
      from dite_eq_left hω]
    rfl
  refine ⟨B, D, hphysical, ?_⟩
  intro E hE
  -- A common event gives both physical formulas; their guarded values are unique.
  filter_upwards [hphysical.2.2.2.2, hE.2.2.2.2] with ω hD hEω
  intro t f
  by_cases ht : 0 < t
  · obtain ⟨dD, hdD, hnD⟩ := hD t ht f
    obtain ⟨dE, hdE, hnE⟩ := hEω t ht f
    have hden : dD = dE := hdD.2.2.2.2.2.1.trans hdE.2.2.2.2.2.1.symm
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨nD, hnD', hxD⟩ := hnD x
    obtain ⟨nE, hnE', hxE⟩ := hnE x
    have hnum : nD = nE := hnD'.2.2.2.2.2.1.trans hnE'.2.2.2.2.2.1.symm
    exact hxD.trans ((congrArg₂ (fun n d : ℝ => n / d) hnum hden).trans hxE.symm)
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht) (bot_le : 0 ≤ t)
    subst t
    exact (hzero ω f).trans
      (@AppendixE.Cocycle.phi_zero Ω AppendixCExtension.State _ E.1 _
        M.probability B E.2 ω f).symm

end KPZErgodicity

end
