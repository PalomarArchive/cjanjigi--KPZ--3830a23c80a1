module

public import KPZErgodicity.AppendixC.TransitionKernels
public import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.General.Ergodic.ContinuousKernelAverages

/-! Stationary SHE kernels, two-time laws and restart marginals for `dz-erg104`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter ErgodicTheory
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `dz-erg104`: the invariant initial law is invariant for the homogeneous kernel. -/
theorem extension_kernel_bind (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (K : ℝ≥0 → Kernel State State)
    (hK : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (t : ℝ≥0) : P.bind (K t) = P := by
  let := (sample_probability_provider M).2.1
  have hm := ((readouts_measurable_provider M).1 0).2 ⟨(t : ℝ), t.2⟩
  ext A hA
  -- Integrate the noise-section laws against the independent initial state.
  rw [Measure.bind_apply hA (K t).aemeasurable]
  have hp := congrArg (fun ν : Measure State => ν A) (hP (t : ℝ) t.2)
  rw [Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA)] at hp
  calc
    (∫⁻ f, K t f A ∂P) =
        ∫⁻ f, sampleProbability M
          ((fun ω : Sample M => sols M 0 ⟨(t : ℝ), t.2⟩ ω f) ⁻¹' A) ∂P := by
      apply lintegral_congr
      intro f
      rw [hK]
      exact Measure.map_apply hm.of_uncurry_right hA
    _ = P A := hp

/-- `dz-erg104`: the homogeneous SHE kernel satisfies the stationary kernel API,
including the integrability of its set probabilities. -/
theorem extension_markov_semigroup (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P) :
    ∃ K : ℝ≥0 → Kernel State State,
      (∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) ∧
      ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K := by
  obtain ⟨K, hmark, hm, hread, _, hzero, hcomp, hcont⟩ := exists_she_markov_semigroup M
  refine ⟨K, hread, hmark, hm, hzero, hcomp, ?_, hcont⟩
  intro t A hA
  let := hmark t
  -- Set probabilities are bounded measurable real functions under the initial law.
  have hmeas := ((K t).measurable_coe hA).ennreal_toReal
  have hi : Integrable (fun f => (K t f).real A) P :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (Eventually.of_forall (fun f => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one))⟩
  -- The invariant mixture identifies the integral of those probabilities.
  have heq := integral_toReal ((K t).measurable_coe hA).aemeasurable
    (ae_of_all P (fun f => measure_lt_top (K t f) A))
  rw [← Measure.bind_apply hA (K t).aemeasurable,
    extension_kernel_bind M P hP K hread t] at heq
  exact ⟨hi, heq⟩

/-- `dz-erg104`: the independently initialized forward evolution has the
two-time distribution prescribed by its transition kernel. -/
theorem extension_forward_pair (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (K : ℝ≥0 → Kernel State State)
    (hK : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (t : ℝ≥0) :
    Measure.map (fun x : Set.Ici (0 : ℝ) → State =>
      (x ⟨0, le_rfl⟩, x ⟨(t : ℝ), t.2⟩)) (forwardStateLaw M P) = P ⊗ₘ K t := by
  let := (sample_probability_provider M).2.1
  let : IsMarkovKernel (K t) := ⟨fun f => by
    rw [hK]
    exact sheKernel_probability M 0 _ f⟩
  have hsol := ((readouts_measurable_provider M).1 0).2
  have hpath : Measurable (fun z : Sample M × State => fun s : Set.Ici (0 : ℝ) =>
      sols M 0 s z.1 z.2) := Measurable.of_eval hsol
  have heval : Measurable (fun x : Set.Ici (0 : ℝ) → State =>
      (x ⟨0, le_rfl⟩, x ⟨(t : ℝ), t.2⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  -- Resolve the initial evaluation before integrating the fresh noise.
  rw [forwardStateLaw, Measure.map_map heval hpath]
  have hpair : (fun z : Sample M × State =>
      (sols M 0 ⟨0, le_rfl⟩ z.1 z.2, sols M 0 ⟨(t : ℝ), t.2⟩ z.1 z.2)) =
      (fun z : Sample M × State => (z.2, sols M 0 ⟨(t : ℝ), t.2⟩ z.1 z.2)) := by
    funext z
    rw [sols_initial]
  change Measure.map (fun z : Sample M × State =>
    (sols M 0 ⟨0, le_rfl⟩ z.1 z.2, sols M 0 ⟨(t : ℝ), t.2⟩ z.1 z.2)) _ = _
  rw [hpair]
  have hm := measurable_snd.prodMk (hsol ⟨(t : ℝ), t.2⟩)
  -- Fubini identifies each section with the kernel's law.
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA),
    Measure.compProd_apply hA]
  apply lintegral_congr
  intro f
  rw [hK]
  exact (Measure.map_apply (hsol _).of_uncurry_right
    (measurable_prodMk_left hA)).symm

/-- `dz-erg104`: the installed initial-law ergodicity supplies the stationary
ergodic state-path input of the kernel mean theorem. -/
theorem extension_ergodic_state_path (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_ergodic_initial M P)
    (K : ℝ≥0 → Kernel State State)
    (hK : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f) :
    ∃ R : Measure (ℝ → State),
      ErgodicTheory.IsErgodicStationaryPathLaw (⟨P, inferInstance⟩ : ProbabilityMeasure State) K R := by
  obtain ⟨R, hprob, hstat, hfwd, herg⟩ := hP.2
  let := hprob
  let π : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun x t => x t
  have hπ : Measurable π := Measurable.of_eval (fun _ => measurable_pi_apply _)
  -- The future restriction identifies every stationary two-time law.
  have hpairs (t : ℝ≥0) :
      R.map (fun x => (x 0, x (t : ℝ))) = P ⊗ₘ K t := by
    have heval : Measurable (fun x : Set.Ici (0 : ℝ) → State =>
        (x ⟨0, le_rfl⟩, x ⟨(t : ℝ), t.2⟩)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have heq := congrArg (Measure.map
      (fun x : Set.Ici (0 : ℝ) → State =>
        (x ⟨0, le_rfl⟩, x ⟨(t : ℝ), t.2⟩))) hfwd
    rw [Measure.map_map heval hπ, extension_forward_pair M P K hK t] at heq
    exact heq
  -- The first marginal of the two-time law is the invariant initial law.
  have hinit : R.map (fun x => x 0) = P := by
    let : IsMarkovKernel (K 0) := ⟨fun f => by
      rw [hK]
      exact sheKernel_probability M 0 _ f⟩
    have hm : Measurable (fun x : ℝ → State => (x 0, x ((0 : ℝ≥0) : ℝ))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    calc
      R.map (fun x => x 0) =
          (R.map (fun x => (x 0, x ((0 : ℝ≥0) : ℝ)))).map Prod.fst :=
        (Measure.map_map measurable_fst hm).symm
      _ = (P ⊗ₘ K 0).map Prod.fst := congrArg (Measure.map Prod.fst) (hpairs 0)
      _ = P := Measure.fst_compProd P (K 0)
  refine ⟨R, hprob, hstat, hinit, hpairs, ?_⟩
  -- Both ergodicity definitions retain a separate null set for each real shift.
  intro A hA hInv
  apply herg A hA
  intro u
  filter_upwards [hInv u] with x hx
  exact iff_of_eq hx

/-- `aux78`: under an invariant initial law, the restart state at T has law P. -/
theorem extension_restart_preserving (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (S T : ℝ) (hST : S ≤ T) :
    MeasurePreserving (fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2)
      ((sampleProbability M).prod P) P := by
  exact ⟨((readouts_measurable_provider M).1 S).2 ⟨T, hST⟩,
    stationary_state_marginal M P hP S T hST⟩

end KPZErgodicity.AppendixCExtension
