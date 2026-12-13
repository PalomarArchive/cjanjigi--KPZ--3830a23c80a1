module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsInvariantInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftInvariant
public import KPZErgodicity.AppendixC.CompatibleWindows
import PathLaws.Extension.Provider.KolmogorovExtension
import Mathlib
import KPZErgodicity.AppendixC.TransitionKernels
import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.SigmaBasic
import PathLaws.Independence.Join

/-! Stationary marginals, consistent future windows and the unique extension in `pr:bfP3(a)`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private def windowCoordinates (F : Finset ℕ) :
    GammaS (-((F.sup id : ℕ) : ℝ)) → ∀ i : F, GammaS (-((i : ℕ) : ℝ)) :=
  fun p i => restrictST (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := id) i.2))) p

private theorem windowCoordinates_measurable (F : Finset ℕ) :
    Measurable (windowCoordinates F) :=
  Measurable.of_eval fun _ => (continuous_restrictST _ _ _).measurable

/-- `pr:bfP3(a)`: consistent future-window probabilities have a unique global
probability law, by countable projective extension and compatible-window gluing. -/
theorem exists_unique_future_window_law
    (L : ∀ S : ℝ, Measure (GammaS S))
    (hprob : ∀ S, IsProbabilityMeasure (L S))
    (hcons : ∀ S T : ℝ, ∀ h : S ≤ T, Measure.map (restrictST h) (L S) = L T) :
    ∃! Q : Measure Gamma, IsProbabilityMeasure Q ∧
      ∀ S : ℝ, Measure.map (restrictS S) Q = L S := by
  classical
  let : PolishSpace Gamma := polishSpace_gamma
  let (S : ℝ) : PolishSpace (GammaS S) := polishSpace_gammaS S
  let (S : ℝ) : IsProbabilityMeasure (L S) := hprob S
  let P : ∀ F : Finset ℕ, Measure (∀ i : F, GammaS (-((i : ℕ) : ℝ))) :=
    fun F => Measure.map (windowCoordinates F) (L (-((F.sup id : ℕ) : ℝ)))
  have hPprob (F : Finset ℕ) : IsProbabilityMeasure (P F) :=
    by dsimp [P]; infer_instance
  let (F : Finset ℕ) : IsProbabilityMeasure (P F) := hPprob F
  -- Finite collections are obtained by restriction from their largest window.
  have hP : IsProjectiveMeasureFamily (α := fun n : ℕ => GammaS (-(n : ℝ))) P := by
    intro I J hJI
    have hsup : J.sup id ≤ I.sup id := Finset.sup_mono hJI
    have hle : -((I.sup id : ℕ) : ℝ) ≤ -((J.sup id : ℕ) : ℝ) := neg_le_neg (Nat.cast_le.mpr hsup)
    change Measure.map (windowCoordinates J) (L _) =
      Measure.map (Finset.restrict₂ (π := fun n : ℕ => GammaS (-(n : ℝ))) hJI) (Measure.map (windowCoordinates I) (L _))
    rw [← hcons _ _ hle, Measure.map_map (windowCoordinates_measurable J)
      (continuous_restrictST _ _ hle).measurable,
      Measure.map_map (show Measurable (Finset.restrict₂
        (π := fun n : ℕ => GammaS (-(n : ℝ))) hJI) from
          .of_eval fun _ => measurable_pi_apply _) (windowCoordinates_measurable I)]
    rfl
  obtain ⟨μ, ⟨hμprob, hμ⟩, _⟩ :=
    PathLaws.existsUnique_projective_limit_probability_measure_provider ℕ (fun n => GammaS (-(n : ℝ))) P hP
  let : IsProbabilityMeasure μ := hμprob
  -- Adjacent compatibility holds on one countable intersection of full sets.
  have hcompat : ∀ᵐ p ∂μ, ∀ n, restrictST
      (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
      (p (n + 1)) = p n := by
    apply ae_all_iff.mpr
    intro n
    let F : Finset ℕ := {n, n + 1}
    have hn : n ∈ F := by simp only [F, Finset.mem_insert, Finset.mem_singleton, true_or]
    have hn' : n + 1 ∈ F := by simp only [F, Finset.mem_insert, Finset.mem_singleton, or_true]
    let E : Set (∀ i : F, GammaS (-((i : ℕ) : ℝ))) :=
      {p | restrictST (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
        (p ⟨n + 1, hn'⟩) = p ⟨n, hn⟩}
    have hE : MeasurableSet E :=
      (isClosed_eq
        ((continuous_restrictST (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)) _).comp
          (continuous_apply (⟨n + 1, hn'⟩ : F)))
        (continuous_apply (⟨n, hn⟩ : F))).measurableSet
    have hfull : ∀ᵐ p ∂P F, p ∈ E := by
      apply (ae_map_iff (windowCoordinates_measurable F).aemeasurable hE).mpr
      exact ae_of_all _ fun p => rfl
    rw [← hμ F] at hfull
    exact (ae_map_iff (by fun_prop) hE).mp hfull
  obtain ⟨e, he⟩ := compatible_windows_homeomorph
  let C : Set (∀ n : ℕ, GammaS (-(n : ℝ))) :=
    {p | ∀ n, restrictST
      (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
      (p (n + 1)) = p n}
  have hC : MeasurableSet C := compatible_isClosed.measurableSet
  let ν : Measure CompatibleWindows := Measure.comap Subtype.val μ
  have hν : Measure.map (Subtype.val : CompatibleWindows → _) ν = μ := by
    exact ((MeasurableEmbedding.subtype_coe hC).map_comap μ).trans
      (Measure.restrict_eq_self_of_ae_mem (by
        filter_upwards [hcompat] with p hp
        exact ⟨⟨p, hp⟩, rfl⟩))
  have hνprob : IsProbabilityMeasure ν :=
    (MeasurableEmbedding.subtype_coe hC).isProbabilityMeasure_comap (by
      filter_upwards [hcompat] with p hp
      exact ⟨⟨p, hp⟩, rfl⟩)
  let : IsProbabilityMeasure ν := hνprob
  let Q := Measure.map e.symm ν
  have hQprob : IsProbabilityMeasure Q :=
    by dsimp [Q]; infer_instance
  let R : Gamma → ∀ n : ℕ, GammaS (-(n : ℝ)) :=
    fun p n => restrictS (-(n : ℝ)) p
  have hR : Measurable R := Measurable.of_eval fun n =>
    (continuous_restrictS _).measurable
  have hRQ : Measure.map R Q = μ := by
    rw [Measure.map_map hR e.symm.measurable]
    have heq : R ∘ e.symm = (Subtype.val : CompatibleWindows → _) := by
      funext p n
      change restrictS (-(n : ℝ)) (e.symm p) = p.1 n
      rw [← he (e.symm p) n, e.apply_symm_apply]
    rw [heq, hν]
  -- The finite projective marginals determine the global law uniquely.
  have hlim (Q' : Measure Gamma)
      (hQ' : ∀ S, Measure.map (restrictS S) Q' = L S) :
      IsProjectiveLimit (α := fun n : ℕ => GammaS (-(n : ℝ))) (Measure.map R Q') P := by
    intro F
    rw [Measure.map_map (by fun_prop) hR]
    change Measure.map (F.restrict ∘ R) Q' = P F
    rw [show F.restrict ∘ R = windowCoordinates F ∘ restrictS (-((F.sup id : ℕ) : ℝ)) by rfl,
      ← Measure.map_map (windowCoordinates_measurable F)
        (continuous_restrictS _).measurable, hQ']
  have hQwindow (n : ℕ) : Measure.map (restrictS (-(n : ℝ))) Q = L (-(n : ℝ)) := by
    have hm := hμ ({n} : Finset ℕ)
    have heval : Measurable (fun p : ∀ i : ({n} : Finset ℕ), GammaS (-((i : ℕ) : ℝ)) =>
        p ⟨n, by simp⟩) := measurable_pi_apply _
    have hm' := congrArg (Measure.map (fun p : ∀ i : ({n} : Finset ℕ),
      GammaS (-((i : ℕ) : ℝ)) => p ⟨n, by simp⟩)) hm
    rw [Measure.map_map heval (by fun_prop)] at hm'
    change Measure.map (fun p => p n) μ = _ at hm'
    rw [← hRQ, Measure.map_map (measurable_pi_apply n) hR] at hm'
    change Measure.map (restrictS (-(n : ℝ))) Q = _ at hm'
    rw [hm']
    change Measure.map _ (Measure.map (windowCoordinates {n}) (L _)) = _
    rw [Measure.map_map heval (windowCoordinates_measurable _)]
    exact hcons _ _ (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := id) (by simp : n ∈ ({n} : Finset ℕ)))))
  have hQall (S : ℝ) : Measure.map (restrictS S) Q = L S := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-S)
    have hle : -(n : ℝ) ≤ S := by linarith
    rw [← hcons _ _ hle, ← hQwindow n,
      Measure.map_map (continuous_restrictST _ _ _).measurable
        (continuous_restrictS _).measurable]
    rfl
  refine ⟨Q, ⟨hQprob, hQall⟩, ?_⟩
  intro Q' hQ'
  have hmap : Measure.map R Q' = Measure.map R Q :=
    (hlim Q' hQ'.2).unique (hlim Q hQall)
  exact ((continuous_pi fun n => continuous_restrictS _).measurableEmbedding
    (show Function.Injective R from fun p q h =>
      compatibleRestriction_injective (Subtype.ext h))).map_injective hmap

private theorem early_field_le (M : SHEModel Ω) (T : ℝ) :
    sampleProductField M (earlyField M T) ≤ (inferInstance : MeasurableSpace (Sample M × State)) :=
  sampleProductField_le M _ (sup_le ((MeasurableSpace.comap_mono
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
      measurable_fst.comap_le) measurable_snd.comap_le)

private theorem future_field_le (M : SHEModel Ω) (T : ℝ) :
    sampleProductField M (futureField M T) ≤ (inferInstance : MeasurableSpace (Sample M × State)) :=
  sampleProductField_le M _ ((MeasurableSpace.comap_mono
    (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
      measurable_fst.comap_le)

private theorem future_joint_measurable (M : SHEModel Ω) (T : ℝ) :
    Measurable[(sampleProductField M (futureField M T)).prod inferInstance]
      (fun q : (Sample M × State) × State => jointS M T (q.1.1, q.2)) := by
  let r : Sample M → ShiftedSample M 0 :=
    fun ω => ⟨ω.1, (M.shift_zero ω.1).symm ▸ ω.2⟩
  have hp : Measurable[(sampleProductField M (futureField M T)).prod inferInstance,
      MeasurableSpace.comap
        (fun z : ShiftedSample M 0 × State => (z.1.1, z.2))
        ((GreensCDRP.noiseSigma M.probability M.noise
          (T + 0) ⊤ (EReal.coe_lt_top (T + 0))).prod inferInstance)]
      (fun q : (Sample M × State) × State => (r q.1.1, q.2)) := by
    apply Measurable.of_comap_le
    simp only [sampleProductField, futureField, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, MeasurableSpace.prod, add_zero]
    exact le_rfl
  have heq (ω : Sample M) : shiftSample M 0 (r ω) = ω :=
    Subtype.ext (M.shift_zero ω.1)
  simpa only [Function.comp_def, heq] using (fresh_joint_slab_measurable M T 0).comp hp

/-- `pr:bfP3(a)`: homogeneity transports an invariant initial law to every
starting time and every later state marginal. -/
theorem stationary_state_marginal (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (S T : ℝ) (hST : S ≤ T) :
    Measure.map (fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2)
      ((sampleProbability M).prod P) = P := by
  let := (sample_probability_provider M).2.1
  have hsol := ((readouts_measurable_provider M).1 S).2 ⟨T, hST⟩
  have hsol0 := ((readouts_measurable_provider M).1 0).2 ⟨T - S, sub_nonneg.mpr hST⟩
  have hker (f : State) : sheKernel M S ⟨T, hST⟩ f =
      sheKernel M 0 ⟨T - S, sub_nonneg.mpr hST⟩ f := by
    have hh := sheKernel_time_homogeneous M S ⟨T - S, sub_nonneg.mpr hST⟩ f
    change sheKernel M S ⟨S + (T - S), _⟩ f =
      sheKernel M 0 ⟨T - S, _⟩ f at hh
    have ht : (⟨S + (T - S), le_add_of_nonneg_right (sub_nonneg.mpr hST)⟩ : Set.Ici S) =
        ⟨T, hST⟩ := Subtype.ext (by ring)
    rw [ht] at hh
    exact hh
  suffices heq : Measure.map (fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2)
      ((sampleProbability M).prod P) =
      Measure.map (fun z : Sample M × State => sols M 0 ⟨T - S, sub_nonneg.mpr hST⟩ z.1 z.2)
        ((sampleProbability M).prod P) from
    heq.trans (hP (T - S) (sub_nonneg.mpr hST))
  ext C hC
  rw [Measure.map_apply hsol hC, Measure.map_apply hsol0 hC,
    Measure.prod_apply_symm (hsol hC), Measure.prod_apply_symm (hsol0 hC)]
  apply lintegral_congr
  intro f
  exact (Measure.map_apply hsol.of_uncurry_right hC).symm.trans
    ((congrArg (fun ν : Measure State => ν C) (hker f)).trans
      (Measure.map_apply hsol0.of_uncurry_right hC))

private theorem stationary_future_readout_law (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (T : ℝ) (Z : Sample M × State → State)
    (hZ : Measurable[sampleProductField M (earlyField M T)] Z)
    (hlaw : Measure.map Z ((sampleProbability M).prod P) = P) :
    Measure.map (fun z : Sample M × State => jointS M T (z.1, Z z))
      ((sampleProbability M).prod P) = pS M P T := by
  let := (sample_probability_provider M).2.1
  let μ := (sampleProbability M).prod P
  have hZm : Measurable Z := hZ.mono (early_field_le M T) le_rfl
  have hJ := ((readouts_measurable_provider M).1 T).1
  let : IsProbabilityMeasure (pS M P T) := by unfold pS; infer_instance
  have hdiag : Measurable (fun z : Sample M × State => jointS M T (z.1, Z z)) :=
    hJ.comp (measurable_fst.prodMk hZm)
  apply Measure.ext
  intro C hC
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (Measure.map _ μ).real C = (Measure.map (jointS M T) μ).real C
  rw [(PathLaws.readout_law_real μ _ hdiag C hC).2,
    (PathLaws.readout_law_real μ _ hJ C hC).2]
  let H := fun q : (Sample M × State) × State => C.indicator (fun _ => (1 : ℝ))
    (jointS M T (q.1.1, q.2))
  have hH : Measurable[(sampleProductField M (futureField M T)).prod inferInstance] H :=
    (measurable_const.indicator hC).comp (future_joint_measurable M T)
  have hb : ∃ D : ℝ, ∀ q, |H q| ≤ D := by
    refine ⟨1, fun q => ?_⟩
    by_cases hq : jointS M T (q.1.1, q.2) ∈ C
    · simp only [H, indicator_of_mem hq, abs_one, le_refl]
    · simp only [H, indicator_of_notMem hq, abs_zero, zero_le_one]
  obtain ⟨_, _, _, heq⟩ := PathLaws.integral_independent_readout μ
    (sampleProductField M (earlyField M T)) (sampleProductField M (futureField M T))
    (early_field_le M T) (future_field_le M T) (sample_early_future_indep M P T) Z hZ H hH hb
  rw [hlaw] at heq
  change (∫ z, H (z, Z z) ∂μ) = _
  rw [heq]
  have hinner (g : State) : (∫ z, H (z, g) ∂μ) =
      ∫ ω, C.indicator (fun _ => (1 : ℝ)) (jointS M T (ω, g)) ∂sampleProbability M := by
    change (∫ z : Sample M × State,
      C.indicator (fun _ => (1 : ℝ)) (jointS M T (z.1, g)) ∂(sampleProbability M).prod P) = _
    rw [integral_fun_fst (μ := sampleProbability M) (ν := P)
      (fun ω : Sample M => C.indicator (fun _ => (1 : ℝ)) (jointS M T (ω, g))),
      probReal_univ, one_smul]
  simp_rw [hinner]
  have hi : Integrable (fun z : Sample M × State =>
      C.indicator (fun _ => (1 : ℝ)) (jointS M T z)) μ :=
    (PathLaws.readout_law_real μ _ hJ C hC).1
  exact (integral_prod_symm _ hi).symm

/-- `pr:bfP3(a)`: restart and the independent future give projection consistency. -/
theorem future_window_consistency (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (S T : ℝ) (hST : S < T) :
    Measure.map (restrictST hST.le) (pS M P S) = pS M P T := by
  let := (sample_probability_provider M).2.1
  let Z := fun z : Sample M × State => sols M S ⟨T, hST.le⟩ z.1 z.2
  have hZ : Measurable[sampleProductField M (earlyField M T)] Z := by
    apply Measurable.of_comap_le
    exact (le_iSup_of_le (⟨⟨T, hST.le⟩, le_rfl⟩ : {t : Set.Ici S // (t : ℝ) ≤ T})
      le_rfl).trans (le_sup_right.trans (history_le_sample_earlyField M S T))
  have hr : ∀ᵐ ω ∂sampleProbability M, ∀ f : State,
      restrictST hST.le (jointS M S (ω, f)) = jointS M T
        (ω, sols M S ⟨T, hST.le⟩ ω f) := by
    have hp : MeasurePreserving (Subtype.val : Sample M → Ω)
        (sampleProbability M) M.probability :=
      ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩
    filter_upwards [hp.quasiMeasurePreserving.ae (restart_provider M S T hST)] with ω hω
    obtain ⟨h, hh⟩ := hω
    intro f
    exact Prod.ext rfl (hh f)
  change Measure.map (restrictST hST.le) (Measure.map (jointS M S) _) = _
  rw [Measure.map_map (continuous_restrictST _ _ _).measurable
    ((readouts_measurable_provider M).1 S).1]
  rw [Measure.map_congr (show (restrictST hST.le ∘ jointS M S) =ᵐ[(sampleProbability M).prod P]
      (fun z => jointS M T (z.1, Z z)) from by
    filter_upwards [(measurePreserving_fst (μ := sampleProbability M) (ν := P)).quasiMeasurePreserving.ae hr]
      with z hz
    exact hz z.2)]
  exact stationary_future_readout_law M P T Z hZ (stationary_state_marginal M P hP S T hST.le)

private def reindexWindow (S u : ℝ) (p : GammaS (S + u)) : GammaS S :=
  (p.1.comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      (add_le_add_iff_right u).mpr q.2.1, by dsimp; linarith [q.2.2]⟩, by fun_prop⟩,
   p.2.comp ⟨fun q => ⟨(q.1.1 + u, q.1.2.1, q.1.2.2.1 + u, q.1.2.2.2),
      (add_le_add_iff_right u).mpr q.2.1, (add_le_add_iff_right u).mpr q.2.2⟩, by fun_prop⟩)

private theorem reindexWindow_continuous (S u : ℝ) : Continuous (reindexWindow S u) :=
  ((ContinuousMap.continuous_precomp _).comp continuous_fst).prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)

private theorem reindex_joint_covariance (M : SHEModel Ω) (S u : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω)
      (h' : IsRegularSample M (M.noiseShift u ω)) (f : State),
      reindexWindow S u (jointS M (S + u) (⟨ω, h⟩, f)) =
        jointS M S (⟨M.noiseShift u ω, h'⟩, f) := by
  filter_upwards [green_shift_covariance_provider M u,
    physical_solution_shift_covariance M u] with ω hcov hsolution
  intro h h' f
  -- Fixed-shift covariance identifies the two positive finite physical integrals.
  have hphys (t : Set.Ici S) (x : ℝ) := hsolution S t f.1 x
  apply Prod.ext
  · ext q
    exact (hcov q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2).symm
  · ext q
    change Real.log (physicalSolution M (S + u) _ ω f.1 _).toReal -
      Real.log (physicalSolution M (S + u) _ ω f.1 _).toReal =
      Real.log (physicalSolution M S _ (M.noiseShift u ω) f.1 _).toReal -
      Real.log (physicalSolution M S _ (M.noiseShift u ω) f.1 _).toReal
    rw [hphys, hphys]
    rfl

private theorem reindex_window_law (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (S u : ℝ) :
    Measure.map (reindexWindow S u) (pS M P (S + u)) = pS M P S := by
  let := (sample_probability_provider M).2.1
  let := (sample_probability_provider M).2.2.2 u |>.2.1
  have hJ := ((readouts_measurable_provider M).1 (S + u)).1
  have hJ0 := ((readouts_measurable_provider M).1 S).1
  have hR := (reindexWindow_continuous S u).measurable
  have hsection (f : State) :
      Measure.map (fun ω : Sample M => reindexWindow S u (jointS M (S + u) (ω, f)))
        (sampleProbability M) =
      Measure.map (fun ω : Sample M => jointS M S (ω, f)) (sampleProbability M) := by
    obtain ⟨hp, _, hpm, hshift⟩ := sample_probability_provider M
    obtain ⟨hq, _, hqm⟩ := hshift u
    let F := fun ω : Sample M => reindexWindow S u (jointS M (S + u) (ω, f))
    let G := fun ω : ShiftedSample M u => jointS M S (shiftSample M u ω, f)
    have hF : Measurable F := hR.comp (hJ.comp measurable_prodMk_right)
    have hg : Measurable (fun ω : Sample M => jointS M S (ω, f)) := (hJ0.comp measurable_prodMk_right)
    have hG : Measurable G := hg.comp (shiftSample_measurePreserving M u).measurable
    have hreg := physical_solution_regular_ae_provider M
    have hreg' := (M.shiftPreserving u).quasiMeasurePreserving.ae hreg
    have heq : Measure.map F (sampleProbability M) =
        Measure.map G (shiftedProbability M u) := by
      apply PathLaws.subtype_readout_law_eq M.probability _ _ hp hq _ _ hpm hqm F G hF hG hreg hreg'
      filter_upwards [reindex_joint_covariance M S u] with ω hω
      intro h h'
      exact hω h h' f
    rw [heq]
    change Measure.map ((fun ω : Sample M => jointS M S (ω, f)) ∘ shiftSample M u)
      (shiftedProbability M u) = _
    rw [← Measure.map_map hg (shiftSample_measurePreserving M u).measurable,
      (shiftSample_measurePreserving M u).map_eq]
  -- Mix the section laws against the same independently sampled initial state.
  change Measure.map (reindexWindow S u) (Measure.map (jointS M (S + u)) _) = _
  rw [Measure.map_map hR hJ]
  change Measure.map _ _ = Measure.map (jointS M S) _
  ext C hC
  rw [Measure.map_apply (hR.comp hJ) hC, Measure.map_apply hJ0 hC,
    Measure.prod_apply_symm ((hR.comp hJ) hC), Measure.prod_apply_symm (hJ0 hC)]
  apply lintegral_congr
  intro f
  exact (Measure.map_apply (hR.comp (hJ.comp measurable_prodMk_right)) hC).symm.trans
    ((congrArg (fun ν : Measure (GammaS S) => ν C) (hsection f)).trans
      (Measure.map_apply (hJ0.comp measurable_prodMk_right) hC))

private theorem thetaS_continuous (S u : ℝ) (hu : 0 ≤ u) :
    Continuous (thetaS S u hu) :=
  ((ContinuousMap.continuous_precomp _).comp continuous_fst).prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)

private theorem positive_window_shift_law (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (S u : ℝ) (hu : 0 < u) :
    Measure.map (thetaS S u hu.le) (pS M P S) = pS M P S := by
  let := (sample_probability_provider M).2.1
  let Z := fun z : Sample M × State =>
    sols M S ⟨S + u, le_add_of_nonneg_right hu.le⟩ z.1 z.2
  have hZ : Measurable[sampleProductField M (earlyField M (S + u))] Z := by
    apply Measurable.of_comap_le
    exact (le_iSup_of_le
      (⟨⟨S + u, le_add_of_nonneg_right hu.le⟩, le_rfl⟩ :
        {t : Set.Ici S // (t : ℝ) ≤ S + u}) le_rfl).trans
      (le_sup_right.trans (history_le_sample_earlyField M S (S + u)))
  have hp : MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability :=
    ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩
  -- Shifted restart retains the same future field and evolved state.
  have hr : ∀ᵐ ω ∂sampleProbability M, ∀ f : State,
      thetaS S u hu.le (jointS M S (ω, f)) =
        reindexWindow S u (jointS M (S + u)
          (ω, sols M S ⟨S + u, le_add_of_nonneg_right hu.le⟩ ω f)) := by
    filter_upwards [hp.quasiMeasurePreserving.ae (shifted_restart_provider M S u hu),
      hp.quasiMeasurePreserving.ae (reindex_joint_covariance M S u)] with ω hs hc
    obtain ⟨h, h', hs⟩ := hs
    intro f
    have hc' := congrArg Prod.snd
      (hc ω.2 h' (sols M S ⟨S + u, le_add_of_nonneg_right hu.le⟩ ω f))
    exact Prod.ext rfl ((hs f).trans hc'.symm)
  have hJ := ((readouts_measurable_provider M).1 S).1
  have hJT := ((readouts_measurable_provider M).1 (S + u)).1
  have hdiag : Measurable (fun z : Sample M × State => jointS M (S + u) (z.1, Z z)) :=
    hJT.comp (measurable_fst.prodMk (hZ.mono (early_field_le M (S + u)) le_rfl))
  change Measure.map (thetaS S u hu.le) (Measure.map (jointS M S) _) = _
  rw [Measure.map_map (thetaS_continuous S u hu.le).measurable hJ]
  have heq : (thetaS S u hu.le ∘ jointS M S) =ᵐ[(sampleProbability M).prod P]
      (reindexWindow S u ∘ fun z => jointS M (S + u) (z.1, Z z)) := by
    filter_upwards [(measurePreserving_fst (μ := sampleProbability M) (ν := P)).quasiMeasurePreserving.ae hr]
      with z hz
    exact hz z.2
  rw [Measure.map_congr heq, ← Measure.map_map (reindexWindow_continuous S u).measurable hdiag,
    stationary_future_readout_law M P (S + u) Z hZ
      (stationary_state_marginal M P hP S (S + u) (le_add_of_nonneg_right hu.le))]
  exact reindex_window_law M P S u

/-- `pr:bfP3(a)`: projection consistency, unique probability extension and
invariance under every real shift, with the extension characterization named. -/
theorem exists_unique_extension_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_invariant_initial M P) :
    (∀ S T : ℝ, ∀ h : S < T, Measure.map (restrictST h.le) (pS M P S) = pS M P T) ∧
    (∃! Q : Measure Gamma, IsExtension M P Q) ∧
    ∀ Q : Measure Gamma, IsExtension M P Q → is_shift_invariant Q := by
  let := (sample_probability_provider M).2.1
  have hcons := future_window_consistency M P hP
  have hcons_le (S T : ℝ) (h : S ≤ T) :
      Measure.map (restrictST h) (pS M P S) = pS M P T := by
    rcases h.eq_or_lt with heq | hlt
    · subst T
      have hr : restrictST (le_refl S) = id := by
        funext p
        apply Prod.ext <;> ext q <;> rfl
      rw [hr, Measure.map_id]
    · exact hcons S T hlt
  have hprob (S : ℝ) : IsProbabilityMeasure (pS M P S) := by
    unfold pS
    infer_instance
  -- Countable projective extension and the gluing homeomorphism give the unique law.
  obtain ⟨Q, hQ, huniq⟩ := exists_unique_future_window_law (pS M P) hprob hcons_le
  refine ⟨hcons, ⟨Q, hQ, huniq⟩, ?_⟩
  intro Q' hQ'
  let := hQ'.1
  have htheta (u : ℝ) : Measurable (theta u) :=
    (continuous_theta.comp (continuous_const.prodMk continuous_id)).measurable
  -- Restriction and covariance are the two factors of shifted restart.
  have hshift (u : ℝ) (hu : 0 < u) : IsExtension M P (Measure.map (theta u) Q') := by
    refine ⟨inferInstance, ?_⟩
    intro S
    have hR := (continuous_restrictS S).measurable
    rw [Measure.map_map hR (htheta u)]
    have heq : restrictS S ∘ theta u = thetaS S u hu.le ∘ restrictS S := rfl
    rw [heq, ← Measure.map_map (thetaS_continuous S u hu.le).measurable hR, hQ'.2]
    exact positive_window_shift_law M P hP S u hu
  have hpos (u : ℝ) (hu : 0 < u) : Measure.map (theta u) Q' = Q' :=
    (huniq _ (hshift u hu)).trans (huniq Q' hQ').symm
  intro u
  rcases lt_trichotomy 0 u with hu | hu | hu
  · exact hpos u hu
  · subst u
    have hz : theta 0 = id := funext theta_zero
    rw [hz, Measure.map_id]
  · -- Apply the inverse shift to positive-time invariance.
    have hi := congrArg (Measure.map (theta u)) (hpos (-u) (neg_pos.mpr hu))
    rw [Measure.map_map (htheta u) (htheta (-u))] at hi
    have hid : theta u ∘ theta (-u) = id := by
      funext p
      rw [Function.comp_apply, ← theta_add,
        add_neg_cancel, theta_zero]
      rfl
    rw [hid, Measure.map_id] at hi
    exact hi.symm

end KPZErgodicity.AppendixCExtension

end
