module

public import HermiteSobolev.Gaussian.Evaluations
public import HermiteSobolev.Space.DualBorel
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Measure.CompletedEvents
public import HermiteSobolev.Mixing.GaussianCylinders
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.Mixing.HasVanishingEvaluationCorrelations
public import HermiteSobolev.Frozen.Mixing.IsStronglyMixing
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # The evaluation correlation criterion

Normalized Hermite coordinates reduce `prop:mixing` in `sec:WNsetting` to
finite Gaussian cylinders. Their generating algebra then approximates every
completed event.
-/

@[expose] public section

noncomputable section
namespace HermiteSobolev
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Enumerate Hermite tests with orthonormal images under the inclusion into
plane L² (`prop:mixing`, `eq:norm1`); these tests are not normalized in H. -/
private def enumeratedHermiteTest (n : ℕ) : H :=
  hermiteWeight (Nat.pairEquiv.symm n) • sobolevBasis (Nat.pairEquiv.symm n)

private theorem finite_coordinate_algebra {Ω : Type*} (Y : ℕ → Ω → ℝ) :
    let m := fun k : ℕ => MeasurableSpace.comap (fun ω (i : Fin k) => Y i ω) inferInstance
    let 𝒜 := {A : Set Ω | ∃ k, MeasurableSet[m k] A}
    IsSetAlgebra 𝒜 ∧ MeasurableSpace.generateFrom 𝒜 =
      ⨆ n, MeasurableSpace.comap (Y n) (borel ℝ) := by
  dsimp only
  let m := fun k : ℕ => MeasurableSpace.comap (fun ω (i : Fin k) => Y i ω) inferInstance
  let 𝒜 := {A : Set Ω | ∃ k, MeasurableSet[m k] A}
  have hm : Monotone m := by
    intro k l hkl
    simp only [m, MeasurableSpace.comap_process_pi]
    exact iSup_le fun i => le_iSup_of_le (⟨i.val, lt_of_lt_of_le i.isLt hkl⟩ : Fin l) le_rfl
  have hle (k : ℕ) : m k ≤ ⨆ n, MeasurableSpace.comap (Y n) (borel ℝ) := by
    dsimp only [m]
    rw [MeasurableSpace.comap_process_pi]
    exact iSup_le fun i => le_iSup (fun n => MeasurableSpace.comap (Y n) (borel ℝ)) i.val
  have hmg (k : ℕ) : m k ≤ MeasurableSpace.generateFrom 𝒜 :=
    fun A hA => MeasurableSpace.measurableSet_generateFrom ⟨k, hA⟩
  refine ⟨⟨⟨0, @MeasurableSet.empty Ω (m 0)⟩, ?_, ?_⟩, le_antisymm ?_ ?_⟩
  · rintro A ⟨k, hA⟩
    exact ⟨k, hA.compl⟩
  · rintro A B ⟨k, hA⟩ ⟨l, hB⟩
    exact ⟨k + l, (hm (Nat.le_add_right k l) A hA).union
      (hm (Nat.le_add_left l k) B hB)⟩
  · exact MeasurableSpace.generateFrom_le fun A ⟨k, hA⟩ => hle k A hA
  · refine iSup_le fun n => le_trans ?_ (hmg (n + 1))
    dsimp only [m]
    rw [MeasurableSpace.comap_process_pi]
    exact le_iSup_of_le (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) le_rfl

private theorem enumerated_hermite_coordinates_generate :
    borel HDual = ⨆ n, MeasurableSpace.comap (evaluation (enumeratedHermiteTest n)) (borel ℝ) := by
  let m := ⨆ n, MeasurableSpace.comap (evaluation (enumeratedHermiteTest n)) (borel ℝ)
  apply le_antisymm
  · rw [HDual.borel_eq_iSup_evaluation]
    refine iSup_le fun i => Measurable.comap_le ?_
    have hcoord : @Measurable HDual ℝ m (borel ℝ)
        (evaluation (enumeratedHermiteTest (Nat.pairEquiv i))) :=
      Measurable.of_comap_le
        (le_iSup (fun n => MeasurableSpace.comap (evaluation (enumeratedHermiteTest n)) (borel ℝ))
          (Nat.pairEquiv i))
    have hw : hermiteWeight i ≠ 0 := by
      unfold hermiteWeight
      positivity
    have he : (fun φ => (hermiteWeight i)⁻¹ *
        evaluation (enumeratedHermiteTest (Nat.pairEquiv i)) φ) =
        (fun φ : HDual => φ (sobolevBasis i)) := by
      funext φ
      simp only [enumeratedHermiteTest, Equiv.symm_apply_apply, evaluation, map_smul, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    have hc : @Measurable HDual ℝ m (borel ℝ) (fun _ => (hermiteWeight i)⁻¹) :=
      measurable_const
    exact he ▸ hc.mul hcoord
  · exact iSup_le fun n => (measurable_evaluation (enumeratedHermiteTest n)).comap_le

private theorem canonical_linear_process (ι : Inclusion) (μ : CanonicalMeasure ι)
    {J : Type*} (L : J → HDual →L[ℝ] ℝ) :
    IsGaussianProcess (fun j φ => L j φ) μ.val := by
  -- Reflexivity identifies every continuous linear functional with an evaluation.
  choose f hf using fun j => dual_functional_is_evaluation (L j)
  have he : (fun j φ => L j φ) = evaluation ∘ f := by
    funext j φ
    exact hf j φ
  rw [he]
  exact (CanonicalMeasure.evaluation_laws ι μ).1.comp_right f

private theorem canonical_linear_process_completed (ι : Inclusion) (μ : CanonicalMeasure ι)
    {J : Type*} (L : J → HDual →L[ℝ] ℝ) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    IsGaussianProcess (fun j φ => L j φ) (completedMeasure μ.val) := by
  constructor
  intro S
  have hF : Measurable (fun φ => S.restrict (fun j => L j φ)) :=
    Measurable.of_eval fun j => (L j).continuous.measurable
  refine ⟨(show @Measurable HDual _ (completedSigma μ.val) _
    (fun φ => S.restrict (fun j => L j φ)) from
      fun s hs => (hF hs).nullMeasurableSet).aemeasurable, ?_⟩
  -- Completing the source preserves each finite Gaussian pushforward.
  have hmap : @Measure.map HDual _ (completedSigma μ.val) _
      (fun φ => S.restrict (fun j => L j φ)) (completedMeasure μ.val) =
      μ.val.map (fun φ => S.restrict (fun j => L j φ)) :=
    map_completion_of_measurable μ.val hF
  rw [hmap]
  exact ((canonical_linear_process ι μ L).hasGaussianLaw S).isGaussian_map

private theorem enumerated_hermite_coordinates_law (ι : Inclusion) (μ : CanonicalMeasure ι)
    (k : ℕ) :
    μ.val.map (fun φ (i : Fin k) => evaluation (enumeratedHermiteTest i) φ) =
      Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
  classical
  let : IsProbabilityMeasure μ.val := μ.property.1
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  have hinc (n : ℕ) : ι.val (enumeratedHermiteTest n) = b (Nat.pairEquiv.symm n) :=
    Inclusion.apply_smul_sobolevBasis ι b hb _
  -- Orthonormality gives standard marginals and vanishing distinct covariances.
  have hmap (i : Fin k) : μ.val.map (evaluation (enumeratedHermiteTest i)) = gaussianReal 0 1 := by
    have hi := CanonicalMeasure.map_evaluation ι μ (enumeratedHermiteTest i)
    have hn : NNReal.mk (‖ι.val (enumeratedHermiteTest i)‖ ^ 2) (sq_nonneg _) = 1 :=
      NNReal.coe_injective (by simp only [NNReal.coe_mk, hinc, b.orthonormal.norm_eq_one,
        one_pow, NNReal.coe_one])
    rw [hn] at hi
    exact hi
  have hG := ((CanonicalMeasure.evaluation_laws ι μ).1.comp_right
    (fun i : Fin k => enumeratedHermiteTest i)).hasGaussianLaw_fintype
  have hind := hG.iIndepFun_of_covariance_eq_zero (fun i j hij => by
    dsimp only [Function.comp_def]
    rw [covariance_eq_sub ((CanonicalMeasure.evaluation_laws ι μ).2.1 _).1
      ((CanonicalMeasure.evaluation_laws ι μ).2.1 _).1]
    simp only [Pi.mul_apply]
    rw [((CanonicalMeasure.evaluation_laws ι μ).2.2 _ _).2,
      (CanonicalMeasure.evaluation_laws ι μ).2.1 _ |>.2.2,
      (CanonicalMeasure.evaluation_laws ι μ).2.1 _ |>.2.2, mul_zero, sub_zero, hinc, hinc]
    exact b.orthonormal.inner_eq_zero (fun he => hij
      (Fin.ext (Nat.pairEquiv.symm.injective he))))
  rw [hind.map_fun_eq_pi_map (fun i : Fin k => (measurable_evaluation (enumeratedHermiteTest i)).aemeasurable)]
  simp_rw [hmap]

private theorem borel_preserving_of_completed (ι : Inclusion) (μ : CanonicalMeasure ι)
    (G : HDual →L[ℝ] HDual)
    (hP : @MeasurePreserving HDual HDual (completedSigma μ.val) (completedSigma μ.val)
      G (completedMeasure μ.val) (completedMeasure μ.val)) :
    MeasurePreserving G μ.val μ.val := by
  -- Restriction to the original Borel space recovers the same law.
  have hle : instMeasurableSpaceHDual ≤ completedSigma μ.val :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : (completedMeasure μ.val).trim hle = μ.val := completion_trim μ.val
  refine ⟨G.continuous.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply G.continuous.measurable hs, ← htrim,
    trim_measurableSet_eq hle (G.continuous.measurable hs), trim_measurableSet_eq hle hs]
  have hs' : @MeasurableSet HDual (completedSigma μ.val) s := hs.nullMeasurableSet
  let : MeasurableSpace HDual := completedSigma μ.val
  exact hP.measure_preimage hs'.nullMeasurableSet

/-- Vanishing evaluation correlations give strong mixing of the completed
canonical law (`prop:mixing`, `sec:WNsetting`). -/
theorem CanonicalMeasure.isStronglyMixing_of_vanishing_evaluation_correlations (ι : Inclusion) (μ : CanonicalMeasure ι)
    (G : HDual →L[ℝ] HDual) (_hG : Function.Bijective G) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    MeasurePreserving G P P →
      HasVanishingEvaluationCorrelations (completedSigma μ.val) P G →
      IsStronglyMixing P G := by
  classical
  have hprob : IsProbabilityMeasure μ.val := μ.property.1
  let : IsProbabilityMeasure μ.val := hprob
  -- Initial segments of the normalized evaluations form a generating algebra.
  let m := fun k : ℕ => MeasurableSpace.comap
    (fun φ (i : Fin k) => evaluation (enumeratedHermiteTest i) φ) inferInstance
  let 𝒜 := {A : Set HDual | ∃ k, MeasurableSet[m k] A}
  have halg : IsSetAlgebra 𝒜 := (finite_coordinate_algebra
    (fun n => evaluation (enumeratedHermiteTest n))).1
  have hgen : instMeasurableSpaceHDual = MeasurableSpace.generateFrom 𝒜 := by
    rw [(finite_coordinate_algebra (fun n => evaluation (enumeratedHermiteTest n))).2]
    exact enumerated_hermite_coordinates_generate
  have hF (k : ℕ) : Measurable (fun φ (i : Fin k) => evaluation (enumeratedHermiteTest i) φ) :=
    Measurable.of_eval fun i => measurable_evaluation (enumeratedHermiteTest i)
  have hm : Monotone m := by
    intro k l hkl
    simp only [m, MeasurableSpace.comap_process_pi]
    exact iSup_le fun i => le_iSup_of_le
      (⟨i.val, lt_of_lt_of_le i.isLt hkl⟩ : Fin l) le_rfl
  -- Keep the original Borel data before installing the completed sigma-algebra.
  have hstd (k : ℕ) := enumerated_hermite_coordinates_law ι μ k
  let : MeasurableSpace HDual := completedSigma μ.val
  let P := completedMeasure μ.val
  change MeasurePreserving G P P →
    HasVanishingEvaluationCorrelations (completedSigma μ.val) P G → IsStronglyMixing P G
  intro hpres hcorr
  have hpresB := borel_preserving_of_completed ι μ G hpres
  have hprobP : IsProbabilityMeasure P := ⟨by
    change μ.val Set.univ = 1
    exact measure_univ⟩
  let : IsProbabilityMeasure P := hprobP
  -- The coordinate vectors and all their linear iterates are jointly Gaussian.
  have hFc (k : ℕ) : Measurable (fun φ (i : Fin k) => evaluation (enumeratedHermiteTest i) φ) :=
    fun s hs => (hF k hs).nullMeasurableSet
  have hstdP (k : ℕ) : P.map (fun φ (i : Fin k) => evaluation (enumeratedHermiteTest i) φ) =
      Measure.pi (fun _ : Fin k => gaussianReal 0 1) :=
    (map_completion_of_measurable (mΩ := instMeasurableSpaceHDual) μ.val (hF k)).trans (hstd k)
  have hjoint (k n : ℕ) : IsGaussianProcess
      (Sum.elim (fun i : Fin k => evaluation (enumeratedHermiteTest i))
        (fun (i : Fin k) φ => evaluation (enumeratedHermiteTest i) ((G^[n]) φ))) P := by
    have hg := canonical_linear_process_completed ι μ
      (Sum.elim (fun i : Fin k => ContinuousLinearMap.apply ℝ ℝ (enumeratedHermiteTest i))
        (fun i : Fin k => (ContinuousLinearMap.apply ℝ ℝ (enumeratedHermiteTest i)).comp (G ^ n)))
    convert hg using 1
    funext j φ
    cases j with
    | inl i => rfl
    | inr i =>
      change evaluation (enumeratedHermiteTest i) ((G^[n]) φ) =
        evaluation (enumeratedHermiteTest i) ((G ^ n) φ)
      rw [FunLike.coe_pow_eq_iterate]
  -- Apply finite Gaussian cylinder mixing in one common finite coordinate space.
  have hmix : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
      Tendsto (fun n : ℕ => μ.val (A ∩ (G^[n]) ⁻¹' B))
        atTop (𝓝 (μ.val A * μ.val B)) := by
    rintro A ⟨k, hA⟩ B ⟨l, hB⟩
    have hAk := hm (Nat.le_add_right k l) A hA
    have hBk := hm (Nat.le_add_left l k) B hB
    obtain ⟨A', hA', rfl⟩ := hAk
    obtain ⟨B', hB', rfl⟩ := hBk
    exact finite_gaussian_cylinder_mixing P G hpres (k + l)
      (fun i => evaluation (enumeratedHermiteTest i))
      (fun i => (measurable_pi_apply i).comp (hFc (k + l)))
      (hstdP (k + l)) (hjoint (k + l))
      (fun i j => hcorr (enumeratedHermiteTest i) (enumeratedHermiteTest j)) A' B' hA' hB'
  -- Algebra approximation extends the cylinder limits to every completed event.
  refine ⟨hprobP, hpres, ?_⟩
  intro A B hA hB
  exact @completed_mixing_of_algebra HDual instMeasurableSpaceHDual
    μ.val hprob G hpresB 𝒜 halg hgen hmix A B hA hB

/-- Vanishing evaluation correlations imply completed strong mixing (`prop:mixing`). -/
theorem strongly_mixing_of_evaluation_correlations_provider (ι : Inclusion) (μ : CanonicalMeasure ι)
    (G : HDual →L[ℝ] HDual) (hG : Function.Bijective G) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    MeasurePreserving G P P →
      HasVanishingEvaluationCorrelations (completedSigma μ.val) P G →
      IsStronglyMixing P G :=
  CanonicalMeasure.isStronglyMixing_of_vanishing_evaluation_correlations ι μ G hG


end HermiteSobolev
end
