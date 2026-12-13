module

public import KPZErgodicity.Main.Busemann.CesaroDenseSpatialLaw
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

/-- The forward dense-slope increment is integrable and has its linear mean,
by evaluation of `extended_dense_slope_spatial_brownian_law` and the Gaussian
increment law. -/
theorem extended_dense_spatial_increment_mean
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (hpair : ∀ (T S : ℝ) (hST : S ≤ T) (a : DenseSlopeIndex D),
      IdentDistrib (extendedFuturePair Z T a)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T,
            finiteStartIncrements S T hST (U (S, a) p))) ν (P.1.prod BM))
    (t : ℝ) (a : DenseSlopeIndex D) (x y : ℝ) :
    letI := extendedSigma ν
    Integrable (fun p => extendedBusemann p a ((t,x),(t,y))) (extendedProbability ν) ∧
    (∫ p, extendedBusemann p a ((t,x),(t,y)) ∂extendedProbability ν) =
      (a : ℝ) * (y - x) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Evaluate the actual dense spatial law at the prescribed endpoints.
  have hl := (extended_dense_slope_spatial_brownian_law ι P W hW Z hZ BM hBM
    D U hU ν hpair t a).comp (ContinuousMap.measurable_eval (x,y))
  have hg := PathLaws.is_two_sided_brownian_with_drift_hasLaw_increment_provider
    BM (fun B => B) 1 0 hBM x y
  have hi : Integrable (fun B : C(ℝ, ℝ) => B y - B x) BM := by
    exact hg.integrable_comp ((memLp_id_gaussianReal 1).integrable (by norm_num))
  have hm : (∫ B : C(ℝ, ℝ), B y - B x ∂BM) = 0 := by
    exact hg.integral_eq.trans (integral_id_gaussianReal.trans (zero_mul _))
  -- Transfer integrability and the Gaussian first moment through the law.
  constructor
  · apply hl.integrable_iff.mpr
    change Integrable (fun B : C(ℝ, ℝ) => B y - B x + (a : ℝ) * (y - x)) BM
    exact hi.add (integrable_const _)
  · calc
      (∫ p, extendedBusemann p a ((t,x),(t,y)) ∂extendedProbability ν) =
          ∫ B : C(ℝ, ℝ), (B y - B x + (a : ℝ) * (y - x)) ∂BM := hl.integral_eq
      _ = (a : ℝ) * (y - x) := by
        rw [integral_add hi (integrable_const _), hm, integral_const]
        simp only [probReal_univ, one_smul, zero_add]

/-- A fixed strict-side sequence in the dense slope set, as required by
`dense_signed_limit`, depends only on the slope and its side. -/
theorem dense_signed_slope_sequence (D : Set ℝ) (hD : Dense D)
    (lam : ℝ) (sig : BusemannSign) :
    ∃ u : ℕ → DenseSlopeIndex D,
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝 lam) ∧
      (match sig with
       | .minus => StrictMono (fun n => (u n : ℝ)) ∧
          Tendsto u atTop (comap (fun a : DenseSlopeIndex D => (a : ℝ)) (𝓝[<] lam))
       | .plus => StrictAnti (fun n => (u n : ℝ)) ∧
          Tendsto u atTop (comap (fun a : DenseSlopeIndex D => (a : ℝ)) (𝓝[>] lam))) := by
  cases sig with
  | minus =>
    -- Select points strictly below the slope from the dense set.
    obtain ⟨w, hw, hmem, ht⟩ := hD.exists_seq_strictMono_tendsto lam
    let u : ℕ → DenseSlopeIndex D := fun n => ⟨w n, (hmem n).2⟩
    refine ⟨u, ht, hw, ?_⟩
    exact tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun n => (hmem n).1⟩)
  | plus =>
    -- Select points strictly above the slope from the dense set.
    obtain ⟨w, hw, hmem, ht⟩ := hD.exists_seq_strictAnti_tendsto lam
    let u : ℕ → DenseSlopeIndex D := fun n => ⟨w n, (hmem n).2⟩
    refine ⟨u, ht, hw, ?_⟩
    exact tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun n => (hmem n).1⟩)

/-- The fixed-side spatial increment is integrable and has the linear mean,
by `extended_dense_spatial_increment_mean` and dominated convergence. -/
theorem extended_signed_spatial_increment_mean
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hD : Dense D)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (hpair : ∀ (T S : ℝ) (hST : S ≤ T) (a : DenseSlopeIndex D),
      IdentDistrib (extendedFuturePair Z T a)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T,
            finiteStartIncrements S T hST (U (S, a) p))) ν (P.1.prod BM))
    (t lam : ℝ) (sig : BusemannSign)
    (profile : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hlim : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam sig ((t,x),(t,y))
        (profile p y - profile p x))
    (horder : ∀ᵐ p ∂extendedProbability ν, ∀ (a b : DenseSlopeIndex D),
      (a : ℝ) ≤ b → ∀ x y : ℝ, x ≤ y →
      extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y)))
    (x y : ℝ) (hxy : x ≤ y) :
    letI := extendedSigma ν
    Integrable (fun p => profile p y - profile p x) (extendedProbability ν) ∧
    (∫ p, profile p y - profile p x ∂extendedProbability ν) = lam * (y-x) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Fix the approaching sequence and two dense flanks before taking samples.
  obtain ⟨u, hu, hus⟩ := dense_signed_slope_sequence D hD lam sig
  obtain ⟨a, haD, ha⟩ := hD.exists_between (show lam - 1 < lam by linarith)
  obtain ⟨b, hbD, hb⟩ := hD.exists_between (show lam < lam + 1 by linarith)
  let a' : DenseSlopeIndex D := ⟨a, haD⟩
  let b' : DenseSlopeIndex D := ⟨b, hbD⟩
  have hflanks : ∀ᶠ n in atTop, (a' : ℝ) ≤ u n ∧ (u n : ℝ) ≤ b' := by
    filter_upwards [hu.eventually (Ioo_mem_nhds ha.2 hb.1)] with n hn
    exact ⟨le_of_lt hn.1, le_of_lt hn.2⟩
  let F : ℕ → ExtendedSpace HermiteSobolev.HDual D → ℝ :=
    fun n p => extendedBusemann p (u n) ((t,x),(t,y))
  let f : ExtendedSpace HermiteSobolev.HDual D → ℝ := fun p => profile p y - profile p x
  let g : ExtendedSpace HermiteSobolev.HDual D → ℝ := fun p =>
    |extendedBusemann p a' ((t,x),(t,y))| + |extendedBusemann p b' ((t,x),(t,y))|
  -- The dense Brownian law makes both flank increments integrable.
  have hi n : Integrable (F n) (extendedProbability ν) :=
    (extended_dense_spatial_increment_mean ι P W hW Z hZ BM hBM D U hU ν hpair t (u n) x y).1
  have hg : Integrable g (extendedProbability ν) :=
    ((extended_dense_spatial_increment_mean ι P W hW Z hZ BM hBM D U hU ν hpair t a' x y).1.abs).add
    ((extended_dense_spatial_increment_mean ι P W hW Z hZ BM hBM D U hU ν hpair t b' x y).1.abs)
  -- Spatial monotonicity bounds all sufficiently late approximants.
  have hbound : ∀ᶠ n in atTop, ∀ᵐ p ∂extendedProbability ν, ‖F n p‖ ≤ g p := by
    filter_upwards [hflanks] with n hn
    filter_upwards [horder] with p hp
    have hl := hp a' (u n) hn.1 x y hxy
    have hr := hp (u n) b' hn.2 x y hxy
    dsimp [F, g]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (extendedBusemann p a' ((t,x),(t,y))),
      le_abs_self (extendedBusemann p b' ((t,x),(t,y))),
      abs_nonneg (extendedBusemann p a' ((t,x),(t,y))),
      abs_nonneg (extendedBusemann p b' ((t,x),(t,y)))]
  -- The one-sided limit holds on a common full-measure event.
  have ht : ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n => F n p) atTop (𝓝 (f p)) := by
    filter_upwards [hlim] with p hp
    cases sig with
    | minus => exact (hp x y).comp hus.2
    | plus => exact (hp x y).comp hus.2
  have hm n : (∫ p, F n p ∂extendedProbability ν) = (u n : ℝ) * (y-x) :=
    (extended_dense_spatial_increment_mean ι P W hW Z hZ BM hBM D U hU ν hpair t (u n) x y).2
  -- The bound also gives integrability of the limiting increment.
  have hmeas : AEStronglyMeasurable f (extendedProbability ν) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht
  have hfb : ∀ᵐ p ∂extendedProbability ν, ‖f p‖ ≤ g p := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
    have hh : ∀ᵐ p ∂extendedProbability ν, ∀ n, N ≤ n → ‖F n p‖ ≤ g p := by
      simp only [ae_all_iff]
      intro n hn
      exact hN n hn
    filter_upwards [ht, hh] with p hp hbnd
    exact le_of_tendsto hp.norm (eventually_atTop.mpr ⟨N, hbnd⟩)
  refine ⟨hg.mono' hmeas hfb, ?_⟩
  -- Pass the dense linear means through dominated convergence.
  have hc := tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun n => (hi n).aestronglyMeasurable) hbound hg ht
  have hc' : Tendsto (fun n => (u n : ℝ) * (y-x)) atTop (𝓝 (∫ p, f p ∂extendedProbability ν)) := by
    simpa only [hm] using hc
  exact tendsto_nhds_unique hc' (hu.mul_const _)

/-- Dini convergence on both spatial order regions, as used in
`dense_signed_limit`: opposite monotonicities on the two regions give
convergence in the compact-open topology. -/
theorem spatial_tendsto_of_monotone_on_ordered_pairs
    (F : ℕ → C(ℝ × ℝ, ℝ)) (f : C(ℝ × ℝ, ℝ))
    (hpoint : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (f p)))
    (hforward : ∀ p : ℝ × ℝ, p.1 ≤ p.2 → Monotone (fun n => F n p))
    (hreverse : ∀ p : ℝ × ℝ, p.2 ≤ p.1 → Antitone (fun n => F n p)) :
    Tendsto F atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hA : IsClosed A := isClosed_le continuous_fst continuous_snd
  have hB : IsClosed B := isClosed_le continuous_snd continuous_fst
  -- Dini applies separately on the two compact order regions.
  have hleft : TendstoUniformlyOn (fun n p => F n p) f atTop (K ∩ A) :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto (hK.inter_right hA)
      (fun n => (F n).continuous.continuousOn)
      (fun p hp => hforward p hp.2) f.continuous.continuousOn
      (fun p _ => hpoint p)
  have hright : TendstoUniformlyOn (fun n p => F n p) f atTop (K ∩ B) :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto (hK.inter_right hB)
      (fun n => (F n).continuous.continuousOn)
      (fun p hp => hreverse p hp.2) f.continuous.continuousOn
      (fun p _ => hpoint p)
  -- Every pair belongs to one of the two regions.
  rw [Metric.tendstoUniformlyOn_iff] at hleft hright ⊢
  intro ε hε
  filter_upwards [hleft ε hε, hright ε hε] with n hn hm
  intro p hp
  rcases le_total p.1 p.2 with hpq | hqp
  · exact hn p ⟨hp, hpq⟩
  · exact hm p ⟨hp, hqp⟩

/-- The literal dense-slope spatial restrictions converge to the differences of
the pinned side profile, by `dense_signed_limit` and the spatial order. -/
theorem extended_signed_spatial_tendsto
    (D : Set ℝ) (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (t lam : ℝ) (sig : BusemannSign)
    (profile : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (u : ℕ → DenseSlopeIndex D)
    (hu : match sig with
      | .minus => StrictMono (fun n => (u n : ℝ)) ∧
          Tendsto u atTop (comap (fun a : DenseSlopeIndex D => (a : ℝ)) (𝓝[<] lam))
      | .plus => StrictAnti (fun n => (u n : ℝ)) ∧
          Tendsto u atTop (comap (fun a : DenseSlopeIndex D => (a : ℝ)) (𝓝[>] lam)))
    (hlim : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam sig ((t,x),(t,y))
        (profile p y - profile p x))
    (horder : ∀ᵐ p ∂extendedProbability ν, ∀ (a b : DenseSlopeIndex D),
      (a : ℝ) ≤ b → ∀ x y : ℝ, x ≤ y →
      extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y)))
    (hanti : ∀ᵐ p ∂extendedProbability ν, ∀ (a : DenseSlopeIndex D) (x y : ℝ),
      extendedBusemann p a ((t,x),(t,y)) = -extendedBusemann p a ((t,y),(t,x))) :
    ∀ᵐ p ∂extendedProbability ν, Tendsto
      (fun n => (⟨fun q => extendedBusemann p (u n) ((t,q.1),(t,q.2)),
        (extendedBusemann p (u n)).continuous.comp (by fun_prop)⟩ : C(ℝ × ℝ, ℝ)))
      atTop (𝓝 (⟨fun q => profile p q.2 - profile p q.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ))) := by
  filter_upwards [hlim, horder, hanti] with p hp ho ha
  let F : ℕ → C(ℝ × ℝ, ℝ) := fun n =>
    ⟨fun q => extendedBusemann p (u n) ((t,q.1),(t,q.2)),
      (extendedBusemann p (u n)).continuous.comp (by fun_prop)⟩
  let f : C(ℝ × ℝ, ℝ) := ⟨fun q => profile p q.2 - profile p q.1, by fun_prop⟩
  change Tendsto F atTop (𝓝 f)
  cases sig with
  | minus =>
    -- The strict left sequence increases on ordered pairs and decreases on reversed pairs.
    apply spatial_tendsto_of_monotone_on_ordered_pairs F f
    · intro q
      exact (hp q.1 q.2).comp hu.2
    · intro q hq i j hij
      exact ho (u i) (u j) (hu.1.monotone hij) q.1 q.2 hq
    · intro q hq i j hij
      change extendedBusemann p (u j) ((t,q.1),(t,q.2)) ≤
        extendedBusemann p (u i) ((t,q.1),(t,q.2))
      rw [ha (u j) q.1 q.2, ha (u i) q.1 q.2]
      exact neg_le_neg (ho (u i) (u j) (hu.1.monotone hij) q.2 q.1 hq)
  | plus =>
    -- Negation converts the strict right sequence to the same Dini orientation.
    have hh : Tendsto (fun n => -F n) atTop (𝓝 (-f)) := by
      apply spatial_tendsto_of_monotone_on_ordered_pairs (fun n => -F n) (-f)
      · intro q
        exact ((hp q.1 q.2).comp hu.2).neg
      · intro q hq i j hij
        change -extendedBusemann p (u i) ((t,q.1),(t,q.2)) ≤
          -extendedBusemann p (u j) ((t,q.1),(t,q.2))
        exact neg_le_neg (ho (u j) (u i) (hu.1.antitone hij) q.1 q.2 hq)
      · intro q hq i j hij
        change -extendedBusemann p (u j) ((t,q.1),(t,q.2)) ≤
          -extendedBusemann p (u i) ((t,q.1),(t,q.2))
        rw [ha (u j) q.1 q.2, ha (u i) q.1 q.2]
        simp only [neg_neg]
        exact ho (u j) (u i) (hu.1.antitone hij) q.2 q.1 hq
    simpa only [neg_neg] using hh.neg

/-- The two strict-side profile limits are ordered on forward spatial pairs,
by `dense_signed_limit` and the dense-slope spatial order. -/
theorem extended_signed_spatial_side_order
    (D : Set ℝ) (hD : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (t lam : ℝ) (left right : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hleft : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y))
        (left p y - left p x))
    (hright : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y))
        (right p y - right p x))
    (horder : ∀ᵐ p ∂extendedProbability ν, ∀ (a b : DenseSlopeIndex D),
      (a : ℝ) ≤ b → ∀ x y : ℝ, x ≤ y →
      extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y))) :
    ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ, x ≤ y →
      left p y - left p x ≤ right p y - right p x := by
  -- Choose both side sequences independently of the sample.
  obtain ⟨u, _, hu⟩ := dense_signed_slope_sequence D hD lam .minus
  obtain ⟨v, _, hv⟩ := dense_signed_slope_sequence D hD lam .plus
  have hu' : ∀ᶠ n in atTop, (u n : ℝ) < lam :=
    (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hu.2)).2
  have hv' : ∀ᶠ n in atTop, lam < (v n : ℝ) :=
    (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hv.2)).2
  filter_upwards [hleft, hright, horder] with p hl hr ho
  intro x y hxy
  -- The dense order passes to the limits on the two sides.
  apply le_of_tendsto_of_tendsto ((hl x y).comp hu.2) ((hr x y).comp hv.2)
  filter_upwards [hu', hv'] with n hun hvn
  exact ho (u n) (v n) (le_of_lt (hun.trans hvn)) x y hxy

/-- Zero ordered increment means imply simultaneous spatial equality, by Tonelli and continuity. -/
private theorem spatial_eq_of_ordered_means {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (left right : Ω → C(ℝ × ℝ, ℝ))
    (hl : AEMeasurable left μ) (hr : AEMeasurable right μ)
    (hi : ∀ x y : ℝ, x ≤ y → Integrable (fun p => left p (x,y)) μ ∧
      Integrable (fun p => right p (x,y)) μ ∧
      (∫ p, left p (x,y) ∂μ) = ∫ p, right p (x,y) ∂μ)
    (ho : ∀ᵐ p ∂μ, ∀ x y : ℝ, x ≤ y → left p (x,y) ≤ right p (x,y)) :
    ∀ᵐ p ∂μ, ∀ x y : ℝ, x ≤ y → left p (x,y) = right p (x,y) := by
  -- Choose measurable representatives, then evaluate them jointly with space.
  let l := hl.mk left
  let r := hr.mk right
  let F : Ω → ℝ × ℝ → ℝ≥0∞ := fun p q =>
    ENNReal.ofReal (r p (min q.1 q.2, max q.1 q.2) - l p (min q.1 q.2, max q.1 q.2))
  have hm : Measurable (Function.uncurry F) := by
    have hlm : Measurable l := hl.measurable_mk
    have hrm : Measurable r := hr.measurable_mk
    have hq : Measurable (fun z : Ω × (ℝ × ℝ) => (min z.2.1 z.2.2, max z.2.1 z.2.2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (((continuous_eval.measurable).comp ((hrm.comp measurable_fst).prodMk hq)).sub ((continuous_eval.measurable).comp ((hlm.comp measurable_fst).prodMk hq)))
  -- Each ordered difference has nonnegative value and zero finite mean.
  have hz (q : ℝ × ℝ) : ∫⁻ p, F p q ∂μ = 0 := by
    let x := min q.1 q.2
    let y := max q.1 q.2
    have hxy : x ≤ y := min_le_max
    obtain ⟨h1, h2, h3⟩ := hi x y hxy
    have he : (fun p => r p (x,y) - l p (x,y)) =ᵐ[μ]
        (fun p => right p (x,y) - left p (x,y)) := by
      filter_upwards [hl.ae_eq_mk, hr.ae_eq_mk] with p hp hq
      simp only [l, r, ← hp, ← hq]
    have hn : 0 ≤ᵐ[μ] (fun p => right p (x,y) - left p (x,y)) := by
      filter_upwards [ho] with p hp
      exact sub_nonneg.mpr (hp x y hxy)
    calc
      ∫⁻ p, F p q ∂μ = ∫⁻ p, ENNReal.ofReal (right p (x,y) - left p (x,y)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [he] with p hp
        exact congrArg ENNReal.ofReal hp
      _ = ENNReal.ofReal (∫ p, (right p (x,y) - left p (x,y)) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (h2.sub h1) hn).symm
      _ = 0 := by rw [integral_sub h2 h1, ← h3, sub_self, ENNReal.ofReal_zero]
  -- Tonelli changes the order of integration and produces a common event.
  have hzero : ∫⁻ p, ∫⁻ q, F p q ∂volume ∂μ = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    simp only [hz, lintegral_zero]
  have hae : ∀ᵐ p ∂μ, ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), F p q = 0 := by
    have h := (lintegral_eq_zero_iff' (hm.lintegral_prod_right'.aemeasurable)).mp hzero
    filter_upwards [h] with p hp
    exact (lintegral_eq_zero_iff (hm.comp (measurable_const.prodMk measurable_id))).mp hp
  -- Full support and continuity upgrade spatial almost-everywhere equality.
  filter_upwards [hae, hl.ae_eq_mk, hr.ae_eq_mk, ho] with p hp hpl hpr hpo
  have hc : Continuous (F p) := by
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have heq : F p = 0 := Measure.eq_of_ae_eq hp hc continuous_const
  intro x y hxy
  have hv := congr_fun heq (x,y)
  simp only [F, min_eq_left hxy, max_eq_right hxy, Pi.zero_apply] at hv
  change ENNReal.ofReal (hr.mk right p (x,y) - hl.mk left p (x,y)) = 0 at hv
  rw [← hpl, ← hpr] at hv
  have hn := sub_nonneg.mpr (hpo x y hxy)
  have := ENNReal.ofReal_eq_zero.mp hv
  linarith


/-- At fixed time and tilt the two spatial increment fields agree almost surely,
by the finite means, strict-side order, and spatial integration. The fixed-time
statement is Proposition Bproc2, part Bproc.-=+hat. -/
theorem extended_signed_spatial_sides_ae_eq
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hD : Dense D)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (hpair : ∀ (T S : ℝ) (hST : S ≤ T) (a : DenseSlopeIndex D),
      IdentDistrib (extendedFuturePair Z T a)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T,
            finiteStartIncrements S T hST (U (S, a) p))) ν (P.1.prod BM))
    (t lam : ℝ) (left right : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hleft : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y))
        (left p y - left p x))
    (hright : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y))
        (right p y - right p x))
    (horder : ∀ᵐ p ∂extendedProbability ν, ∀ (a b : DenseSlopeIndex D),
      (a : ℝ) ≤ b → ∀ x y : ℝ, x ≤ y →
      extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y)))
    (hanti : ∀ᵐ p ∂extendedProbability ν, ∀ (a : DenseSlopeIndex D) (x y : ℝ),
      extendedBusemann p a ((t,x),(t,y)) = -extendedBusemann p a ((t,y),(t,x))) :
    ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      left p y - left p x = right p y - right p x := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  let L : ExtendedSpace HermiteSobolev.HDual D → C(ℝ × ℝ, ℝ) :=
    fun p => ⟨fun q => left p q.2 - left p q.1, by fun_prop⟩
  let R : ExtendedSpace HermiteSobolev.HDual D → C(ℝ × ℝ, ℝ) :=
    fun p => ⟨fun q => right p q.2 - right p q.1, by fun_prop⟩
  -- The fixed dense sequences give measurable limiting fields.
  obtain ⟨u, _, hu⟩ := dense_signed_slope_sequence D hD lam .minus
  obtain ⟨v, _, hv⟩ := dense_signed_slope_sequence D hD lam .plus
  have hl : AEMeasurable L (extendedProbability ν) :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n => (extended_dense_slope_spatial_brownian_law ι P W hW Z hZ BM hBM
        D U hU ν hpair t (u n)).aemeasurable_fst)
      (extended_signed_spatial_tendsto D ν t lam .minus left u hu hleft horder hanti)
  have hr : AEMeasurable R (extendedProbability ν) :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n => (extended_dense_slope_spatial_brownian_law ι P W hW Z hZ BM hBM
        D U hU ν hpair t (v n)).aemeasurable_fst)
      (extended_signed_spatial_tendsto D ν t lam .plus right v hv hright horder hanti)
  -- Equal finite means and the side order give equality on all ordered pairs.
  have he := spatial_eq_of_ordered_means (extendedProbability ν) L R hl hr (by
    intro x y hxy
    have h₁ := extended_signed_spatial_increment_mean ι P W hW Z hZ BM hBM
      D hD U hU ν hpair t lam .minus left hleft horder x y hxy
    have h₂ := extended_signed_spatial_increment_mean ι P W hW Z hZ BM hBM
      D hD U hU ν hpair t lam .plus right hright horder x y hxy
    exact ⟨h₁.1, h₂.1, h₁.2.trans h₂.2.symm⟩)
    (extended_signed_spatial_side_order D hD ν t lam left right hleft hright horder)
  filter_upwards [he] with p hp
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hp x y hxy
  · have h := hp y x hyx
    change left p x - left p y = right p x - right p y at h
    linarith

/-- At a dense slope the common side increment field has the actual dense Brownian law,
by the spatial squeeze and `extended_dense_slope_spatial_brownian_law`. -/
theorem extended_signed_spatial_brownian_law_of_mem
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hD : Dense D)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (hpair : ∀ (T S : ℝ) (hST : S ≤ T) (a : DenseSlopeIndex D),
      IdentDistrib (extendedFuturePair Z T a)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T,
            finiteStartIncrements S T hST (U (S, a) p))) ν (P.1.prod BM))
    (t : ℝ) (a : DenseSlopeIndex D) (left right : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hleft : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) (a : ℝ) .minus ((t,x),(t,y))
        (left p y - left p x))
    (hright : ∀ᵐ p ∂extendedProbability ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) (a : ℝ) .plus ((t,x),(t,y))
        (right p y - right p x))
    (horder : ∀ᵐ p ∂extendedProbability ν, ∀ (a b : DenseSlopeIndex D),
      (a : ℝ) ≤ b → ∀ x y : ℝ, x ≤ y →
      extendedBusemann p a ((t,x),(t,y)) ≤ extendedBusemann p b ((t,x),(t,y)))
    (hanti : ∀ᵐ p ∂extendedProbability ν, ∀ (a : DenseSlopeIndex D) (x y : ℝ),
      extendedBusemann p a ((t,x),(t,y)) = -extendedBusemann p a ((t,y),(t,x))) :
    @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (extendedSigma ν) inferInstance inferInstance
      (fun p => ⟨fun q => left p q.2 - left p q.1, by fun_prop⟩)
      (fun B => brownianSpatialIncrements B a) (extendedProbability ν) BM := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Select both sequences before applying the common almost sure events.
  obtain ⟨u, _, hu⟩ := dense_signed_slope_sequence D hD a .minus
  obtain ⟨v, _, hv⟩ := dense_signed_slope_sequence D hD a .plus
  have hul : ∀ᶠ n in atTop, (u n : ℝ) ≤ a := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hu.2)).2] with n hn
    exact le_of_lt hn
  have hvr : ∀ᶠ n in atTop, (a : ℝ) ≤ v n := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hv.2)).2] with n hn
    exact le_of_lt hn
  have hs := extended_signed_spatial_sides_ae_eq ι P W hW Z hZ BM hBM D hD U hU
    ν hpair t a left right hleft hright horder hanti
  have hd := extended_dense_slope_spatial_brownian_law ι P W hW Z hZ BM hBM D U hU ν hpair t a
  -- Squeeze each forward increment, then use antisymmetry for the reverse.
  have he : (fun p => (⟨fun q => extendedBusemann p a ((t,q.1),(t,q.2)),
      (extendedBusemann p a).continuous.comp (by fun_prop)⟩ : C(ℝ × ℝ, ℝ))) =ᵐ[extendedProbability ν]
      (fun p => (⟨fun q => left p q.2 - left p q.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ))) := by
    filter_upwards [hleft, hright, horder, hanti, hs] with p hl hr ho ha heq
    have hf (x y : ℝ) (hxy : x ≤ y) :
        extendedBusemann p a ((t,x),(t,y)) = left p y - left p x := by
      have hlo : left p y - left p x ≤ extendedBusemann p a ((t,x),(t,y)) :=
        le_of_tendsto ((hl x y).comp hu.2) (hul.mono fun n hn => ho (u n) a hn x y hxy)
      have hhi : extendedBusemann p a ((t,x),(t,y)) ≤ right p y - right p x :=
        le_of_tendsto_of_tendsto tendsto_const_nhds ((hr x y).comp hv.2) (hvr.mono fun n hn => ho a (v n) hn x y hxy)
      linarith [heq x y]
    ext q
    change extendedBusemann p a ((t,q.1),(t,q.2)) = left p q.2 - left p q.1
    rcases le_total q.1 q.2 with hq | hq
    · exact hf q.1 q.2 hq
    · rw [ha a q.1 q.2, hf q.2 q.1 hq]
      ring
  -- Transfer the dense law through the almost sure equality of fields.
  exact (IdentDistrib.of_ae_eq hd.aemeasurable_fst he).symm.trans hd

end KPZErgodicity

end
