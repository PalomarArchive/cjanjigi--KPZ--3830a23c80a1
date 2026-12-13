module

public import KPZErgodicity.Main.Data.LineDataEnvelopes
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
public import KPZErgodicity.Frozen.AppendixC.Green

@[expose] public section

/-! Compact-source integrability for the central line mass. -/

namespace KPZErgodicity

open MeasureTheory Set
open AppendixC

/-- A locally integrable datum remains integrable on a compact source interval
when multiplied by the Green kernel. Source: Appendix C, `def:initF` and `lm:comp`. -/
theorem green_mul_initial_datum_integrableOn_Icc
    (g : PositiveGreenFunction) (f : InitialDatum) (r : NegativeReal)
    (t x l u : ℝ) (hrt : (r : ℝ) < t)
    (hf : LocallyIntegrable (fun y => (f ⟨r, r.property.le⟩ y : ℝ)) volume) :
    IntegrableOn (fun y => green g.1 r y t x hrt * (f ⟨r, r.property.le⟩ y : ℝ))
      (Icc l u) volume := by
  -- Local integrability supplies finite datum mass on the compact interval.
  have hi := hf.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc l u))
  -- The Green slab is continuous in the source coordinate, hence bounded there.
  have hg : Continuous (fun y => green g.1 r y t x hrt) := by
    change Continuous (fun y => greenSlab g.1 r t hrt (y, x))
    exact (greenSlab g.1 r t hrt).continuous.comp (by fun_prop)
  exact IntegrableOn.continuousOn_mul hg.continuousOn hi isCompact_Icc

/-- Near its maximizing velocity, the tilted Green kernel has the central
exponential lower rate, uniformly over compact terminal coordinates. Source:
`tiltedVelocityIntegrand_log_uniform` (KE42, `int-shape2`). -/
theorem tilted_green_central_lower (g : PositiveGreenFunction)
    (hshape : Filter.Tendsto (greenExpandingBoxError g 1) Filter.atTop (nhds 0))
    (lam C δ η : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ d A : ℝ, 0 < d ∧ d ≤ δ ∧ 0 < A ∧
      ∀ (a t x v : ℝ), A ≤ a → |t| ≤ C → |x| ≤ C → |v - lam| ≤ d →
        ∀ hrt : -a < t,
          Real.exp (a * (lam ^ 2 / 2 - 1 / 24 - η)) ≤
            tiltedVelocityIntegrand g.1 lam (-a) t x hrt (a * v) := by
  -- Select a small velocity radius and an error budget uniform on that radius.
  let d := min δ (min 1 (η / 4))
  let B := 1 + (|lam| + 1) ^ 2
  let ε := η / (4 * B)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdδ : d ≤ δ := min_le_left _ _
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdη : d ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A, hA, hlog⟩ := tiltedVelocityIntegrand_log_uniform g hshape lam C ε hC hε
  refine ⟨d, A, hd, hdδ, hA, ?_⟩
  intro a t x v ha ht hx hv hrt
  have ha0 : 0 < a := hA.trans_le ha
  have hvbound : |v| ≤ |lam| + 1 := by
    have ht' := abs_add_le (v - lam) lam
    have heq : v - lam + lam = v := by ring
    rw [heq] at ht'
    linarith
  have hv2 : v ^ 2 ≤ (|lam| + 1) ^ 2 := by
    have := sq_le_sq₀ (abs_nonneg v) (by positivity : 0 ≤ |lam| + 1)
    have h := this.mpr hvbound
    simpa only [sq_abs] using h
  have hdiff2 : (v - lam) ^ 2 ≤ η / 4 := by
    have hs : |v - lam| ^ 2 ≤ d ^ 2 := (sq_le_sq₀ (abs_nonneg _) hd.le).2 hv
    rw [sq_abs] at hs
    nlinarith
  have herr : ε * (1 + v ^ 2) ≤ η / 4 := by
    have hh := mul_le_mul_of_nonneg_left (show 1 + v ^ 2 ≤ B by dsimp [B]; linarith) hε.le
    have he : ε * B = η / 4 := by dsimp [ε]; field_simp
    linarith
  -- The completed square and logarithmic estimate yield the pointwise bound.
  have hl := (abs_le.mp (hlog a t x v ha ht hx hrt)).1
  have hrate : integralQuadraticRate lam v =
      lam ^ 2 / 2 - 1 / 24 - (v - lam) ^ 2 / 2 := by
    unfold integralQuadraticRate
    ring
  rw [hrate] at hl
  have hloglower : a * (lam ^ 2 / 2 - 1 / 24 - η) ≤
      Real.log (tiltedVelocityIntegrand g.1 lam (-a) t x hrt (a * v)) := by
    have hh := mul_le_mul_of_nonneg_left herr ha0.le
    have hh' := mul_le_mul_of_nonneg_left hdiff2 ha0.le
    nlinarith
  have hexp := Real.exp_le_exp.mpr hloglower
  rw [Real.exp_log (tiltedVelocityIntegrand_pos g lam (-a) t x (a * v) hrt)] at hexp
  exact hexp

/-- At zero slope the positive core mass supplies the central exponential lower
bound. Source: `initial_data_class_zero_line_envelopes` (KM-E13) and
`tilted_green_central_lower` (KE42, `int-shape2`). -/
theorem line_central_mass_zero (g : PositiveGreenFunction)
    (hshape : Filter.Tendsto (greenExpandingBoxError g 1) Filter.atTop (nhds 0))
    (f : InitialDatum) (hf : f ∈ initialDataClass 0)
    (δ C η : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ t x : ℝ, |t| ≤ C → |x| ≤ C →
      ∀ hrt : (r : ℝ) < t,
        IntegrableOn (fun u => green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ))
          (Icc ((-δ) * |(r : ℝ)|) (δ * |(r : ℝ)|)) volume ∧
        Real.exp ((-(1 / 24 : ℝ) - η) * |(r : ℝ)|) ≤
          ∫ u in Icc ((-δ) * |(r : ℝ)|) (δ * |(r : ℝ)|),
            green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ) := by
  -- Retain the positive core and reserve half the tolerance for its mass.
  obtain ⟨δ₀, c, hδ₀, hc, henv⟩ :=
    KPZFormalization.initial_data_class_zero_line_envelopes f 0 hf rfl
  obtain ⟨d, A, hd, hdδ, hA, hgreen⟩ :=
    tilted_green_central_lower g hshape 0 C δ (η / 2) hC.le hδ (by positivity)
  have he := henv δ₀ hδ₀ le_rfl (η / 2) (by positivity)
  -- Eventually the fixed core lies within both velocity neighborhoods.
  have hlarge : ∀ᶠ r : NegativeReal in negativeInfinity,
      max A (c / d) ≤ |(r : ℝ)| := by
    have ht := (show Filter.Tendsto (fun r : NegativeReal => (r : ℝ))
      negativeInfinity Filter.atBot from Filter.tendsto_comap).eventually
      (Filter.eventually_le_atBot (-max A (c / d)))
    filter_upwards [ht] with r hr
    rw [abs_of_neg r.property]
    linarith
  filter_upwards [he, hlarge] with r hr ha t x ht hx hrt
  obtain ⟨hlocal, _, hcore, _, hmass⟩ := hr
  let a : ℝ := |(r : ℝ)|
  have ha0 : 0 < a := abs_pos.mpr (ne_of_lt r.property)
  have haA : A ≤ a := (le_max_left _ _).trans ha
  have hac : c / d ≤ a := (le_max_right _ _).trans ha
  have hcd : c ≤ d * a := by simpa only [mul_comm] using (div_le_iff₀ hd).mp hac
  have hcδ : c ≤ δ * a := hcd.trans (mul_le_mul_of_nonneg_right hdδ ha0.le)
  have hsub : Icc (-c) c ⊆ Icc ((-δ) * a) (δ * a) := by
    intro u hu
    constructor <;> nlinarith [hu.1, hu.2]
  have hi := green_mul_initial_datum_integrableOn_Icc g f r t x ((-δ) * a) (δ * a) hrt hlocal
  refine ⟨hi, ?_⟩
  have hneg : -a = (r : ℝ) := by dsimp [a]; rw [abs_of_neg r.property]; ring
  have hrt' : -a < t := by rw [hneg]; exact hrt
  let K := Real.exp (a * (-(1 / 24 : ℝ) - η / 2))
  -- The uniform velocity bound gives the same Green lower factor on the core.
  have hpoint : ∀ u ∈ Icc (-c) c, K ≤ green g.1 r u t x hrt := by
    intro u hu
    have huabs : |u| ≤ c := abs_le.mpr hu
    have hvel : |u / a - 0| ≤ d := by
      rw [sub_zero, abs_div, abs_of_pos ha0]
      exact (div_le_iff₀ ha0).2 (huabs.trans hcd)
    have hg := hgreen a t x (u / a) haA ht hx hvel hrt'
    have hu : a * (u / a) = u := by field_simp
    simp only [hu, hneg, tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hg
    norm_num at hg
    exact hg
  have hsmall := hi.mono_set hsub
  have hcomp := setIntegral_mono_on (hcore.const_mul K) hsmall measurableSet_Icc
    (fun u hu => mul_le_mul_of_nonneg_right (hpoint u hu) (f ⟨r, r.property.le⟩ u).property.le)
  rw [integral_const_mul] at hcomp
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc ((-δ) * a) (δ * a))]
      (fun u => green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ)) := by
    filter_upwards [] with u
    have hp := tiltedVelocityIntegrand_pos g 0 r t x u hrt
    simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hp
    exact mul_nonneg hp.le (f ⟨r, r.property.le⟩ u).property.le
  have hmono := setIntegral_mono_set hi hnonneg (Filter.Eventually.of_forall hsub)
  -- Multiply the Green factor by the actual finite core mass.
  have hprod := mul_le_mul_of_nonneg_left hmass (show 0 ≤ K by dsimp [K]; positivity)
  have hexp : Real.exp ((-(1 / 24 : ℝ) - η) * a) =
      K * Real.exp (-(η / 2) * a) := by
    dsimp [K]
    rw [← Real.exp_add]
    congr 1
    ring
  change Real.exp ((-(1 / 24 : ℝ) - η) * a) ≤ _
  rw [hexp]
  exact hprod.trans (hcomp.trans hmono)

/-- At nonzero slope the unit interval around the maximizing velocity supplies
central mass. Source: `initial_data_class_nonzero_line_envelopes` (KM-E12) and
`tilted_green_central_lower` (KE42, `int-shape2`). -/
theorem line_central_mass_nonzero (g : PositiveGreenFunction)
    (hshape : Filter.Tendsto (greenExpandingBoxError g 1) Filter.atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam) (hlam : lam ≠ 0)
    (δ C η : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ t x : ℝ, |t| ≤ C → |x| ≤ C →
      ∀ hrt : (r : ℝ) < t,
        IntegrableOn (fun u => green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ))
          (Icc ((lam - δ) * |(r : ℝ)|) ((lam + δ) * |(r : ℝ)|)) volume ∧
        Real.exp ((lam ^ 2 / 2 - 1 / 24 - η) * |(r : ℝ)|) ≤
          ∫ u in Icc ((lam - δ) * |(r : ℝ)|) ((lam + δ) * |(r : ℝ)|),
            green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ) := by
  -- Intersect the datum cone and requested cone, and split the error budget.
  obtain ⟨δ₀, μ, hδ₀, _, _, henv⟩ :=
    KPZFormalization.initial_data_class_nonzero_line_envelopes f lam hf hlam
  obtain ⟨d, A, hd, hdmin, hA, hgreen⟩ :=
    tilted_green_central_lower g hshape lam C (min δ δ₀) (η / 2) hC.le
      (lt_min hδ hδ₀) (by positivity)
  have hdδ := hdmin.trans (min_le_left δ δ₀)
  have hdδ₀ := hdmin.trans (min_le_right δ δ₀)
  have he := henv δ₀ hδ₀ le_rfl (η / 2) (by positivity)
  have hlarge : ∀ᶠ r : NegativeReal in negativeInfinity,
      max A (1 / d) ≤ |(r : ℝ)| := by
    have ht := (show Filter.Tendsto (fun r : NegativeReal => (r : ℝ))
      negativeInfinity Filter.atBot from Filter.tendsto_comap).eventually
      (Filter.eventually_le_atBot (-max A (1 / d)))
    filter_upwards [ht] with r hr
    rw [abs_of_neg r.property]
    linarith
  filter_upwards [he, hlarge] with r hr ha t x ht hx hrt
  obtain ⟨hlocal, hdatum, _, _⟩ := hr
  let a : ℝ := |(r : ℝ)|
  have ha0 : 0 < a := abs_pos.mpr (ne_of_lt r.property)
  have haA : A ≤ a := (le_max_left _ _).trans ha
  have had : 1 ≤ d * a := by
    have hh := (div_le_iff₀ hd).mp ((le_max_right A (1 / d)).trans ha)
    nlinarith
  have haδ : 1 ≤ δ * a := had.trans (mul_le_mul_of_nonneg_right hdδ ha0.le)
  have hsub : Icc (lam * a) (lam * a + 1) ⊆ Icc ((lam - δ) * a) ((lam + δ) * a) := by
    intro u hu
    constructor <;> nlinarith [hu.1, hu.2, mul_nonneg hδ.le ha0.le]
  have hi := green_mul_initial_datum_integrableOn_Icc g f r t x
    ((lam - δ) * a) ((lam + δ) * a) hrt hlocal
  refine ⟨hi, ?_⟩
  have hneg : -a = (r : ℝ) := by dsimp [a]; rw [abs_of_neg r.property]; ring
  have hrt' : -a < t := by rw [hneg]; exact hrt
  let K := Real.exp (a * (lam ^ 2 / 2 - 1 / 24 - η / 2)) * Real.exp (-(η / 2) * a)
  -- The tilted Green lower bound and datum envelope cancel their linear tilts.
  have hpoint : ∀ u ∈ Icc (lam * a) (lam * a + 1),
      K ≤ green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ) := by
    intro u hu
    have hvel : |u / a - lam| ≤ d := by
      apply abs_le.mpr
      have hlo : 0 ≤ u / a - lam := by
        apply sub_nonneg.mpr
        exact (le_div_iff₀ ha0).2 (by nlinarith [hu.1])
      have hhi : u / a - lam ≤ d := by
        have hh : u ≤ (lam + d) * a := by nlinarith [hu.2]
        have := (div_le_iff₀ ha0).2 hh
        linarith
      constructor <;> linarith
    have hcone : |u / (r : ℝ) + lam| ≤ δ₀ := by
      have heq : u / (r : ℝ) + lam = -(u / a - lam) := by
        rw [← hneg]
        field_simp
        ring
      rw [heq, abs_neg]
      exact hvel.trans hdδ₀
    have hdl := hdatum u hcone
    have hdf : Real.exp (lam * u - (η / 2) * a) ≤ (f ⟨r, r.property.le⟩ u : ℝ) := by
      have hh := Real.exp_le_exp.mpr hdl
      rw [Real.exp_log (f ⟨r, r.property.le⟩ u).property] at hh
      exact hh
    have hg := hgreen a t x (u / a) haA ht hx hvel hrt'
    have hu' : a * (u / a) = u := by field_simp
    simp only [hu', hneg, tiltedVelocityIntegrand] at hg
    have hp := tiltedVelocityIntegrand_pos g 0 r t x u hrt
    simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hp
    have htlt := mul_le_mul_of_nonneg_right hg (Real.exp_nonneg (-(η / 2) * a))
    have hdf' := mul_le_mul_of_nonneg_left hdf hp.le
    have heq : (green g.1 r u t x hrt * Real.exp (lam * u)) *
        Real.exp (-(η / 2) * a) =
        green g.1 r u t x hrt * Real.exp (lam * u - (η / 2) * a) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    change _ ≤ (green g.1 r u t x hrt * Real.exp (lam * u)) * Real.exp (-(η / 2) * a) at htlt
    rw [heq] at htlt
    exact htlt.trans hdf'
  have hsmall := hi.mono_set hsub
  have hconst : IntegrableOn (fun _ : ℝ => K) (Icc (lam * a) (lam * a + 1)) volume :=
    integrableOn_const (by simp)
  have hcomp := setIntegral_mono_on hconst hsmall measurableSet_Icc hpoint
  have hconstval : (∫ _ in Icc (lam * a) (lam * a + 1), K) = K := by
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith : lam * a ≤ lam * a + 1)]
    simp only [smul_eq_mul]
    ring
  rw [hconstval] at hcomp
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc ((lam - δ) * a) ((lam + δ) * a))]
      (fun u => green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ)) := by
    filter_upwards [] with u
    have hp := tiltedVelocityIntegrand_pos g 0 r t x u hrt
    simp only [tiltedVelocityIntegrand, zero_mul, Real.exp_zero, mul_one] at hp
    exact mul_nonneg hp.le (f ⟨r, r.property.le⟩ u).property.le
  have hmono := setIntegral_mono_set hi hnonneg (Filter.Eventually.of_forall hsub)
  -- The unit interval has mass one and the two error budgets add to η.
  have hexp : Real.exp ((lam ^ 2 / 2 - 1 / 24 - η) * a) = K := by
    dsimp [K]
    rw [← Real.exp_add]
    congr 1
    ring
  change Real.exp ((lam ^ 2 / 2 - 1 / 24 - η) * a) ≤ _
  rw [hexp]
  exact hcomp.trans hmono

/-- The central source cone carries the expected exponential mass uniformly
for compact terminal coordinates. Source: pr:buslim(b), Zf-bnd1/Zf-bnd2,
and l2p-bnds, with the KM-E12/KM-E13 envelope repairs. -/
theorem line_central_mass (g : PositiveGreenFunction)
    (hshape : Filter.Tendsto (greenExpandingBoxError g 1) Filter.atTop (nhds 0))
    (f : InitialDatum) (lam : ℝ) (hf : f ∈ initialDataClass lam)
    (δ C η : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ r : NegativeReal in negativeInfinity, ∀ t x : ℝ, |t| ≤ C → |x| ≤ C →
      ∀ hrt : (r : ℝ) < t,
        IntegrableOn (fun u => green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ))
          (Icc ((lam - δ) * |(r : ℝ)|) ((lam + δ) * |(r : ℝ)|)) volume ∧
        Real.exp ((lam ^ 2 / 2 - 1 / 24 - η) * |(r : ℝ)|) ≤
          ∫ u in Icc ((lam - δ) * |(r : ℝ)|) ((lam + δ) * |(r : ℝ)|),
            green g.1 r u t x hrt * (f ⟨r, r.property.le⟩ u : ℝ) := by
  -- The two class envelopes cover zero and nonzero slopes.
  by_cases hlam : lam = 0
  · subst lam
    simpa only [zero_sub, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
      line_central_mass_zero g hshape f hf δ C η hδ hC hη
  · exact line_central_mass_nonzero g hshape f lam hf hlam δ C η hδ hC hη

end KPZErgodicity
