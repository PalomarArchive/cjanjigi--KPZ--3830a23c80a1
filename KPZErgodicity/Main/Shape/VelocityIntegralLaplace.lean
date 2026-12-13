module
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import GaussianAnalysis.Estimates.QuadraticLaplace
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
namespace KPZErgodicity

open Set MeasureTheory
/-- The velocity interval is open, including when either endpoint is infinite (KM-E4). -/
theorem isOpen_velocityInterval (I : VelocityInterval) : IsOpen (velocityInterval I) := by
  -- It is the preimage of an open extended-real interval.
  change IsOpen (((↑) : ℝ → EReal) ⁻¹' Set.Ioo I.1.1 I.1.2)
  exact isOpen_Ioo.preimage continuous_coe_real_ereal
/-- The velocity interval is measurable (KM-E4). -/
theorem measurableSet_velocityInterval (I : VelocityInterval) : MeasurableSet (velocityInterval I) := by
  -- Openness gives Borel measurability.
  exact (isOpen_velocityInterval I).measurableSet
/-- Strictly ordered extended-real endpoints contain a real velocity (KM-E4). -/
theorem velocityInterval_nonempty (I : VelocityInterval) : (velocityInterval I).Nonempty := by
  -- Real numbers are order dense in the extended reals.
  obtain ⟨v, hv₁, hv₂⟩ := EReal.exists_between_coe_real I.2
  exact ⟨v, hv₁, hv₂⟩
/-- The interval rate is bounded above by `GaussianAnalysis.quadratic_le_max` (KM-E4). -/
theorem bddAbove_integralQuadraticRate (mu : ℝ) (I : VelocityInterval) :
    BddAbove (integralQuadraticRate mu '' velocityInterval I) := by
  -- The standard quadratic maximum bounds the rate on the real line.
  refine ⟨mu ^ 2 / 2, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  have h := GaussianAnalysis.quadratic_le_max (a := (1 / 2 : ℝ)) (by norm_num) mu v
  dsimp [integralQuadraticRate]
  nlinarith [sq_nonneg v]
/-- Every velocity rate is at most the interval supremum (KM-E4). -/
theorem integralQuadraticRate_le_velocityIntervalRate (mu : ℝ) (I : VelocityInterval)
    {v : ℝ} (hv : v ∈ velocityInterval I) :
    integralQuadraticRate mu v ≤ velocityIntervalRate mu I := by
  -- The bound follows from the defining supremum.
  exact le_csSup (bddAbove_integralQuadraticRate mu I) ⟨v, hv, rfl⟩
/-- A positive-length compact interval lies near the supremum of the rate (KM-E4). -/
theorem exists_compact_velocityInterval_rate (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ velocityInterval I ∧
      ∀ v ∈ Icc l r, velocityIntervalRate mu I - eps < integralQuadraticRate mu v := by
  -- The defining supremum supplies a point strictly above the desired level.
  have hne : (integralQuadraticRate mu '' velocityInterval I).Nonempty :=
    (velocityInterval_nonempty I).image _
  have hlt : velocityIntervalRate mu I - eps < velocityIntervalRate mu I := by linarith
  obtain ⟨_, ⟨v, hv, rfl⟩, hq⟩ :=
    exists_lt_of_lt_csSup hne hlt
  -- Continuity and openness preserve both strict inequalities nearby.
  have hc : Continuous (integralQuadraticRate mu) := by
    unfold integralQuadraticRate
    fun_prop
  have hopen : IsOpen (velocityInterval I ∩
      {v | velocityIntervalRate mu I - eps < integralQuadraticRate mu v}) :=
    (isOpen_velocityInterval I).inter (isOpen_lt continuous_const hc)
  have hmem : v ∈ velocityInterval I ∩
      {v | velocityIntervalRate mu I - eps < integralQuadraticRate mu v} := ⟨hv, hq⟩
  obtain ⟨l, r, _, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hopen.mem_nhds hmem)
  have hends : l < v ∧ v < r := Icc_mem_nhds_iff.mp hnhds
  refine ⟨l, r, hends.1.trans hends.2, ?_, ?_⟩
  · exact hsub.trans inter_subset_left
  · intro x hx
    exact (hsub hx).2
/-- A perturbed Gaussian majorant via `GaussianAnalysis.quadratic_le_max` (KM-E4). -/
theorem integralQuadraticRate_perturbed_le_gaussian (mu eta v : ℝ)
    (heta : eta ≤ 1 / 8) :
    integralQuadraticRate mu v + eta * (1 + v ^ 2) ≤
      2 * mu ^ 2 + 1 - v ^ 2 / 4 := by
  -- The standard quadratic maximum reserves a negative quadratic term.
  have hsq := GaussianAnalysis.quadratic_le_max (a := (1 / 8 : ℝ)) (by norm_num) mu v
  have heta' : eta * (1 + v ^ 2) ≤ (1 / 8 : ℝ) * (1 + v ^ 2) :=
    mul_le_mul_of_nonneg_right heta (by positivity)
  dsimp [integralQuadraticRate]
  norm_num at hsq; nlinarith [sq_nonneg v]
/-- The perturbation envelope is integrable on the whole real line (KM-E4). -/
theorem integrable_exp_integralQuadraticRate_perturbed (mu eta a : ℝ)
    (heta : eta ≤ 1 / 8) (ha : 0 < a) :
    Integrable (fun v : ℝ => Real.exp (a *
      (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) := by
  -- A fixed Gaussian times a constant dominates the envelope.
  have hg : Integrable (fun v : ℝ => Real.exp (a * (2 * mu ^ 2 + 1)) *
      Real.exp (-(a / 4) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 4)).const_mul _
  apply hg.mono' (by
    have hc : Continuous (fun v : ℝ => Real.exp (a *
        (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) := by
      unfold integralQuadraticRate
      fun_prop
    exact hc.aestronglyMeasurable)
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := integralQuadraticRate_perturbed_le_gaussian mu eta v heta
  nlinarith
/-- A measurable nonnegative function below the perturbation envelope is integrable
on the velocity interval (KM-E4). -/
theorem integrableOn_of_velocityInterval_upper (mu eta a : ℝ) (I : VelocityInterval)
    (heta : eta ≤ 1 / 8) (ha : 0 < a) (f : ℝ → ℝ) (hf : Measurable f)
    (hnonneg : ∀ v ∈ velocityInterval I, 0 ≤ f v)
    (hupper : ∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
      (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) :
    IntegrableOn f (velocityInterval I) := by
  -- Restriction preserves integrability of the whole-line envelope.
  apply (integrable_exp_integralQuadraticRate_perturbed mu eta a heta ha).integrableOn.mono'
    hf.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem (measurableSet_velocityInterval I)] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg v hv)]
  exact hupper v hv
/-- Outside a compact window the perturbed rate has a strictly decaying Gaussian
margin below the interval rate, uniformly in the perturbation (KM-E4). -/
theorem exists_velocityInterval_gaussian_tail (mu : ℝ) (I : VelocityInterval) :
    ∃ R : ℝ, 0 < R ∧ ∀ eta v : ℝ, eta ≤ 1 / 8 → R ≤ |v| →
      integralQuadraticRate mu v + eta * (1 + v ^ 2) ≤
        velocityIntervalRate mu I - 1 - v ^ 2 / 8 := by
  -- Choose the window so the quadratic beats the constant offset.
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ)
    (8 * (2 * mu ^ 2 + 1 - velocityIntervalRate mu I + 1)))
  refine ⟨n, ?_, ?_⟩
  · have := lt_of_le_of_lt (le_max_left (1 : ℝ) _) hn
    linarith
  · intro eta v heta hv
    have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    have hn2 : 8 * (2 * mu ^ 2 + 1 - velocityIntervalRate mu I + 1) < n :=
      lt_of_le_of_lt (le_max_right _ _) hn
    have habs : 0 ≤ |v| := abs_nonneg _
    have habssq : |v| ^ 2 = v ^ 2 := sq_abs v
    have hv2 : (n : ℝ) ≤ v ^ 2 := by nlinarith [sq_nonneg (|v| - 1)]
    have hq := integralQuadraticRate_perturbed_le_gaussian mu eta v heta
    linarith
/-- On a fixed compact window, a small perturbation is uniformly small (KM-E4). -/
theorem exists_small_velocity_perturbation (R eps : ℝ) (heps : 0 < eps) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 / 8 ∧
      ∀ v : ℝ, |v| ≤ |R| → eta * (1 + v ^ 2) ≤ eps := by
  -- Choose the perturbation after the compact window.
  let eta : ℝ := min (1 / 8) (eps / (1 + R ^ 2))
  have hden : 0 < 1 + R ^ 2 := by positivity
  have heta : 0 < eta := lt_min (by norm_num) (div_pos heps hden)
  refine ⟨eta, heta, min_le_left _ _, ?_⟩
  intro v hv
  have hsq : v ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_abs v, sq_abs R, abs_nonneg v, abs_nonneg R]
  calc
    eta * (1 + v ^ 2) ≤ eta * (1 + R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) heta.le
    _ ≤ (eps / (1 + R ^ 2)) * (1 + R ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
    _ = eps := div_mul_cancel₀ eps (ne_of_gt hden)
/-- A compact interior lower bound gives a nonnegative extended-integral bound
without an integrability hypothesis (KM-E4). -/
theorem velocityInterval_lintegral_ge_of_compact_lower (I : VelocityInterval)
    (l r c : ℝ) (hc : 0 ≤ c) (hsub : Icc l r ⊆ velocityInterval I)
    (f : ℝ → ℝ) (hf : ∀ v ∈ Icc l r, c ≤ f v) :
    ENNReal.ofReal (c * (r - l)) ≤
      ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v) := by
  -- Integrate the constant lower bound on the compact subinterval.
  calc
    ENNReal.ofReal (c * (r - l)) = ∫⁻ _ in Icc l r, ENNReal.ofReal c := by
      rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hc]
    _ ≤ ∫⁻ v in Icc l r, ENNReal.ofReal (f v) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact ENNReal.ofReal_le_ofReal (hf v hv)
    _ ≤ ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v) :=
      lintegral_mono_set hsub
/-- A nonnegative extended-integral lower bound transfers to the real integral
when the upper envelope supplies integrability (KM-E4). -/
theorem velocityInterval_integral_ge_of_lintegral_lower (I : VelocityInterval)
    (f : ℝ → ℝ) (hf : IntegrableOn f (velocityInterval I))
    (hnonneg : ∀ v ∈ velocityInterval I, 0 ≤ f v) (c : ℝ)
    (hlower : ENNReal.ofReal c ≤
      ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v)) :
    c ≤ ∫ v in velocityInterval I, f v := by
  -- Integrability identifies the two integrals, and nonnegativity removes ofReal.
  have hnn : 0 ≤ᵐ[volume.restrict (velocityInterval I)] f := by
    filter_upwards [ae_restrict_mem (measurableSet_velocityInterval I)] with v hv
    exact hnonneg v hv
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnn] at hlower
  by_cases hc : 0 ≤ c
  · exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)).mp hlower
  · exact le_trans (le_of_not_ge hc) (integral_nonneg_of_ae hnn)
/-- A single perturbation works on a near-optimal compact interval, on a larger
compact window, and on its Gaussian tail (KM-E4). -/
theorem exists_velocityInterval_laplace_windows (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta R l r : ℝ, 0 < eta ∧ eta ≤ 1 / 8 ∧ 0 < R ∧ l < r ∧
      Icc l r ⊆ velocityInterval I ∧
      (∀ v ∈ Icc l r, velocityIntervalRate mu I - eps <
        integralQuadraticRate mu v - eta * (1 + v ^ 2)) ∧
      (∀ v ∈ velocityInterval I, |v| ≤ R →
        integralQuadraticRate mu v + eta * (1 + v ^ 2) ≤
          velocityIntervalRate mu I + eps / 2) ∧
      (∀ v : ℝ, R ≤ |v| → integralQuadraticRate mu v + eta * (1 + v ^ 2) ≤
        velocityIntervalRate mu I - 1 - v ^ 2 / 8) := by
  -- Take a compact interval near the supremum and a window with a Gaussian tail.
  obtain ⟨l, r, hlr, hsub, hrate⟩ :=
    exists_compact_velocityInterval_rate mu I (eps / 2) (by positivity)
  obtain ⟨R₀, hR₀, htail⟩ := exists_velocityInterval_gaussian_tail mu I
  let R : ℝ := max R₀ (max |l| |r|)
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hlR : |l| ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hrR : |r| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := lt_of_lt_of_le hR₀ hR₀R
  -- Choose the perturbation only after the larger window is fixed.
  obtain ⟨eta, heta, heta8, hsmall⟩ :=
    exists_small_velocity_perturbation R (eps / 2) (by positivity)
  refine ⟨eta, R, l, r, heta, heta8, hR, hlr, hsub, ?_, ?_, ?_⟩
  · intro v hv
    have hvR : |v| ≤ |R| := by
      rw [abs_of_pos hR]
      apply abs_le.mpr
      have hll : -R ≤ l := by have := neg_abs_le l; linarith
      have hrr : r ≤ R := (le_abs_self r).trans hrR
      exact ⟨hll.trans hv.1, hv.2.trans hrr⟩
    have hs := hsmall v hvR
    have hq := hrate v hv
    linarith
  · intro v hv hvR
    have hs := hsmall v (by simpa [abs_of_pos hR] using hvR)
    have hq := integralQuadraticRate_le_velocityIntervalRate mu I hv
    linarith
  · intro v hv
    exact htail eta v heta8 (hR₀R.trans hv)
/-- The compact lower envelope gives the standalone extended-integral Laplace
lower bound for all sufficiently large scales (KM-E4). -/
theorem velocityInterval_lintegral_laplace_lower (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta l r L : ℝ, 0 < eta ∧ eta ≤ 1 / 8 ∧ l < r ∧ 0 < L ∧
      Icc l r ⊆ velocityInterval I ∧
      ∀ a : ℝ, L ≤ a → ∀ f : ℝ → ℝ,
        (∀ v ∈ Icc l r, Real.exp (a *
          (integralQuadraticRate mu v - eta * (1 + v ^ 2))) ≤ f v) →
        ENNReal.ofReal (Real.exp (a * (velocityIntervalRate mu I - eps))) ≤
          ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v) := by
  -- Reserve half the error on a positive-length compact interval.
  obtain ⟨eta, _, l, r, heta, heta8, _, hlr, hsub, hq, _, _⟩ :=
    exists_velocityInterval_laplace_windows mu I (eps / 2) (by positivity)
  let L : ℝ := max 1 (2 * |Real.log (r - l)| / eps)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨eta, l, r, L, heta, heta8, hlr, hL, hsub, ?_⟩
  intro a ha f hf
  have ha0 : 0 ≤ a := (le_of_lt hL).trans ha
  have hlen : 0 < r - l := sub_pos.mpr hlr
  -- The logarithm of the interval length is absorbed by the remaining error.
  have hscale : 2 * |Real.log (r - l)| / eps ≤ a :=
    (le_max_right _ _).trans ha
  have hlog : -a * (eps / 2) ≤ Real.log (r - l) := by
    have hh : 2 * |Real.log (r - l)| ≤ a * eps := (div_le_iff₀ heps).mp hscale
    have habs := neg_abs_le (Real.log (r - l))
    linarith
  have hexp : Real.exp (a * (velocityIntervalRate mu I - eps)) ≤
      Real.exp (a * (velocityIntervalRate mu I - eps / 2)) * (r - l) := by
    calc
      _ ≤ Real.exp (a * (velocityIntervalRate mu I - eps / 2) +
          Real.log (r - l)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = _ := by rw [Real.exp_add, Real.exp_log hlen]
  have hconstant : ∀ v ∈ Icc l r,
      Real.exp (a * (velocityIntervalRate mu I - eps / 2)) ≤ f v := by
    intro v hv
    apply le_trans _ (hf v hv)
    apply Real.exp_le_exp.mpr
    have hvq := hq v hv
    have : velocityIntervalRate mu I - eps / 2 ≤
        integralQuadraticRate mu v - eta * (1 + v ^ 2) := by linarith
    exact mul_le_mul_of_nonneg_left this ha0
  exact (ENNReal.ofReal_le_ofReal hexp).trans
    (velocityInterval_lintegral_ge_of_compact_lower I l r _
      (Real.exp_pos _).le hsub f hconstant)
/-- Integrating a compact constant bound and a Gaussian tail gives a finite
whole-line majorant (KM-E4). -/
theorem velocityInterval_integral_le_compact_gaussian (I : VelocityInterval)
    (f : ℝ → ℝ) (hf : IntegrableOn f (velocityInterval I))
    (R c d : ℝ) (hR : 0 ≤ R) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcompact : ∀ v ∈ velocityInterval I, |v| ≤ R → f v ≤ c)
    (htail : ∀ v ∈ velocityInterval I, R < |v| →
      f v ≤ d * Real.exp (-(1 / 8 : ℝ) * v ^ 2)) :
    Integrable (fun v : ℝ => Real.exp (-(1 / 8 : ℝ) * v ^ 2)) ∧
    (∫ v in velocityInterval I, f v) ≤
      (2 * R) * c + d * ∫ v : ℝ, Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
  refine ⟨integrable_exp_neg_mul_sq (by norm_num), ?_⟩
  let K : Set ℝ := Icc (-R) R
  let g : ℝ → ℝ := fun v => K.indicator (fun _ => c) v +
    d * Real.exp (-(1 / 8 : ℝ) * v ^ 2)
  -- The compact indicator and the fixed Gaussian are integrable.
  have hi : Integrable (K.indicator (fun _ : ℝ => c)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hg : Integrable (fun v : ℝ => d * Real.exp (-(1 / 8 : ℝ) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul d
  have hgi : Integrable g := hi.add hg
  have hgn : ∀ v, 0 ≤ g v := by
    intro v
    dsimp [g]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hc) _)
      (mul_nonneg hd (Real.exp_pos _).le)
  -- On the window use the constant; outside it use the Gaussian.
  have hfg : ∀ v ∈ velocityInterval I, f v ≤ g v := by
    intro v hv
    by_cases hvK : v ∈ K
    · have habs : |v| ≤ R := abs_le.mpr hvK
      have hc' := hcompact v hv habs
      dsimp [g]
      rw [Set.indicator_of_mem hvK]
      exact le_trans hc' (le_add_of_nonneg_right (mul_nonneg hd (Real.exp_pos _).le))
    · have habs : R < |v| := by
        have hnot : ¬ |v| ≤ R := by
          intro h
          exact hvK (abs_le.mp h)
        exact lt_of_not_ge hnot
      have ht := htail v hv habs
      dsimp [g]
      rw [Set.indicator_of_notMem hvK, zero_add]
      exact ht
  calc
    (∫ v in velocityInterval I, f v) ≤ ∫ v in velocityInterval I, g v :=
      setIntegral_mono_on hf hgi.integrableOn (measurableSet_velocityInterval I) hfg
    _ ≤ ∫ v, g v := setIntegral_le_integral hgi (ae_of_all _ hgn)
    _ = _ := by
      dsimp [g]
      rw [integral_add hi hg, integral_indicator_const c measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith : -R ≤ R), integral_const_mul]
      simp only [smul_eq_mul]
      ring
/-- The compact and Gaussian-tail estimates give a uniform prefactor for the
upper velocity integral (KM-E4). -/
theorem exists_velocityInterval_integral_upper_prefactor (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta C : ℝ, 0 < eta ∧ eta ≤ 1 / 8 ∧ 0 ≤ C ∧
      ∀ a : ℝ, 1 ≤ a → ∀ f : ℝ → ℝ, Measurable f →
        (∀ v ∈ velocityInterval I, 0 ≤ f v) →
        (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
          (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
        IntegrableOn f (velocityInterval I) ∧
        (∫ v in velocityInterval I, f v) ≤
          C * Real.exp (a * (velocityIntervalRate mu I + eps)) := by
  -- Fix the compact window, perturbation and Gaussian tail together.
  obtain ⟨eta, R, _, _, heta, heta8, hR, _, _, _, hcompact, htail⟩ :=
    exists_velocityInterval_laplace_windows mu I (2 * eps) (by positivity)
  let G : ℝ := ∫ v : ℝ, Real.exp (-(1 / 8 : ℝ) * v ^ 2)
  have hG : 0 ≤ G := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨eta, 2 * R + G, heta, heta8, by positivity, ?_⟩
  intro a ha f hf hn hu
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hfi := integrableOn_of_velocityInterval_upper mu eta a I heta8 ha0 f hf hn hu
  refine ⟨hfi, ?_⟩
  -- On the compact part the interval supremum controls the envelope.
  have hcompact' : ∀ v ∈ velocityInterval I, |v| ≤ R →
      f v ≤ Real.exp (a * (velocityIntervalRate mu I + eps)) := by
    intro v hv hvR
    refine (hu v hv).trans (Real.exp_le_exp.mpr ?_)
    have h := hcompact v hv hvR
    have hm := mul_le_mul_of_nonneg_left h ha0.le
    nlinarith
  -- On the tail retain a fixed Gaussian, independent of the scale.
  have htail' : ∀ v ∈ velocityInterval I, R < |v| →
      f v ≤ Real.exp (a * (velocityIntervalRate mu I + eps)) *
        Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
    intro v hv hvR
    refine (hu v hv).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := htail v hvR.le
    have hm := mul_le_mul_of_nonneg_left h ha0.le
    have hs := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg v)
    have he := mul_nonneg ha0.le heps.le
    nlinarith
  -- Integrate both regions and combine their fixed coefficients.
  have hb := velocityInterval_integral_le_compact_gaussian I f hfi R
    (Real.exp (a * (velocityIntervalRate mu I + eps)))
    (Real.exp (a * (velocityIntervalRate mu I + eps))) hR.le
    (Real.exp_pos _).le (Real.exp_pos _).le hcompact' htail'
  have hb := hb.2
  dsimp [G] at *
  nlinarith
/-- The perturbation-stable upper Laplace bound on any velocity interval (KM-E4). -/
theorem velocityInterval_integral_laplace_upper (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta L : ℝ, 0 < eta ∧ eta ≤ 1 / 8 ∧ 0 < L ∧
      ∀ a : ℝ, L ≤ a → ∀ f : ℝ → ℝ, Measurable f →
        (∀ v ∈ velocityInterval I, 0 ≤ f v) →
        (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
          (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
        IntegrableOn f (velocityInterval I) ∧
        (∫ v in velocityInterval I, f v) ≤
          Real.exp (a * (velocityIntervalRate mu I + eps)) := by
  -- Reserve half the error to absorb the fixed prefactor.
  obtain ⟨eta, C, heta, heta8, _, hbound⟩ :=
    exists_velocityInterval_integral_upper_prefactor mu I (eps / 2) (by positivity)
  let L : ℝ := max 1 (2 * C / eps)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨eta, L, heta, heta8, hL, ?_⟩
  intro a ha f hf hn hu
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  obtain ⟨hfi, hfi_bound⟩ := hbound a ha1 f hf hn hu
  refine ⟨hfi, ?_⟩
  have hscale : 2 * C / eps ≤ a := (le_max_right _ _).trans ha
  have hCexp : C ≤ Real.exp (a * (eps / 2)) := by
    have hmul : 2 * C ≤ a * eps := (div_le_iff₀ heps).mp hscale
    have hexp := Real.add_one_le_exp (a * (eps / 2))
    linarith
  calc
    (∫ v in velocityInterval I, f v) ≤
        C * Real.exp (a * (velocityIntervalRate mu I + eps / 2)) := hfi_bound
    _ ≤ Real.exp (a * (eps / 2)) *
        Real.exp (a * (velocityIntervalRate mu I + eps / 2)) :=
      mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le
    _ = Real.exp (a * (velocityIntervalRate mu I + eps)) := by
      rw [← Real.exp_add]
      congr 1
      ring
/-- One perturbation and one compact interval give both Laplace bounds; the
lower bound is independent in the nonnegative extended integral (KM-E4). -/
theorem velocityInterval_laplace_bounds (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta l r L : ℝ, 0 < eta ∧ l < r ∧ 0 < L ∧ Icc l r ⊆ velocityInterval I ∧
      ∀ a : ℝ, L ≤ a →
        (∀ f : ℝ → ℝ, Measurable f → (∀ v ∈ velocityInterval I, 0 ≤ f v) →
          (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
            (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
          IntegrableOn f (velocityInterval I) ∧
            (∫ v in velocityInterval I, f v) ≤
              Real.exp (a * (velocityIntervalRate mu I + eps))) ∧
        (∀ f : ℝ → ℝ,
          (∀ v ∈ Icc l r, Real.exp (a *
            (integralQuadraticRate mu v - eta * (1 + v ^ 2))) ≤ f v) →
          ENNReal.ofReal (Real.exp (a * (velocityIntervalRate mu I - eps))) ≤
            ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v)) := by
  -- Take the smaller of the independently admissible perturbations.
  obtain ⟨etaU, LU, hU, _, hLU, hupper⟩ :=
    velocityInterval_integral_laplace_upper mu I eps heps
  obtain ⟨etaD, l, r, LD, hD, _, hlr, hLD, hsub, hlower⟩ :=
    velocityInterval_lintegral_laplace_lower mu I eps heps
  let eta := min etaU etaD
  let L := max LU LD
  have heta : 0 < eta := lt_min hU hD
  have hL : 0 < L := lt_of_lt_of_le hLU (le_max_left _ _)
  refine ⟨eta, l, r, L, heta, hlr, hL, hsub, ?_⟩
  intro a ha
  have ha0 : 0 ≤ a := (le_of_lt hL).trans ha
  constructor
  · intro f hf hn hu
    apply hupper a ((le_max_left _ _).trans ha) f hf hn
    intro v hv
    refine (hu v hv).trans (Real.exp_le_exp.mpr ?_)
    have hmul : eta * (1 + v ^ 2) ≤ etaU * (1 + v ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul) ha0
  · intro f hf
    apply hlower a ((le_max_right _ _).trans ha) f
    intro v hv
    refine (Real.exp_le_exp.mpr ?_).trans (hf v hv)
    have hmul : eta * (1 + v ^ 2) ≤ etaD * (1 + v ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hmul _) ha0
/-- The velocity-scaled upper integral has the same exponential rate (KM-E4). -/
theorem velocityInterval_scaled_integral_laplace_upper (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta L : ℝ, 0 < eta ∧ 0 < L ∧
      ∀ a : ℝ, L ≤ a → ∀ f : ℝ → ℝ, Measurable f →
        (∀ v ∈ velocityInterval I, 0 ≤ f v) →
        (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
          (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
        IntegrableOn f (velocityInterval I) ∧
        a * (∫ v in velocityInterval I, f v) ≤
          Real.exp (a * (velocityIntervalRate mu I + eps)) := by
  -- The unscaled estimate spends half the error; log a / a tends to zero.
  obtain ⟨eta, L₀, heta, _, hL₀, hupper⟩ :=
    velocityInterval_integral_laplace_upper mu I (eps / 2) (by positivity)
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x < eps / 2 :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let L := max L₀ (max 1 M)
  have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left _ _)
  refine ⟨eta, L, heta, hL, ?_⟩
  intro a ha f hf hn hu
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have haM : M ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have hlog : Real.log a ≤ a * (eps / 2) := by
    have h := (div_lt_iff₀ ha0).mp (hM a haM)
    nlinarith
  obtain ⟨hfi, hbound⟩ := hupper a ((le_max_left _ _).trans ha) f hf hn hu
  refine ⟨hfi, ?_⟩
  calc
    a * (∫ v in velocityInterval I, f v) ≤
        a * Real.exp (a * (velocityIntervalRate mu I + eps / 2)) :=
      mul_le_mul_of_nonneg_left hbound ha0.le
    _ = Real.exp (Real.log a + a * (velocityIntervalRate mu I + eps / 2)) := by
      rw [Real.exp_add, Real.exp_log ha0]
    _ ≤ Real.exp (a * (velocityIntervalRate mu I + eps)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
/-- When both envelopes hold, the extended lower estimate becomes a real
Bochner-integral estimate, with integrability supplied by the upper envelope (KM-E4). -/
theorem velocityInterval_integral_laplace_lower_of_upper (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta l r L : ℝ, 0 < eta ∧ l < r ∧ 0 < L ∧ Icc l r ⊆ velocityInterval I ∧
      ∀ a : ℝ, L ≤ a → ∀ f : ℝ → ℝ, Measurable f →
        (∀ v ∈ velocityInterval I, 0 ≤ f v) →
        (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
          (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
        (∀ v ∈ Icc l r, Real.exp (a *
          (integralQuadraticRate mu v - eta * (1 + v ^ 2))) ≤ f v) →
        IntegrableOn f (velocityInterval I) ∧
          Real.exp (a * (velocityIntervalRate mu I - eps)) ≤
            ∫ v in velocityInterval I, f v := by
  -- The common perturbation supplies integrability and the extended lower bound.
  obtain ⟨eta, l, r, L, heta, hlr, hL, hsub, hbounds⟩ :=
    velocityInterval_laplace_bounds mu I eps heps
  refine ⟨eta, l, r, L, heta, hlr, hL, hsub, ?_⟩
  intro a ha f hf hn hu hl
  obtain ⟨hupper, hlower⟩ := hbounds a ha
  obtain ⟨hfi, _⟩ := hupper f hf hn hu
  exact ⟨hfi, velocityInterval_integral_ge_of_lintegral_lower I f hfi hn _ (hlower f hl)⟩
/-- A common perturbation gives both unscaled and velocity-scaled Laplace
estimates, with an independent extended-integral lower bound (KM-E4). -/
theorem velocityInterval_scaled_laplace_bounds (mu : ℝ) (I : VelocityInterval)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta l r L : ℝ, 0 < eta ∧ l < r ∧ 0 < L ∧ Icc l r ⊆ velocityInterval I ∧
      ∀ a : ℝ, L ≤ a →
        (∀ f : ℝ → ℝ, Measurable f → (∀ v ∈ velocityInterval I, 0 ≤ f v) →
          (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
            (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
          IntegrableOn f (velocityInterval I) ∧
          (∫ v in velocityInterval I, f v) ≤ Real.exp (a * (velocityIntervalRate mu I + eps)) ∧
          a * (∫ v in velocityInterval I, f v) ≤ Real.exp (a * (velocityIntervalRate mu I + eps))) ∧
        (∀ f : ℝ → ℝ, (∀ v ∈ Icc l r, Real.exp (a *
            (integralQuadraticRate mu v - eta * (1 + v ^ 2))) ≤ f v) →
          ENNReal.ofReal (Real.exp (a * (velocityIntervalRate mu I - eps))) ≤
            ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v) ∧
          ENNReal.ofReal (Real.exp (a * (velocityIntervalRate mu I - eps))) ≤
            ENNReal.ofReal a * ∫⁻ v in velocityInterval I, ENNReal.ofReal (f v) ∧
          (Measurable f → (∀ v ∈ velocityInterval I, 0 ≤ f v) →
            (∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
              (integralQuadraticRate mu v + eta * (1 + v ^ 2)))) →
            IntegrableOn f (velocityInterval I) ∧
            Real.exp (a * (velocityIntervalRate mu I - eps)) ≤
              a * ∫ v in velocityInterval I, f v)) := by
  -- Shrink the independently chosen perturbations and enlarge the threshold.
  obtain ⟨u, U, hu, hU, hupper⟩ := velocityInterval_scaled_integral_laplace_upper mu I eps heps
  obtain ⟨d, l, r, D, hd, _, hlr, hD, hsub, hlower⟩ :=
    velocityInterval_lintegral_laplace_lower mu I eps heps
  let eta := min u d
  let L := max 1 (max U D)
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨eta, l, r, L, lt_min hu hd, hlr, hL, hsub, ?_⟩
  intro a ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha0 : 0 ≤ a := by linarith
  have haU : U ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have haD : D ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  constructor
  · intro f hf hn hup
    have hup' : ∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
        (integralQuadraticRate mu v + u * (1 + v ^ 2))) := by
      intro v hv
      refine (hup v hv).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) ha0
    obtain ⟨hfi, hscaled⟩ := hupper a haU f hf hn hup'
    have hnonneg : 0 ≤ ∫ v in velocityInterval I, f v := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_velocityInterval I)] with v hv
      exact hn v hv
    exact ⟨hfi, (by nlinarith), hscaled⟩
  · intro f hlow
    have hlow' : ∀ v ∈ Icc l r, Real.exp (a *
        (integralQuadraticRate mu v - d * (1 + v ^ 2))) ≤ f v := by
      intro v hv
      refine (Real.exp_le_exp.mpr ?_).trans (hlow v hv)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) _) ha0
    have h := hlower a haD f hlow'
    have haE : 1 ≤ ENNReal.ofReal a := by simpa using ENNReal.ofReal_le_ofReal ha1
    have hs := h.trans (le_mul_of_one_le_left' haE)
    refine ⟨h, hs, ?_⟩
    intro hf hn hup
    -- Transfer the scaled extended integral using upper-envelope integrability.
    have hup' : ∀ v ∈ velocityInterval I, f v ≤ Real.exp (a *
        (integralQuadraticRate mu v + u * (1 + v ^ 2))) := by
      intro v hv
      refine (hup v hv).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) ha0
    have hfi := (hupper a haU f hf hn hup').1
    have hnn : 0 ≤ᵐ[volume.restrict (velocityInterval I)] f := by
      filter_upwards [ae_restrict_mem (measurableSet_velocityInterval I)] with v hv
      exact hn v hv
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn, ← ENNReal.ofReal_mul ha0] at hs
    exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg ha0 (integral_nonneg_of_ae hnn))).mp hs⟩

end KPZErgodicity
end
