module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PathLaws.Queues.SimplexFormula
public import PathLaws.Brownian.TwoSided
public import PathLaws.Frozen.KH.QueueScaling.TemperatureProduct
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KH.QueueScaling.TTransform
public import PathLaws.Frozen.KH.QueueScaling.TTransformPinned
public import PathLaws.Frozen.KH.QueueScaling.TTransformPaths
public import PathLaws.Frozen.KH.QueueScaling.AddDriftPinned
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPinned
public import PathLaws.Frozen.KH.QueueScaling.ReanchorPaths

@[expose] public section

/-! # Scaling and reanchoring exponential queues

Source: H, Lemma 2.6, `lem:pQscaling`, `diff`, `Rscaling`, and
the proof of `thm:dist_invar`, item `itm:shinv`.
The guarded domain uses the approved minimal KH-E15 correction.
-/

open MeasureTheory Filter Topology Set
open scoped Pointwise

namespace PathLaws.Queues

/-- H, `Q400`: positive liminf is equivalent to an eventual positive linear bound. -/
theorem positive_liminf_iff_eventual_bound (f : ℝ → ℝ) :
    (0 : EReal) < liminf (fun x : ℝ => ((f x / x : ℝ) : EReal)) atBot ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atBot, f x ≤ c * x := by
  constructor
  · intro h
    obtain ⟨q, hq, n, hn⟩ := (positive_liminf_iff_linear_tail f).mp h
    exact ⟨q, Rat.cast_pos.mpr hq,
      (eventually_le_atBot (-((n : ℝ) + 1))).mono hn⟩
  · rintro ⟨c, hc, h⟩
    have htail : ∀ᶠ x in atBot, (c : EReal) ≤ ((f x / x : ℝ) : EReal) := by
      filter_upwards [h, eventually_lt_atBot (0 : ℝ)] with x hx hx0
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff_of_neg hx0).mpr hx)
    exact (EReal.coe_lt_coe_iff.mpr hc).trans_le (le_liminf_of_le (h := htail))

/-- H, `Q400`: a positive affine change of space and height preserves a left-tail bound. -/
theorem eventual_bound_affine (f : ℝ → ℝ) (u v b k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atBot, f x ≤ c * x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atBot, u * f (v * x + b) + k ≤ c * x := by
  obtain ⟨c, hc, ht⟩ := h
  have hspace : Tendsto (fun x : ℝ => v * x + b) atBot atBot :=
    tendsto_atBot_add_const_right _ b (tendsto_id.const_mul_atBot hv)
  refine ⟨u * c * v / 2, by positivity, ?_⟩
  have hcoef : 0 < u * c * v / 2 := by positivity
  filter_upwards [hspace.eventually ht,
    eventually_le_atBot (-(u * c * b + k) / (u * c * v / 2))] with x hx hxsmall
  have hm := (le_div_iff₀ hcoef).mp hxsmall
  have hf := mul_le_mul_of_nonneg_left hx hu.le
  nlinarith only [hf, hm]

/-- H, `Q400`: positive affine changes preserve the full extended-real liminf domain. -/
theorem positive_liminf_affine_iff (f : ℝ → ℝ) (u v b k : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (0 : EReal) < liminf (fun x : ℝ =>
      (((u * f (v * x + b) + k) / x : ℝ) : EReal)) atBot ↔
      (0 : EReal) < liminf (fun x : ℝ => ((f x / x : ℝ) : EReal)) atBot := by
  rw [positive_liminf_iff_eventual_bound, positive_liminf_iff_eventual_bound]
  constructor
  · intro h
    have hi := eventual_bound_affine (fun x => u * f (v * x + b) + k)
      u⁻¹ v⁻¹ (-v⁻¹ * b) (-u⁻¹ * k) (inv_pos.mpr hu) (inv_pos.mpr hv) h
    have heq : (fun x => u⁻¹ * (u * f (v * (v⁻¹ * x + -v⁻¹ * b) + b) + k) +
        -u⁻¹ * k) = f := by
      funext x
      have hx : v * (v⁻¹ * x + -v⁻¹ * b) + b = x := by field_simp; ring
      rw [hx]
      field_simp
      ring
    obtain ⟨c, hc, ht⟩ := hi
    refine ⟨c, hc, ht.mono (fun x hx => ?_)⟩
    simpa only [congrFun heq x] using hx
  · exact eventual_bound_affine f u v b k hu hv

/-- H, `diff`: a positive dilation takes an ordered simplex to the dilated simplex. -/
theorem smul_orderedSimplex (n : ℕ) (v y : ℝ) (hv : 0 < v) :
    v • orderedSimplex n y = orderedSimplex n (v * y) := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hv.ne']
  change (∀ i, v⁻¹ * z i < y) ∧
    (∀ i j, i < j → v⁻¹ * z j < v⁻¹ * z i) ↔
      (∀ i, z i < v * y) ∧ (∀ i j, i < j → z j < z i)
  simp only [← div_eq_inv_mul, div_lt_div_iff_of_pos_right hv, div_lt_iff₀ hv, mul_comm y]

/-- H, `lem:pQscaling`: scaling and a common drift preserve the minimal queue domain. -/
-- ERRATUM KH-E15: retain the full positive-liminf domain, including nonconvergent ratios.
theorem queue_domain_tTransform_provider (γ : PositiveTemperature) (α : ℝ) (B Y : PinnedPath) :
    queue_domain (tTransformPinned γ α B) (tTransformPinned γ α Y) ↔
      queue_domain B Y := by
  -- The common drift cancels, leaving positive scaling of space and height.
  have heq (x : ℝ) : tTransformPinned γ α Y x - tTransformPinned γ α B x =
      γ.1⁻¹ * (Y (γ.1 ^ 2 * x) - B (γ.1 ^ 2 * x)) + 0 := by
    change γ.1⁻¹ * Y (γ.1 ^ 2 * x) + α * x -
      (γ.1⁻¹ * B (γ.1 ^ 2 * x) + α * x) = _
    ring
  unfold queue_domain
  simp_rw [heq]
  simpa only [add_zero] using positive_liminf_affine_iff (fun x => Y x - B x)
    γ.1⁻¹ (γ.1 ^ 2) 0 0 (inv_pos.mpr γ.2) (sq_pos_of_pos γ.2)

/-- H, proof of `itm:shinv`: spatial reanchoring preserves the minimal queue domain. -/
-- ERRATUM KH-E15: reanchoring is asserted on the minimal positive-liminf domain.
theorem queue_domain_reanchor_provider (a : ℝ) (B Y : PinnedPath) :
    queue_domain (reanchorPinned a B) (reanchorPinned a Y) ↔ queue_domain B Y := by
  -- Translation changes the difference by a fixed additive constant.
  have heq (x : ℝ) : reanchorPinned a Y x - reanchorPinned a B x =
      1 * (Y (1 * x + a) - B (1 * x + a)) + (B a - Y a) := by
    change (Y (x + a) - Y a) - (B (x + a) - B a) = _
    simp only [one_mul]
    ring
  unfold queue_domain
  simp_rw [heq]
  exact positive_liminf_affine_iff (fun x => Y x - B x)
    1 1 a (B a - Y a) zero_lt_one zero_lt_one

/-- H, `lem:pQscaling`: the displayed transformed pair has a guarded queue input. -/
theorem exists_queueInput_tTransform (β γ : PositiveTemperature) (α : ℝ)
    (p : QueueInput β) :
    ∃ p' : QueueInput (temperatureProduct β γ),
      p'.1 = (tTransformPinned γ α p.1.1, tTransformPinned γ α p.1.2) := by
  have hdom := (queue_domain_tTransform_provider γ α p.1.1 p.1.2).mpr p.2.1
  let p' : QueueInput (temperatureProduct β γ) :=
    ⟨(tTransformPinned γ α p.1.1, tTransformPinned γ α p.1.2), hdom,
      queue_integrals_of_domain_provider _ _ _ hdom⟩
  exact ⟨p', rfl⟩

/-- H, proof of `itm:shinv`: the displayed reanchored pair has a guarded queue input. -/
theorem exists_queueInput_reanchor (β : PositiveTemperature) (a : ℝ) (p : QueueInput β) :
    ∃ p' : QueueInput β, p'.1 = (reanchorPinned a p.1.1, reanchorPinned a p.1.2) := by
  have hdom := (queue_domain_reanchor_provider a p.1.1 p.1.2).mpr p.2.1
  let p' : QueueInput β :=
    ⟨(reanchorPinned a p.1.1, reanchorPinned a p.1.2), hdom,
      queue_integrals_of_domain_provider _ _ _ hdom⟩
  exact ⟨p', rfl⟩

/-- H, `measmap`: the path and finite-vector scaling maps are Borel measurable. -/
-- ERRATUM KH-E16: state measurability before using these transformations on laws.
theorem tTransform_measurable_provider (γ : PositiveTemperature) (α : ℝ) (n : ℕ) :
    Measurable (tTransform γ α) ∧ Measurable (tTransformPinned γ α) ∧
      Measurable (tTransformPaths γ α (n := n)) := by
  -- Continuous evaluations identify the Borel structure of continuous-path space.
  have ht : Measurable (tTransform γ α) := ContinuousMap.measurable_iff_eval.mpr (fun x =>
    measurable_const.mul (ContinuousMap.measurable_eval (γ.1 ^ 2 * x)) |>.add measurable_const)
  have hp : Measurable (tTransformPinned γ α) :=
    (ht.comp measurable_subtype_coe).subtype_mk
  exact ⟨ht, hp, measurable_pi_iff.mpr (fun i => hp.comp (measurable_pi_apply i))⟩

/-- H, proof of `itm:shinv`: pinned and finite-vector reanchoring are Borel measurable. -/
-- ERRATUM KH-E16: reanchoring acts measurably on the path-law carrier.
theorem reanchor_measurable_provider (a : ℝ) (n : ℕ) :
    Measurable (reanchorPinned a) ∧ Measurable (reanchorPaths a (n := n)) := by
  -- Restrict the existing continuous reanchoring map and take finite products.
  have hp : Measurable (reanchorPinned a) :=
    ((PathLaws.continuous_reanchorPath_provider a).measurable.comp
      measurable_subtype_coe).subtype_mk
  exact ⟨hp, measurable_pi_iff.mpr (fun i => hp.comp (measurable_pi_apply i))⟩

/-- H, `lem:pQscaling`: change variables in the workload integral. -/
theorem queueIntegral_tTransform (β γ : PositiveTemperature) (α : ℝ)
    (p : QueueInput β) (p' : QueueInput (temperatureProduct β γ))
    (hp' : p'.1 = (tTransformPinned γ α p.1.1, tTransformPinned γ α p.1.2)) (y : ℝ) :
    queueIntegral (temperatureProduct β γ) p' y =
      (γ.1 ^ 2)⁻¹ * queueIntegral β p (γ.1 ^ 2 * y) := by
  have hkernel (x : ℝ) : queueKernel (temperatureProduct β γ) p'.1.1 p'.1.2 y x =
      queueKernel β p.1.1 p.1.2 (γ.1 ^ 2 * y) (γ.1 ^ 2 * x) := by
    simp only [hp', queueKernel, increment, temperatureProduct, tTransformPinned,
      tTransform, ContinuousMap.coe_mk]
    congr 1
    field_simp [γ.2.ne']
    ring
  -- The Jacobian is independent of the terminal point.
  unfold queueIntegral
  simp_rw [hkernel]
  have heq : (Set.Iic y).indicator
      (fun x => queueKernel β p.1.1 p.1.2 (γ.1 ^ 2 * y) (γ.1 ^ 2 * x)) =
      fun x => (Set.Iic (γ.1 ^ 2 * y)).indicator
        (queueKernel β p.1.1 p.1.2 (γ.1 ^ 2 * y)) (γ.1 ^ 2 * x) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_Iic,
      mul_le_mul_iff_right₀ (sq_pos_of_pos γ.2)]
  rw [← integral_indicator measurableSet_Iic, heq, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos γ.2)), smul_eq_mul,
    integral_indicator measurableSet_Iic]

/-- H, `diff`, `Rscaling`: the common Jacobian cancels in normalized workload differences. -/
theorem q_sub_q_tTransform (β γ : PositiveTemperature) (α : ℝ)
    (p : QueueInput β) (p' : QueueInput (temperatureProduct β γ))
    (hp' : p'.1 = (tTransformPinned γ α p.1.1, tTransformPinned γ α p.1.2)) (y : ℝ) :
    q (temperatureProduct β γ) p' y - q (temperatureProduct β γ) p' 0 =
      γ.1⁻¹ * (q β p (γ.1 ^ 2 * y) - q β p 0) := by
  have hj : (γ.1 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ γ.2.ne')
  have hIy : queueIntegral β p (γ.1 ^ 2 * y) ≠ 0 := (p.2.2 _).1.2.ne'
  have hI0 : queueIntegral β p 0 ≠ 0 := (p.2.2 0).1.2.ne'
  unfold q
  rw [queueIntegral_tTransform β γ α p p' hp' y,
    queueIntegral_tTransform β γ α p p' hp' 0, mul_zero,
    Real.log_mul hj hIy, Real.log_mul hj hI0]
  change (β.1 * γ.1)⁻¹ * _ - (β.1 * γ.1)⁻¹ * _ = _
  rw [mul_inv_rev]
  ring

/-- H, `diff` for two inputs: `T_{γ,α} D_β = D_{βγ} T^2_{γ,α}`.
The graph conclusion includes admissibility and all transformed integral guards. -/
theorem is_d_tTransform_provider (β γ : PositiveTemperature) (α : ℝ) (B Y D : PinnedPath)
    (hD : is_d β B Y D) :
    is_d (temperatureProduct β γ) (tTransformPinned γ α B)
      (tTransformPinned γ α Y) (tTransformPinned γ α D) := by
  obtain ⟨p, hp, hd⟩ := hD
  obtain ⟨p', hpair⟩ := exists_queueInput_tTransform β γ α p
  have hp' : p'.1 = (tTransformPinned γ α B, tTransformPinned γ α Y) := by
    rw [hpair, hp]
  refine ⟨p', hp', fun y => ?_⟩
  rw [d, congrArg Prod.snd hp']
  -- Substitute the two-input formula and cancel the endpoint-independent Jacobian.
  have hq := q_sub_q_tTransform β γ α p p' hpair y
  change γ.1⁻¹ * D (γ.1 ^ 2 * y) + α * y =
    tTransformPinned γ α Y y + q (temperatureProduct β γ) p' y -
      q (temperatureProduct β γ) p' 0
  rw [hd]
  dsimp [d]
  rw [show p.1.2 = Y from congrArg Prod.snd hp]
  change _ = γ.1⁻¹ * Y (γ.1 ^ 2 * y) + α * y + _ - _
  linarith only [hq]

/-- H, `diff`: scaling the inputs scales every exponential simplex weight. -/
theorem simplexWeight_tTransform (β γ : PositiveTemperature) (α : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (x : Fin n → ℝ) :
    simplexWeight (temperatureProduct β γ) (tTransformPaths γ α Y) x =
      simplexWeight β Y ((γ.1 ^ 2) • x) := by
  unfold simplexWeight
  apply Finset.prod_congr rfl
  intro i _
  change Real.exp ((β.1 * γ.1) *
    ((γ.1⁻¹ * Y i.succ (γ.1 ^ 2 * x i) + α * x i) -
      (γ.1⁻¹ * Y i.castSucc (γ.1 ^ 2 * x i) + α * x i))) = _
  congr 1
  dsimp only [Pi.smul_apply, smul_eq_mul]
  field_simp [γ.2.ne']
  ring

/-- H, `diff`: dilation of all simplex variables has a common endpoint-independent Jacobian. -/
theorem simplexIntegral_tTransform (β γ : PositiveTemperature) (α : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (hI : simplex_integrals β Y)
    (hI' : simplex_integrals (temperatureProduct β γ) (tTransformPaths γ α Y)) (y : ℝ) :
    simplexIntegral (temperatureProduct β γ) ⟨tTransformPaths γ α Y, hI'⟩ y =
      ((γ.1 ^ 2) ^ n)⁻¹ * simplexIntegral β ⟨Y, hI⟩ (γ.1 ^ 2 * y) := by
  unfold simplexIntegral
  simp_rw [simplexWeight_tTransform]
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin n → ℝ))
    (simplexWeight β Y) (orderedSimplex n y) (sq_pos_of_pos γ.2)
  simpa only [smul_orderedSimplex n (γ.1 ^ 2) y (sq_pos_of_pos γ.2),
    Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] using h

/-- H, `diff`: the transformed right-nested queues have all their recursive guards. -/
theorem d_iterate_tTransform_domain (β γ : PositiveTemperature) (α : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    ∃ η' : PinnedPath, is_d_iterate (temperatureProduct β γ) n (tTransformPaths γ α Y) η' := by
  -- Check admissibility recursively using the two-input change of variables.
  have hgraph : is_d_iterate (temperatureProduct β γ) n (tTransformPaths γ α Y)
      (tTransformPinned γ α η) := by
    induction n generalizing η with
    | zero => exact congrArg (tTransformPinned γ α) hη
    | succ n ih =>
      obtain ⟨Z, hZ, hd⟩ := hη
      exact ⟨tTransformPinned γ α Z, ih (fun i => Y i.succ) Z hZ,
        is_d_tTransform_provider β γ α (Y 0) Z η hd⟩
  exact ⟨tTransformPinned γ α η, hgraph⟩

/-- H, `diff`: scaling commutes with every right-nested departure iterate. -/
theorem is_d_iterate_tTransform_provider (β γ : PositiveTemperature) (α : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    is_d_iterate (temperatureProduct β γ) n (tTransformPaths γ α Y)
      (tTransformPinned γ α η) := by
  obtain ⟨η', hη'⟩ := d_iterate_tTransform_domain β γ α n Y η hη
  -- Apply Lemma 2.1 on both admissible inputs, as in the source proof.
  obtain ⟨hI, hformula⟩ := is_d_iterate_simplex_formula β n Y η hη
  obtain ⟨hI', hformula'⟩ := is_d_iterate_simplex_formula
    (temperatureProduct β γ) n (tTransformPaths γ α Y) η' hη'
  have heq : η' = tTransformPinned γ α η := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    have hexp : Real.exp ((temperatureProduct β γ).1 * η' y) =
        Real.exp ((temperatureProduct β γ).1 * tTransformPinned γ α η y) := by
      rw [hformula', simplexIntegral_tTransform β γ α n Y hI hI' y,
        simplexIntegral_tTransform β γ α n Y hI hI' 0, mul_zero,
        mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ γ.2.ne')))]
      have hscale (f : PinnedPath) :
          (temperatureProduct β γ).1 * tTransformPinned γ α f y =
            β.1 * f (γ.1 ^ 2 * y) + (temperatureProduct β γ).1 * α * y := by
        change (β.1 * γ.1) * (γ.1⁻¹ * f (γ.1 ^ 2 * y) + α * y) = _
        dsimp only [temperatureProduct]
        field_simp [γ.2.ne']
      change Real.exp ((temperatureProduct β γ).1 * tTransformPinned γ α (Y 0) y) * _ = _
      rw [hscale, hscale, Real.exp_add, Real.exp_add, hformula]
      ring
    exact (mul_left_cancel₀ (temperatureProduct β γ).2.ne') (Real.exp_injective hexp)
  rwa [heq] at hη'

/-- H, `Rscaling`: `T_{γ,α} R_β = R_{βγ} T^2_{γ,α}` on guarded inputs. -/
theorem is_r_tTransform_provider (β γ : PositiveTemperature) (α : ℝ) (B Y R : PinnedPath)
    (hR : is_r β B Y R) :
    is_r (temperatureProduct β γ) (tTransformPinned γ α B)
      (tTransformPinned γ α Y) (tTransformPinned γ α R) := by
  obtain ⟨p, hp, hr⟩ := hR
  obtain ⟨p', hpair⟩ := exists_queueInput_tTransform β γ α p
  have hp' : p'.1 = (tTransformPinned γ α B, tTransformPinned γ α Y) := by
    rw [hpair, hp]
  refine ⟨p', hp', fun y => ?_⟩
  rw [r, congrArg Prod.fst hp']
  -- The residual uses the same normalized workload with the opposite sign.
  have hq := q_sub_q_tTransform β γ α p p' hpair y
  change γ.1⁻¹ * R (γ.1 ^ 2 * y) + α * y =
    tTransformPinned γ α B y + q (temperatureProduct β γ) p' 0 -
      q (temperatureProduct β γ) p' y
  rw [hr]
  dsimp [r]
  rw [show p.1.1 = B from congrArg Prod.fst hp]
  change _ = γ.1⁻¹ * B (γ.1 ^ 2 * y) + α * y + _ - _
  linarith only [hq]

/-- H, `temp1`: unit spatial scaling is common drift addition. -/
theorem tTransformPinned_unit (α : ℝ) (f : PinnedPath) :
    tTransformPinned unitTemperature α f = addDriftPinned α f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  simp only [tTransformPinned, tTransform, addDriftPinned, unitTemperature,
    ContinuousMap.coe_mk, one_pow, one_mul, inv_one]

/-- H, `temp1`: multiplication by unit inverse temperature preserves temperature. -/
theorem temperatureProduct_unit (β : PositiveTemperature) :
    temperatureProduct β unitTemperature = β := by
  apply Subtype.ext
  exact mul_one β.1

/-- H, `diff` at `γ=1`: adding one common drift commutes with iterated departures. -/
theorem is_d_iterate_addDrift_provider (β : PositiveTemperature) (α : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    is_d_iterate β n (fun i => addDriftPinned α (Y i)) (addDriftPinned α η) := by
  have h := is_d_iterate_tTransform_provider β unitTemperature α n Y η hη
  rw [temperatureProduct_unit, tTransformPinned_unit] at h
  have heq : tTransformPaths unitTemperature α Y = fun i => addDriftPinned α (Y i) := by
    funext i
    exact tTransformPinned_unit α (Y i)
  rwa [heq] at h

/-- H, `Rscaling` at `γ=1`: adding one common drift commutes with residuals. -/
theorem is_r_addDrift_provider (β : PositiveTemperature) (α : ℝ) (B Y R : PinnedPath)
    (hR : is_r β B Y R) :
    is_r β (addDriftPinned α B) (addDriftPinned α Y) (addDriftPinned α R) := by
  have h := is_r_tTransform_provider β unitTemperature α B Y R hR
  simpa only [temperatureProduct_unit, tTransformPinned_unit] using h

/-- H, proof of `itm:shinv`: translating the workload translates its integration endpoint. -/
theorem queueIntegral_reanchor (β : PositiveTemperature) (a : ℝ)
    (p p' : QueueInput β)
    (hp' : p'.1 = (reanchorPinned a p.1.1, reanchorPinned a p.1.2)) (y : ℝ) :
    queueIntegral β p' y = queueIntegral β p (y + a) := by
  have hkernel (x : ℝ) : queueKernel β p'.1.1 p'.1.2 y x =
      queueKernel β p.1.1 p.1.2 (y + a) (x + a) := by
    simp only [hp', queueKernel, increment, reanchorPinned, PathLaws.reanchorPath,
      ContinuousMap.coe_mk]
    congr 1
    ring
  -- Translate the integration variable; its Jacobian is one.
  unfold queueIntegral
  simp_rw [hkernel]
  have heq : (Set.Iic y).indicator
      (fun x => queueKernel β p.1.1 p.1.2 (y + a) (x + a)) =
      fun x => (Set.Iic (y + a)).indicator (queueKernel β p.1.1 p.1.2 (y + a)) (x + a) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_Iic, add_le_add_iff_right]
  rw [← integral_indicator measurableSet_Iic, heq, integral_add_right_eq_self,
    integral_indicator measurableSet_Iic]

/-- H, proof of `itm:shinv`: workload under spatial reanchoring. -/
theorem q_reanchor (β : PositiveTemperature) (a : ℝ) (p p' : QueueInput β)
    (hp' : p'.1 = (reanchorPinned a p.1.1, reanchorPinned a p.1.2)) (y : ℝ) :
    q β p' y = q β p (y + a) := by
  unfold q
  rw [queueIntegral_reanchor β a p p' hp' y]

/-- H, proof of `itm:shinv`: reanchoring commutes with the two-input departure. -/
theorem is_d_reanchor (β : PositiveTemperature) (a : ℝ) (B Y D : PinnedPath)
    (hD : is_d β B Y D) :
    is_d β (reanchorPinned a B) (reanchorPinned a Y) (reanchorPinned a D) := by
  obtain ⟨p, hp, hd⟩ := hD
  obtain ⟨p', hpair⟩ := exists_queueInput_reanchor β a p
  have hp' : p'.1 = (reanchorPinned a B, reanchorPinned a Y) := by
    rw [hpair, hp]
  refine ⟨p', hp', fun y => ?_⟩
  rw [d, congrArg Prod.snd hp']
  -- Subtracting the value at the new origin cancels the old normalization.
  change D (y + a) - D a =
    (Y (y + a) - Y a) + q β p' y - q β p' 0
  rw [hd (y + a), hd a, q_reanchor β a p p' hpair y,
    q_reanchor β a p p' hpair 0, zero_add]
  dsimp [d]
  rw [show p.1.2 = Y from congrArg Prod.snd hp]
  ring

/-- H, proof of `itm:shinv`: reanchoring divides simplex weights by their value at the new origin. -/
theorem simplexWeight_reanchor (β : PositiveTemperature) (a : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (x : Fin n → ℝ) :
    simplexWeight β (reanchorPaths a Y) x =
      simplexWeight β Y (x + fun _ => a) / simplexWeight β Y (fun _ => a) := by
  unfold simplexWeight
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.exp_sub]
  congr 1
  change β.1 * ((Y i.succ (x i + a) - Y i.succ a) -
    (Y i.castSucc (x i + a) - Y i.castSucc a)) =
      β.1 * (Y i.succ (x i + a) - Y i.castSucc (x i + a)) -
        β.1 * (Y i.succ a - Y i.castSucc a)
  ring

/-- H, proof of `itm:shinv`: translate every simplex coordinate and its terminal endpoint. -/
theorem simplexIntegral_reanchor (β : PositiveTemperature) (a : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (hI : simplex_integrals β Y)
    (hI' : simplex_integrals β (reanchorPaths a Y)) (y : ℝ) :
    simplexIntegral β ⟨reanchorPaths a Y, hI'⟩ y =
      (simplexWeight β Y (fun _ => a))⁻¹ * simplexIntegral β ⟨Y, hI⟩ (y + a) := by
  unfold simplexIntegral
  simp_rw [simplexWeight_reanchor, div_eq_inv_mul]
  rw [integral_const_mul]
  congr 1
  have hmem (x : Fin n → ℝ) : x + (fun _ => a) ∈ orderedSimplex n (y + a) ↔
      x ∈ orderedSimplex n y := by
    change (∀ i, x i + a < y + a) ∧ (∀ i j, i < j → x j + a < x i + a) ↔
      (∀ i, x i < y) ∧ (∀ i j, i < j → x j < x i)
    simp only [add_lt_add_iff_right]
  have heq : (orderedSimplex n y).indicator (fun x => simplexWeight β Y (x + fun _ => a)) =
      fun x => (orderedSimplex n (y + a)).indicator (simplexWeight β Y) (x + fun _ => a) := by
    funext x
    by_cases hx : x ∈ orderedSimplex n y
    · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hmem x).mp h))]
  calc
    _ = ∫ x, (orderedSimplex n y).indicator
        (fun x => simplexWeight β Y (x + fun _ => a)) x :=
      (integral_indicator (s := orderedSimplex n y)
        (ordered_simplex_open_nonempty n y).1.measurableSet).symm
    _ = ∫ x, (orderedSimplex n (y + a)).indicator (simplexWeight β Y) x := by
      rw [heq, integral_add_right_eq_self]
    _ = _ := integral_indicator (s := orderedSimplex n (y + a))
      (ordered_simplex_open_nonempty n (y + a)).1.measurableSet

/-- H, proof of `itm:shinv`: reanchoring commutes with every departure iterate. -/
theorem is_d_iterate_reanchor_provider (β : PositiveTemperature) (a : ℝ) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    is_d_iterate β n (reanchorPaths a Y) (reanchorPinned a η) := by
  induction n generalizing η with
  | zero => exact congrArg (reanchorPinned a) hη
  | succ n ih =>
    -- Transform the inner guard; domain preservation then constructs an outer output.
    have horig := hη
    obtain ⟨Z, hZ, hD⟩ := hη
    have hZ' := ih (fun i => Y i.succ) Z hZ
    obtain ⟨p, hp, _⟩ := hD
    have hdom : queue_domain (reanchorPinned a (Y 0)) (reanchorPinned a Z) :=
      (queue_domain_reanchor_provider a (Y 0) Z).mpr (by simpa only [hp] using p.2.1)
    obtain ⟨η', hD', _⟩ := (queue_outputs_exists_unique_provider β
      (reanchorPinned a (Y 0)) (reanchorPinned a Z) hdom).2.1
    have hη' : is_d_iterate β (n + 1) (reanchorPaths a Y) η' :=
      ⟨reanchorPinned a Z, hZ', hD'⟩
    -- Apply the source-cited Lemma 2.1 to both guarded iterates.
    obtain ⟨hI, hformula⟩ := is_d_iterate_simplex_formula β (n + 1) Y η horig
    obtain ⟨hI', hformula'⟩ := is_d_iterate_simplex_formula β (n + 1) (reanchorPaths a Y) η' hη'
    have hc := (simplexWeight_continuous_pos β Y).2 (fun _ => a)
    have hI0 : 0 < simplexIntegral β ⟨Y, hI⟩ 0 := (hI.2 0).2.2
    have hIa : 0 < simplexIntegral β ⟨Y, hI⟩ a := (hI.2 a).2.2
    have heq : η' = reanchorPinned a η := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro y
      have hexp : Real.exp (β.1 * η' y) = Real.exp (β.1 * reanchorPinned a η y) := by
        -- Translate all simplex variables; the common weight cancels in the ratio.
        rw [hformula', simplexIntegral_reanchor β a (n + 1) Y hI hI' y,
          simplexIntegral_reanchor β a (n + 1) Y hI hI' 0, zero_add,
          mul_div_mul_left _ _ (inv_ne_zero hc.ne')]
        change Real.exp (β.1 * (Y 0 (y + a) - Y 0 a)) * _ =
          Real.exp (β.1 * (η (y + a) - η a))
        rw [mul_sub, mul_sub, Real.exp_sub, Real.exp_sub, hformula (y + a), hformula a]
        field_simp [hI0.ne', hIa.ne', Real.exp_ne_zero]
      exact (mul_left_cancel₀ β.2.ne') (Real.exp_injective hexp)
    rwa [heq] at hη'

/-- H, `QPDpRp` under spatial reanchoring, used alongside the iterated identity. -/
theorem is_r_reanchor_provider (β : PositiveTemperature) (a : ℝ) (B Y R : PinnedPath)
    (hR : is_r β B Y R) :
    is_r β (reanchorPinned a B) (reanchorPinned a Y) (reanchorPinned a R) := by
  obtain ⟨p, hp, hr⟩ := hR
  obtain ⟨p', hpair⟩ := exists_queueInput_reanchor β a p
  have hp' : p'.1 = (reanchorPinned a B, reanchorPinned a Y) := by
    rw [hpair, hp]
  refine ⟨p', hp', fun y => ?_⟩
  rw [r, congrArg Prod.fst hp']
  -- The same cancellation proves the residual identity.
  change R (y + a) - R a =
    (B (y + a) - B a) + q β p' 0 - q β p' y
  rw [hr (y + a), hr a, q_reanchor β a p p' hpair 0,
    q_reanchor β a p p' hpair y, zero_add]
  dsimp [r]
  rw [show p.1.1 = B from congrArg Prod.fst hp]
  ring

end PathLaws.Queues
