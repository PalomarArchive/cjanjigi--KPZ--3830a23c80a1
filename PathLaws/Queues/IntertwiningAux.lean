module

public import PathLaws.Queues.Scaling
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleWeight
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleIntegrable
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningU
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIPrimeWeight
public import PathLaws.Frozen.KH.Intertwining.UpperTriangleWeight
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegrals
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegralInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIPrime
public import PathLaws.Frozen.KH.Intertwining.UpperTriangleIntegral
public import PathLaws.Frozen.KH.Intertwining.IsResidualChain
public import PathLaws.Frozen.KH.Intertwining.PathTail

@[expose] public section

/-! # Analytic ingredients for queue intertwining

Source: H, Iyp and intfin, with the corrected differential in KH-E21.
The guarded integral and residual-chain objects are imported from their frozen modules.
The shared unitTemperature is imported from Scaling.
-/

open MeasureTheory Filter Topology Set

namespace PathLaws.Queues

/-- H, `QPDpRp`: expose the departure's analytic guards with the displayed input pair. -/
theorem is_d_canonical_input (β : PositiveTemperature) (B Y D : PinnedPath)
    (h : is_d β B Y D) :
    ∃ hi : queue_domain B Y ∧ queue_integrals β B Y,
      ∀ x, D x = d β ⟨(B, Y), hi⟩ x := by
  obtain ⟨p, hp, hd⟩ := h
  have hi : queue_domain B Y ∧ queue_integrals β B Y := by
    have hi' := p.2
    rw [hp] at hi'
    exact hi'
  have heq : p = ⟨(B, Y), hi⟩ := Subtype.ext hp
  subst p
  exact ⟨hi, hd⟩

/-- H, `QPDpRp`: a residual graph agrees with any guarded representative of its inputs. -/
theorem is_r_eq_input (β : PositiveTemperature) (p : QueueInput β) (R : PinnedPath)
    (h : is_r β p.1.1 p.1.2 R) : ∀ x, R x = r β p x := by
  obtain ⟨p', hp, hr⟩ := h
  have heq : p' = p := Subtype.ext hp
  subst p'
  exact hr

/-- H, `lem:extint`: on the negative half-line the residual lies above the arrival path. -/
theorem arrival_le_residual_of_nonpos (β : PositiveTemperature) (p : QueueInput β)
    {x : ℝ} (hx : x ≤ 0) : p.1.2 x ≤ r β p x := by
  have hA (y : ℝ) : 0 < queueWeightIntegral β p y := (p.2.2 y).2.2
  have hmono : queueWeightIntegral β p x ≤ queueWeightIntegral β p 0 := by
    exact setIntegral_mono_set (p.2.2 0).2.1
      (Eventually.of_forall (fun t => (Real.exp_pos _).le))
      (Eventually.of_forall (fun t ht => ht.trans hx))
  have hlog := Real.log_le_log (hA x) hmono
  have heq : r β p x = p.1.2 x +
      β.1⁻¹ * (Real.log (queueWeightIntegral β p 0) -
        Real.log (queueWeightIntegral β p x)) := by
    rw [r, q_eq_log_weightIntegral, q_eq_log_weightIntegral, p.1.1.2, p.1.2.2]
    ring
  rw [heq]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr β.2.le) (sub_nonneg.mpr hlog))

/-- H, `lem:extint`: the source's inner queue remains admissible with the residual driver.
This proves the domain of the intermediate tail queue used by the induction. -/
theorem queue_domain_residual (β : PositiveTemperature) (B Y R Z : PinnedPath)
    (hR : is_r β B Y R) (hZ : queue_domain Y Z) : queue_domain R Z := by
  obtain ⟨p, hp, hr⟩ := hR
  have hpY : p.1.2 = Y := congrArg Prod.snd hp
  obtain ⟨q, hq, n, hn⟩ := (positive_liminf_iff_linear_tail (fun x => Z x - Y x)).mp hZ
  apply (positive_liminf_iff_linear_tail (fun x => Z x - R x)).mpr
  refine ⟨q, hq, n, fun x hx => ?_⟩
  have hx0 : x ≤ 0 := by linarith only [hx, Nat.cast_nonneg (α := ℝ) n]
  have hle : Y x ≤ R x := by
    rw [hr x, ← hpY]
    exact arrival_le_residual_of_nonpos β p hx0
  exact (sub_le_sub_left hle _).trans (hn x hx)

/-- H, `lem:extint`: the residual tail's leading departure exists on its inferred domain. -/
theorem exists_departure_after_residual (β : PositiveTemperature) (B Y R Z : PinnedPath)
    (hR : is_r β B Y R) (hZ : queue_domain Y Z) :
    ∃ D : PinnedPath, is_d β R Z D :=
  (queue_outputs_exists_unique_provider β R Z (queue_domain_residual β B Y R Z hR hZ)).2.1.exists

/-- H, `lem:extint`: the original nested graph supplies the residual tail needed in the induction. -/
theorem exists_residual_tail_iterate (β : PositiveTemperature) (n : ℕ)
    (B₁ B₂ : PinnedPath) (Y : Fin (n + 2) → PinnedPath)
    (hR : is_r β B₁ (Y 0) B₂) (η : PinnedPath)
    (hη : is_d_iterate β (n + 2) (Fin.cons B₁ Y) η) :
    ∃ tail : PinnedPath, is_d_iterate β (n + 1)
      (Fin.cons B₂ (fun i => Y i.succ)) tail := by
  obtain ⟨Z₁, hZ₁, _⟩ := hη
  obtain ⟨Z, hZ, hY⟩ := hZ₁
  obtain ⟨p, hp, _⟩ := hY
  have hdom : queue_domain (Y 0) Z := by
    have hdom' := p.2.1
    rw [hp] at hdom'
    exact hdom'
  obtain ⟨tail, htail⟩ := exists_departure_after_residual β B₁ (Y 0) B₂ Z hR hdom
  exact ⟨tail, Z, hZ, htail⟩

/-- H, `intfin`: cumulative nonnegative integrals increase with their endpoint. -/
theorem integral_Iic_mono_endpoint {f : ℝ → ℝ} (hp : ∀ x, 0 ≤ f x)
    (hi : ∀ y, IntegrableOn f (Iic y)) {x y : ℝ} (hxy : x ≤ y) :
    (∫ t in Iic x, f t) ≤ ∫ t in Iic y, f t := by
  exact setIntegral_mono_set (hi y) (Eventually.of_forall hp)
    (Eventually.of_forall (fun t ht => ht.trans hxy))

/-- H, `Iyp`: each triangular slice is dominated by the corresponding rectangle. -/
theorem cumulative_triangle_integrable {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfp : ∀ x, 0 ≤ f x)
    (hgp : ∀ x, 0 ≤ g x) (hfi : ∀ y, IntegrableOn f (Iic y))
    (hgi : ∀ y, IntegrableOn g (Iic y)) (y : ℝ) :
    IntegrableOn (fun x => g x * ∫ t in Iic x, f t) (Iic y) := by
  have hA := continuous_integral_Iic hf hfi
  refine ((hgi y).mul_const (∫ t in Iic y, f t)).mono'
    (hg.mul hA).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Iic
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgp x)
    (integral_nonneg (fun t => hfp t)))]
  exact mul_le_mul_of_nonneg_left (integral_Iic_mono_endpoint hfp hfi hx) (hgp x)

/-- H, `Iyp`: the normalized lower triangle is bounded by a vanishing tail. -/
theorem cumulative_triangle_ratio_bounds {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfp : ∀ x, 0 ≤ f x)
    (hgp : ∀ x, 0 ≤ g x) (hfi : ∀ y, IntegrableOn f (Iic y))
    (hgi : ∀ y, IntegrableOn g (Iic y))
    (hA : ∀ x, 0 < ∫ t in Iic x, f t) (x : ℝ) :
    IntegrableOn (fun w => g w * ∫ t in Iic w, f t) (Iic x) ∧
    0 ≤ (∫ w in Iic x, g w * ∫ t in Iic w, f t) / (∫ t in Iic x, f t) ∧
    (∫ w in Iic x, g w * ∫ t in Iic w, f t) / (∫ t in Iic x, f t) ≤
      ∫ t in Iic x, g t := by
  have hU := cumulative_triangle_integrable hf hg hfp hgp hfi hgi x
  refine ⟨hU, ?_, ?_⟩
  · exact div_nonneg (integral_nonneg (fun w =>
      mul_nonneg (hgp w) (integral_nonneg (fun t => hfp t)))) (hA x).le
  · apply (div_le_iff₀ (hA x)).mpr
    rw [← integral_mul_const]
    exact setIntegral_mono_on hU ((hgi x).mul_const _) measurableSet_Iic
      (fun w hw => mul_le_mul_of_nonneg_left
        (integral_Iic_mono_endpoint hfp hfi hw) (hgp w))

/-- H, `Iyp`: the corrected lower boundary term tends to zero at minus infinity. -/
theorem tendsto_cumulative_triangle_ratio_zero {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfp : ∀ x, 0 ≤ f x)
    (hgp : ∀ x, 0 ≤ g x) (hfi : ∀ y, IntegrableOn f (Iic y))
    (hgi : ∀ y, IntegrableOn g (Iic y))
    (hA : ∀ x, 0 < ∫ t in Iic x, f t) :
    (∀ y, IntegrableOn (fun w => g w * ∫ t in Iic w, f t) (Iic y)) ∧
    Tendsto (fun x => (∫ w in Iic x, g w * ∫ t in Iic w, f t) /
      (∫ t in Iic x, f t)) atBot (𝓝 0) := by
  refine ⟨cumulative_triangle_integrable hf hg hfp hgp hfi hgi, ?_⟩
  exact squeeze_zero (fun x => (cumulative_triangle_ratio_bounds hf hg hfp hgp hfi hgi hA x).2.1)
    (fun x => (cumulative_triangle_ratio_bounds hf hg hfp hgp hfi hgi hA x).2.2)
    (tendsto_integral_Iic_zero tendsto_id)

/-- H, `Iyp`: integration by parts with differential `A'/A²` and a vanishing boundary.
The proof first establishes integrability of the corrected nonnegative derivative. -/
theorem cumulative_triangle_integral_parts {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfp : ∀ x, 0 ≤ f x)
    (hgp : ∀ x, 0 ≤ g x) (hfi : ∀ y, IntegrableOn f (Iic y))
    (hgi : ∀ y, IntegrableOn g (Iic y))
    (hA : ∀ x, 0 < ∫ t in Iic x, f t) :
    ∀ y : ℝ,
      IntegrableOn (fun w => g w * ∫ t in Iic w, f t) (Iic y) ∧
      IntegrableOn (fun x => f x * (∫ w in Iic x, g w * ∫ t in Iic w, f t) /
        (∫ t in Iic x, f t) ^ 2) (Iic y) ∧
      (∫ x in Iic y, f x * (∫ w in Iic x, g w * ∫ t in Iic w, f t) /
        (∫ t in Iic x, f t) ^ 2) =
        (∫ t in Iic y, g t) -
          (∫ w in Iic y, g w * ∫ t in Iic w, f t) / (∫ t in Iic y, f t) := by
  let A := fun x => ∫ t in Iic x, f t
  let C := fun x => ∫ t in Iic x, g t
  let U := fun x => ∫ w in Iic x, g w * A w
  let H := fun x => C x - U x / A x
  let K := fun x => f x * U x / A x ^ 2
  have hAc : Continuous A := continuous_integral_Iic hf hfi
  have hUi : ∀ y, IntegrableOn (fun w => g w * A w) (Iic y) :=
    cumulative_triangle_integrable hf hg hfp hgp hfi hgi
  have hUc : Continuous U := continuous_integral_Iic (hg.mul hAc) hUi
  have hKc : Continuous K := (hf.mul hUc).div (hAc.pow 2)
    (fun x => pow_ne_zero 2 (hA x).ne')
  have hUp (x : ℝ) : 0 ≤ U x := integral_nonneg (fun w =>
    mul_nonneg (hgp w) (integral_nonneg (fun t => hfp t)))
  have hKp (x : ℝ) : 0 ≤ K x := div_nonneg (mul_nonneg (hfp x) (hUp x)) (sq_nonneg _)
  -- Differentiating U/A supplies the corrected A' U/A² term.
  have hHd (x : ℝ) : HasDerivAt H (K x) x := by
    have hdA := hasDerivAt_integral_Iic hf hfi x
    have hdC := hasDerivAt_integral_Iic hg hgi x
    have hdU := hasDerivAt_integral_Iic (hg.mul hAc) hUi x
    convert hdC.sub (hdU.div hdA (hA x).ne') using 1
    change f x * U x / A x ^ 2 =
      g x - (g x * A x * A x - U x * f x) / A x ^ 2
    have hAx : A x ≠ 0 := (hA x).ne'
    field_simp [hAx]
    ring
  have hHp (x : ℝ) : 0 ≤ H x := sub_nonneg.mpr
    (cumulative_triangle_ratio_bounds hf hg hfp hgp hfi hgi hA x).2.2
  have hHlim : Tendsto H atBot (𝓝 0) := by
    have hC0 : Tendsto C atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
    have hU0 := (tendsto_cumulative_triangle_ratio_zero hf hg hfp hgp hfi hgi hA).2
    simpa only [sub_zero] using hC0.sub hU0
  intro y
  -- Finite-interval integration by parts bounds the integral of the nonnegative derivative.
  have hKi : IntegrableOn K (Iic y) := by
    apply integrableOn_Iic_of_intervalIntegral_norm_bounded (H y) y
      (fun a => hKc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id
    filter_upwards [eventually_le_atBot y] with a ha
    have heq : (∫ x in a..y, ‖K x‖) = H y - H a := by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hKp _)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hHd x) (hKc.intervalIntegrable a y)
    change (∫ x in a..y, ‖K x‖) ≤ H y
    rw [heq]
    exact sub_le_self _ (hHp a)
  refine ⟨hUi y, hKi, ?_⟩
  have heq := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hHd x) hKi hHlim
  simpa only [sub_zero] using heq

/-- H, `intfin`: Fubini splits the rectangle into its two ordered triangles.
The diagonal has zero Lebesgue measure, so closed slices give the same integrals. -/
theorem cumulative_rectangle_split {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfp : ∀ x, 0 ≤ f x)
    (hgp : ∀ x, 0 ≤ g x) (hfi : ∀ y, IntegrableOn f (Iic y))
    (hgi : ∀ y, IntegrableOn g (Iic y)) (y : ℝ) :
    IntegrableOn (fun x => g x * ∫ w in Iic x, f w) (Iic y) ∧
    IntegrableOn (fun x => f x * ∫ w in Iic x, g w) (Iic y) ∧
    (∫ x in Iic y, f x) * (∫ x in Iic y, g x) -
      (∫ x in Iic y, g x * ∫ w in Iic x, f w) =
        ∫ x in Iic y, f x * ∫ w in Iic x, g w := by
  refine ⟨cumulative_triangle_integrable hf hg hfp hgp hfi hgi y,
    cumulative_triangle_integrable hg hf hgp hfp hgi hfi y, ?_⟩
  let F : ℝ × ℝ → ℝ :=
    {z : ℝ × ℝ | z.1 ≤ z.2}.indicator (fun z => f z.1 * g z.2)
  have hF : Integrable F ((volume.restrict (Iic y)).prod (volume.restrict (Iic y))) :=
    ((hfi y).mul_prod (hgi y)).indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hleft (x : ℝ) (hx : x ≤ y) :
      (∫ w in Iic y, F (w, x)) = (∫ w in Iic x, f w) * g x := by
    change (∫ w in Iic y, (Iic x).indicator (fun w => f w * g x) w) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr hx), integral_mul_const]
  have hright (w : ℝ) (hw : w ≤ y) :
      (∫ x in Iic y, F (w, x)) = f w *
        ((∫ x in Iic y, g x) - ∫ x in Iic w, g x) := by
    change (∫ x in Iic y, (Ici w).indicator (fun x => f w * g x) x) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici w ∩ Iic y = Icc w y := rfl
    rw [hset, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hw,
      intervalIntegral.integral_Iic_sub_Iic (hgi w) (hgi y)]
  -- Exchange the two integration orders on the lower triangle.
  have hswap := integral_integral_swap (f := fun w x => F (w, x)) hF
  have hU : (∫ x in Iic y, g x * ∫ w in Iic x, f w) =
      ∫ w in Iic y, f w * ((∫ x in Iic y, g x) - ∫ x in Iic w, g x) := by
    calc
      _ = ∫ x in Iic y, ∫ w in Iic y, F (w, x) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        exact (mul_comm _ _).trans (hleft x hx).symm
      _ = ∫ w in Iic y, ∫ x in Iic y, F (w, x) := hswap.symm
      _ = _ := setIntegral_congr_fun measurableSet_Iic hright
  have hupper := cumulative_triangle_integrable hg hf hgp hfp hgi hfi y
  have heq : (∫ w in Iic y, f w * ((∫ x in Iic y, g x) - ∫ x in Iic w, g x)) =
      (∫ w in Iic y, f w) * (∫ x in Iic y, g x) -
        ∫ w in Iic y, f w * ∫ x in Iic w, g x := by
    simp_rw [mul_sub]
    rw [integral_sub ((hfi y).mul_const _) hupper, integral_mul_const]
  rw [hU, heq]
  ring

/-- H, `Iyp`, `intfin`: the lower boundary vanishes, integration by parts gives
`I'_y = ∫ e^(Y²-Y¹) - U(y)/A(y)`, and subtracting the lower triangle from the
product gives `A(y) I'_y` equal to the upper triangle.
The common-coordinate premise identifies the two occurrences of `Y¹`.
Finiteness of `U`, `I'_y`, and the upper triangle is concluded, not assumed. -/
-- ERRATUM KH-E21: dv = A'/A² dx, v = -1/A; the lower boundary is bounded by a vanishing tail.
theorem intertwining_integral_parts_provider (p₁ p₂ : QueueInput unitTemperature)
    (hY₁ : p₁.1.2 = p₂.1.1) :
    ∃ hU : lower_triangle_integrable p₁ p₂,
      let p : LowerTriangleInput := ⟨(p₁, p₂), hY₁, hU⟩
      (∀ x : ℝ, 0 ≤ intertwiningU p x / queueWeightIntegral unitTemperature p₁ x ∧
        intertwiningU p x / queueWeightIntegral unitTemperature p₁ x ≤
          queueWeightIntegral unitTemperature p₂ x) ∧
      Tendsto (fun x : ℝ => intertwiningU p x /
        queueWeightIntegral unitTemperature p₁ x) atBot (𝓝 0) ∧
      ∃ hI : intertwining_integrals p,
        let p' : IntertwiningIntegralInput := ⟨p, hI⟩
        ∀ y : ℝ,
          intertwiningIPrime p' y = queueWeightIntegral unitTemperature p₂ y -
            intertwiningU p y / queueWeightIntegral unitTemperature p₁ y ∧
          queueWeightIntegral unitTemperature p₁ y * intertwiningIPrime p' y =
            upperTriangleIntegral p' y := by
  let f := queueWeight unitTemperature p₁.1.1 p₁.1.2
  let g := queueWeight unitTemperature p₂.1.1 p₂.1.2
  have hf : Continuous f := continuous_queueWeight _ _ _
  have hg : Continuous g := continuous_queueWeight _ _ _
  have hfp (x : ℝ) : 0 ≤ f x := (Real.exp_pos _).le
  have hgp (x : ℝ) : 0 ≤ g x := (Real.exp_pos _).le
  have hfi (x : ℝ) : IntegrableOn f (Set.Iic x) := (p₁.2.2 x).2.1
  have hgi (x : ℝ) : IntegrableOn g (Set.Iic x) := (p₂.2.2 x).2.1
  have hA (x : ℝ) : 0 < ∫ t in Set.Iic x, f t := (p₁.2.2 x).2.2
  -- Domination by the enclosing rectangle proves finiteness of U.
  have hU : lower_triangle_integrable p₁ p₂ :=
    cumulative_triangle_integrable hf hg hfp hgp hfi hgi
  refine ⟨hU, ?_⟩
  let p : LowerTriangleInput := ⟨(p₁, p₂), hY₁, hU⟩
  refine ⟨?_, ?_, ?_⟩
  · exact fun x => (cumulative_triangle_ratio_bounds hf hg hfp hgp hfi hgi hA x).2
  · exact (tendsto_cumulative_triangle_ratio_zero hf hg hfp hgp hfi hgi hA).2
  · -- The corrected differential has a finite integral at every endpoint.
    have hI : intertwining_integrals p := fun y =>
      ⟨(cumulative_triangle_integral_parts hf hg hfp hgp hfi hgi hA y).2.1,
        cumulative_triangle_integrable hg hf hgp hfp hgi hfi y⟩
    refine ⟨hI, fun y => ⟨?_, ?_⟩⟩
    · exact (cumulative_triangle_integral_parts hf hg hfp hgp hfi hgi hA y).2.2
    · -- Subtract the lower triangle from the product, using Fubini.
      have hparts := (cumulative_triangle_integral_parts hf hg hfp hgp hfi hgi hA y).2.2
      have hrect := (cumulative_rectangle_split hf hg hfp hgp hfi hgi y).2.2
      change (∫ t in Set.Iic y, f t) *
        (∫ x in Set.Iic y, f x * (∫ w in Set.Iic x, g w * ∫ t in Set.Iic w, f t) /
          (∫ t in Set.Iic x, f t) ^ 2) =
        ∫ x in Set.Iic y, f x * ∫ t in Set.Iic x, g t
      rw [hparts, mul_sub, mul_div_cancel₀ _ (hA y).ne']
      exact hrect


/-- H, `lem:intertwine`, `fullid`: the three-input identity at temperature one.
The proof follows `RHSint`, `inteqp1`, `Iyp`, and the corrected `intfin`. -/
theorem d_intertwining_unit (Y₂ Y₁ B₁ B₂ D₁ D₂ lhs rhs : PinnedPath)
    (hB₂ : is_r unitTemperature B₁ Y₁ B₂) (hD₁ : is_d unitTemperature B₁ Y₁ D₁)
    (hD₂ : is_d unitTemperature B₂ Y₂ D₂) (hlhs : is_d unitTemperature D₁ D₂ lhs)
    (hrhs : is_d_iterate unitTemperature 2
      (Fin.cons B₁ (Fin.cons Y₁ (fun _ : Fin 1 => Y₂))) rhs) : lhs = rhs := by
  -- Expose the two right-nested queues and their positive integral guards.
  obtain ⟨Z, hZ, hrhs⟩ := hrhs
  obtain ⟨Z', hZ', hZ⟩ := hZ
  have hZ'eq : Z' = Y₂ := hZ'
  subst Z'
  obtain ⟨hi₁, hd₁⟩ := is_d_canonical_input _ _ _ _ hD₁
  obtain ⟨hi₂, hdZ⟩ := is_d_canonical_input _ _ _ _ hZ
  obtain ⟨hi₃, hd₂⟩ := is_d_canonical_input _ _ _ _ hD₂
  obtain ⟨hi₄, hdl⟩ := is_d_canonical_input _ _ _ _ hlhs
  obtain ⟨hi₅, hdr⟩ := is_d_canonical_input _ _ _ _ hrhs
  let p₁ : QueueInput unitTemperature := ⟨(B₁, Y₁), hi₁⟩
  let p₂ : QueueInput unitTemperature := ⟨(Y₁, Y₂), hi₂⟩
  let p₃ : QueueInput unitTemperature := ⟨(B₂, Y₂), hi₃⟩
  let p₄ : QueueInput unitTemperature := ⟨(D₁, D₂), hi₄⟩
  let p₅ : QueueInput unitTemperature := ⟨(B₁, Z), hi₅⟩
  let A := queueWeightIntegral unitTemperature p₁
  let C := queueWeightIntegral unitTemperature p₂
  let W := queueWeightIntegral unitTemperature p₃
  have hA (x : ℝ) : 0 < A x := (hi₁.2 x).2.2
  have hC (x : ℝ) : 0 < C x := (hi₂.2 x).2.2
  have hW (x : ℝ) : 0 < W x := (hi₃.2 x).2.2
  have expD₁ (x : ℝ) : Real.exp (D₁ x) = Real.exp (B₁ x) * (A x / A 0) := by
    rw [hd₁ x]
    simpa only [p₁, A, unitTemperature, one_mul, Fin.cons_zero, Fin.cons_succ] using d_exponential_formula unitTemperature p₁ x
  have expD₂ (x : ℝ) : Real.exp (D₂ x) = Real.exp (B₂ x) * (W x / W 0) := by
    rw [hd₂ x]
    simpa only [p₃, W, unitTemperature, one_mul, Fin.cons_zero, Fin.cons_succ] using d_exponential_formula unitTemperature p₃ x
  have expZ (x : ℝ) : Real.exp (Z x) = Real.exp (Y₁ x) * (C x / C 0) := by
    rw [hdZ x]
    simpa only [p₂, C, unitTemperature, one_mul, Fin.cons_zero, Fin.cons_succ] using d_exponential_formula unitTemperature p₂ x
  have expB₂ (x : ℝ) : Real.exp (B₂ x) = Real.exp (Y₁ x) * A 0 / A x := by
    have hr := is_r_eq_input unitTemperature p₁ B₂ hB₂ x
    rw [hr]
    simpa only [p₁, A, unitTemperature, one_mul] using
      r_exponential_formula_provider unitTemperature p₁ x
  -- The lower triangle U is the unnormalized residual-input integral.
  obtain ⟨hU, _, _, hI, hparts⟩ := intertwining_integral_parts_provider p₁ p₂ rfl
  let p : LowerTriangleInput := ⟨(p₁, p₂), rfl, hU⟩
  let p' : IntertwiningIntegralInput := ⟨p, hI⟩
  let U := intertwiningU p
  let V := upperTriangleIntegral p'
  let Iprime := intertwiningIPrime p'
  have hUweight (x : ℝ) : lowerTriangleWeight p₁ p₂ x =
      A 0 * queueWeight unitTemperature B₂ Y₂ x := by
    change Real.exp (1 * (Y₂ x - Y₁ x)) * A x =
      A 0 * Real.exp (1 * (Y₂ x - B₂ x))
    rw [one_mul, one_mul, Real.exp_sub, Real.exp_sub, expB₂]
    field_simp [(hA x).ne', (hA 0).ne', Real.exp_ne_zero]
  have hUW (x : ℝ) : U x = A 0 * W x := by
    change (∫ w in Set.Iic x, lowerTriangleWeight p₁ p₂ w) = _
    simp_rw [hUweight]
    exact integral_const_mul _ _
  -- RHSint: the right-nested output uses the upper triangle V.
  have hRweight (x : ℝ) : queueWeight unitTemperature B₁ Z x =
      upperTriangleWeight p₁ p₂ x / C 0 := by
    change Real.exp (1 * (Z x - B₁ x)) =
      (Real.exp (1 * (Y₁ x - B₁ x)) * C x) / C 0
    rw [one_mul, one_mul, Real.exp_sub, Real.exp_sub, expZ]
    ring
  have hRV (x : ℝ) : queueWeightIntegral unitTemperature p₅ x = V x / C 0 := by
    change (∫ w in Set.Iic x, queueWeight unitTemperature B₁ Z w) = _
    simp_rw [hRweight]
    exact integral_div _ _
  -- inteqp1 and Iyp: the outer left integrand is a constant times A' U/A².
  have hLweight (x : ℝ) : queueWeight unitTemperature D₁ D₂ x =
      (A 0 / W 0) * intertwiningIPrimeWeight p x := by
    change Real.exp (1 * (D₂ x - D₁ x)) =
      (A 0 / W 0) * (Real.exp (1 * (Y₁ x - B₁ x)) * U x / A x ^ 2)
    rw [one_mul, one_mul, Real.exp_sub, Real.exp_sub, expD₁, expD₂, expB₂, hUW]
    field_simp [(hA x).ne', (hA 0).ne', (hW 0).ne', Real.exp_ne_zero]
  -- Integrating keeps the constant A(0)/W(0); it cancels between x and zero.
  have hLIprime (x : ℝ) : queueWeightIntegral unitTemperature p₄ x =
      (A 0 / W 0) * Iprime x := by
    change (∫ w in Set.Iic x, queueWeight unitTemperature D₁ D₂ w) = _
    simp_rw [hLweight]
    exact integral_const_mul _ _
  have hV (x : ℝ) : 0 < V x := by
    have := (hi₅.2 x).2.2
    change 0 < queueWeightIntegral unitTemperature p₅ x at this
    rw [hRV] at this
    exact (div_pos_iff.mp this).elim (fun h => h.1) (fun h => (h.2.not_gt (hC 0)).elim)
  have hIprime0 : Iprime 0 ≠ 0 := by
    have heq : A 0 * Iprime 0 = V 0 := (hparts 0).2
    exact fun hzero => by rw [hzero, mul_zero] at heq; exact (hV 0).ne' heq.symm
  -- intfin cancels the common normalizers at y and zero.
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply Real.exp_injective
  have hexpl : Real.exp (lhs x) = Real.exp (D₁ x) *
      (queueWeightIntegral unitTemperature p₄ x / queueWeightIntegral unitTemperature p₄ 0) := by
    rw [hdl x]
    simpa only [p₄, unitTemperature, one_mul, Fin.cons_zero, Fin.cons_succ] using d_exponential_formula unitTemperature p₄ x
  have hexpr : Real.exp (rhs x) = Real.exp (B₁ x) *
      (queueWeightIntegral unitTemperature p₅ x / queueWeightIntegral unitTemperature p₅ 0) := by
    rw [hdr x]
    simpa only [p₅, unitTemperature, one_mul, Fin.cons_zero, Fin.cons_succ] using d_exponential_formula unitTemperature p₅ x
  rw [hexpl, hexpr, expD₁, hLIprime, hLIprime, hRV, hRV]
  have hpartsx : A x * Iprime x = V x := (hparts x).2
  have hparts0 : A 0 * Iprime 0 = V 0 := (hparts 0).2
  rw [← hpartsx, ← hparts0]
  field_simp [(hA 0).ne', (hW 0).ne', (hC 0).ne', hIprime0]


end PathLaws.Queues
