module

public import PathLaws.Polymer.OCY.Ensemble

@[expose] public section

/-! # Coordinate identities for the geometric RSK transform

Source: O'Connell 0910.0069, `sym` and the last-coordinate formula preceding
`dp`. All elementary integrals retain their integrability and positivity.
-/

open MeasureTheory Set Filter Topology

namespace PathLaws.Polymer.OCY

/-- Negation and reversal of the curves in O'Connell `sym`. -/
def reverseNegate (N : ℕ) (η : EnsemblePaths N) : EnsemblePaths N :=
  fun j => -η j.rev

/-- Negation and reversal in O'Connell `sym` is an involution. -/
theorem reverseNegate_reverseNegate (N : ℕ) (η : EnsemblePaths N) :
    reverseNegate N (reverseNegate N η) = η := by
  funext j
  simp only [reverseNegate, Fin.rev_rev, neg_neg]

/-- At an elementary step of O'Connell `sym`, reversal exchanges the two
affected coordinates and negation preserves the exponential integrand. -/
theorem elementary_transform_reverseNegate (N : ℕ) (i : Fin N)
    (η ξ : EnsemblePaths N) (h : elementary_transform N i η ξ) :
    elementary_transform N i.rev (reverseNegate N η) (reverseNegate N ξ) := by
  have he : (fun s : PositiveTime => Real.exp
      (reverseNegate N η i.rev.succ s - reverseNegate N η i.rev.castSucc s)) =
      fun s : PositiveTime => Real.exp (η i.succ s - η i.castSucc s) := by
    funext s
    simp only [reverseNegate, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev,
      ContinuousMap.neg_apply, neg_sub_neg]
  intro t
  rw [he]
  refine ⟨(h t).1, (h t).2.1, fun j => ?_⟩
  have hv := (h t).2.2 j.rev
  have hleft : j.rev = i.castSucc ↔ j = i.rev.succ := by
    rw [Fin.rev_eq_iff, Fin.rev_castSucc]
  have hright : j.rev = i.succ ↔ j = i.rev.castSucc := by
    rw [Fin.rev_eq_iff, Fin.rev_succ]
  change -ξ j.rev t = -η j.rev t + _
  rw [hv]
  simp only [Pi.single_apply, hleft, hright]
  split_ifs <;> ring

/-- Negation and reversal in O'Connell `sym` reflects every index in a finite
word, without changing the order of its applications. -/
theorem transform_steps_reverseNegate (N : ℕ) (word : List (Fin N))
    (η ξ : EnsemblePaths N) (h : transform_steps N word η ξ) :
    transform_steps N (word.map Fin.rev) (reverseNegate N η) (reverseNegate N ξ) := by
  induction word generalizing η with
  | nil => exact congrArg (reverseNegate N) h
  | cons i word ih =>
    obtain ⟨ζ, hζ, hξ⟩ := h
    exact ⟨reverseNegate N ζ, elementary_transform_reverseNegate N i η ζ hζ,
      ih ζ hξ⟩

/-- An elementary step preceding O'Connell `gmy` leaves every other curve
unchanged. -/
theorem elementary_transform_apply_of_ne (N : ℕ) (i : Fin N)
    (η ξ : EnsemblePaths N) (h : elementary_transform N i η ξ)
    (j : Fin (N + 1)) (hleft : j ≠ i.castSucc) (hright : j ≠ i.succ) :
    ξ j = η j := by
  apply ContinuousMap.ext
  intro t
  simpa only [Pi.single_apply, ite_eq_right hleft, ite_eq_right hright, sub_self,
    mul_zero, add_zero] using (h t).2.2 j

/-- Disjoint elementary transforms commute, as in the reduced-word argument
preceding O'Connell `sym`. Each new step retains the original integral guards. -/
theorem elementary_transform_commute (N : ℕ) (i j : Fin N)
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
    (η ξ ζ : EnsemblePaths N) (hi : elementary_transform N i η ξ)
    (hj : elementary_transform N j ξ ζ) :
    ∃ α : EnsemblePaths N, elementary_transform N j η α ∧
      elementary_transform N i α ζ := by
  -- Neither step changes the two input coordinates used by the other step.
  have hne (a b : Fin (N + 1))
      (ha : a = i.castSucc ∨ a = i.succ) (hb : b = j.castSucc ∨ b = j.succ) : a ≠ b := by
    intro he
    have heval := congrArg Fin.val he
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at heval <;> omega
  have hξl := elementary_transform_apply_of_ne N i η ξ hi j.castSucc
    (hne _ _ (Or.inl rfl) (Or.inl rfl)).symm
    (hne _ _ (Or.inr rfl) (Or.inl rfl)).symm
  have hξr := elementary_transform_apply_of_ne N i η ξ hi j.succ
    (hne _ _ (Or.inl rfl) (Or.inr rfl)).symm
    (hne _ _ (Or.inr rfl) (Or.inr rfl)).symm
  have hζl := elementary_transform_apply_of_ne N j ξ ζ hj i.castSucc
    (hne _ _ (Or.inl rfl) (Or.inl rfl)) (hne _ _ (Or.inl rfl) (Or.inr rfl))
  have hζr := elementary_transform_apply_of_ne N j ξ ζ hj i.succ
    (hne _ _ (Or.inr rfl) (Or.inl rfl)) (hne _ _ (Or.inr rfl) (Or.inr rfl))
  let α : EnsemblePaths N := fun k => η k + ζ k - ξ k
  have hαl : α i.castSucc = η i.castSucc := by
    dsimp only [α]
    rw [hζl, add_sub_cancel_right]
  have hαr : α i.succ = η i.succ := by
    dsimp only [α]
    rw [hζr, add_sub_cancel_right]
  refine ⟨α, ?_, ?_⟩
  · intro t
    have H := hj t
    rw [hξl, hξr] at H
    refine ⟨H.1, H.2.1, fun k => ?_⟩
    change η k t + ζ k t - ξ k t = _
    rw [H.2.2 k]
    ring
  · intro t
    rw [hαl, hαr]
    refine ⟨(hi t).1, (hi t).2.1, fun k => ?_⟩
    change ζ k t = (η k t + ζ k t - ξ k t) + _
    rw [(hi t).2.2 k]
    ring

/-- Swapping adjacent disjoint indices preserves the graph of a finite
composition in the reduced-word argument preceding O'Connell `sym`. -/
theorem transform_steps_commute (N : ℕ) (i j : Fin N)
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (η ξ : EnsemblePaths N) :
    transform_steps N [i, j] η ξ ↔ transform_steps N [j, i] η ξ := by
  constructor
  · rintro ⟨α, hα, β, hβ, hξ⟩
    obtain ⟨γ, hγ, hγβ⟩ := elementary_transform_commute N i j hij η α β hα hβ
    exact ⟨γ, hγ, β, hγβ, hξ⟩
  · rintro ⟨α, hα, β, hβ, hξ⟩
    obtain ⟨γ, hγ, hγβ⟩ := elementary_transform_commute N j i hij.symm η α β hα hβ
    exact ⟨γ, hγ, β, hγβ, hξ⟩

/-- The change from real jump times to positive times in O'Connell `dp`
preserves the integral and its integrability certificate. -/
theorem positiveTime_integral_Ioc (F : ℝ → ℝ) (t : PositiveTime)
    (hF : IntegrableOn F (Ioc 0 t.1) volume) :
    IntegrableOn (fun s : PositiveTime => F s.1) (Iic t)
      (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
    (∫ s in Iic t, F s.1 ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) =
      ∫ s in Ioc 0 t.1, F s := by
  have hpre : (Subtype.val : PositiveTime → ℝ) ⁻¹' Ioc 0 t.1 = Iic t := by
    ext s
    simp only [mem_preimage, mem_Ioc, mem_Iic]
    exact and_iff_right s.2
  have hsub : Ioc 0 t.1 ⊆ Set.range (Subtype.val : PositiveTime → ℝ) := by
    intro s hs
    exact ⟨⟨s, hs.1⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← hpre]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrableOn_iff_comap
      (f := F) (μ := volume) hsub |>.mp hF
  · rw [← integral_indicator measurableSet_Iic]
    have heq : (Iic t).indicator (fun s : PositiveTime => F s.1) =
        fun s : PositiveTime => (Iic t.1).indicator F s.1 := by
      funext s
      rfl
    rw [heq, integral_subtype_comap measurableSet_Ioi,
      setIntegral_indicator measurableSet_Iic]
    rfl

/-- The continuous primitive from time zero used in the scalar calculation
for the braid relation preceding O'Connell `sym`, with its integral certificate. -/
noncomputable def integralPrimitive (f : C(ℝ, ℝ)) :
    {F : C(ℝ, ℝ) // ∀ t : ℝ, IntervalIntegrable f volume 0 t ∧
      F t = ∫ s in (0 : ℝ)..t, f s} :=
  ⟨⟨fun t => ∫ s in (0 : ℝ)..t, f s,
    intervalIntegral.continuous_primitive (fun a b => f.continuous.intervalIntegrable a b) 0⟩,
    fun t => ⟨f.continuous.intervalIntegrable 0 t, rfl⟩⟩

/-- The primitive in the braid calculation preceding O'Connell `sym` starts
at zero. -/
theorem integralPrimitive_zero (f : C(ℝ, ℝ)) : (integralPrimitive f).1 0 = 0 := by
  rw [((integralPrimitive f).2 0).2, intervalIntegral.integral_same]

/-- The derivative of the primitive in the braid calculation preceding
O'Connell `sym` is the original continuous integrand. -/
theorem integralPrimitive_hasDerivAt (f : C(ℝ, ℝ)) (t : ℝ) :
    HasDerivAt (integralPrimitive f).1 (f t) t :=
  (f.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- A nonnegative integrand gives a nonnegative primitive in the braid
calculation preceding O'Connell `sym`. -/
theorem integralPrimitive_nonneg (f : C(ℝ, ℝ))
    (hf : ∀ s, 0 ≤ s → 0 ≤ f s) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (integralPrimitive f).1 t := by
  rw [((integralPrimitive f).2 t).2]
  exact intervalIntegral.integral_nonneg ht (fun s hs => hf s hs.1)

/-- A nonnegative integrand gives an increasing primitive on positive times,
as used at the entrance in the braid calculation preceding O'Connell `sym`. -/
theorem integralPrimitive_mono (f : C(ℝ, ℝ))
    (hf : ∀ s, 0 ≤ s → 0 ≤ f s) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (integralPrimitive f).1 s ≤ (integralPrimitive f).1 t := by
  rw [((integralPrimitive f).2 s).2, ((integralPrimitive f).2 t).2]
  apply intervalIntegral.integral_mono_interval le_rfl hs hst
  · exact (ae_restrict_mem measurableSet_Ioc).mono (fun x hx => hf x hx.1.le)
  · exact f.continuous.intervalIntegrable 0 t

/-- The scalar quotient identity behind the geometric braid relation preceding
O'Connell `sym`. Both iterated integrals are certified continuous primitives;
the quotient integrand is integrable even at the zero entrance. -/
theorem geometric_braid_integral (f g : C(ℝ, ℝ))
    (hf : ∀ s, 0 ≤ s → 0 ≤ f s) (hfp : ∀ s, 0 < s → 0 < f s)
    (hg : ∀ s, 0 ≤ s → 0 ≤ g s) (t : ℝ) (ht : 0 < t) :
    let A := (integralPrimitive f).1
    let G := (integralPrimitive g).1
    let B := (integralPrimitive (g * A)).1
    let C := (integralPrimitive (f * G)).1
    IntervalIntegrable (fun s => f s * B s / (A s) ^ 2) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, f s * B s / (A s) ^ 2) = C t / A t := by
  classical
  let A := (integralPrimitive f).1
  let G := (integralPrimitive g).1
  let B := (integralPrimitive (g * A)).1
  let C := (integralPrimitive (f * G)).1
  change IntervalIntegrable (fun s => f s * B s / (A s) ^ 2) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, f s * B s / (A s) ^ 2) = C t / A t
  have hApos (x : ℝ) (hx : 0 < x) : 0 < A x := by
    rw [((integralPrimitive f).2 x).2]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (f.continuous.intervalIntegrable 0 x) (fun s hs => hfp s hs.1) hx
  have hAnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ A x := integralPrimitive_nonneg f hf x hx
  have hGnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ G x := integralPrimitive_nonneg g hg x hx
  have hBnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ B x :=
    integralPrimitive_nonneg (g * A) (fun s hs => mul_nonneg (hg s hs) (hAnn s hs)) x hx
  have hCnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ C x :=
    integralPrimitive_nonneg (f * G) (fun s hs => mul_nonneg (hf s hs) (hGnn s hs)) x hx
  -- Integration by parts identifies the two ordered sections of the square.
  have hparts (x : ℝ) : B x = A x * G x - C x := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      A.continuous.continuousOn G.continuous.continuousOn
      (fun y _ => integralPrimitive_hasDerivAt f y)
      (fun y _ => integralPrimitive_hasDerivAt g y)
      (f.continuous.intervalIntegrable 0 x) (g.continuous.intervalIntegrable 0 x)
    have heq : (fun y => A y * g y) = fun y => (g * A) y := by
      funext y
      exact mul_comm _ _
    rw [heq, ← ((integralPrimitive (g * A)).2 x).2] at H
    change B x = A x * G x - A 0 * G 0 - ∫ s in (0 : ℝ)..x, (f * G) s at H
    rw [← ((integralPrimitive (f * G)).2 x).2] at H
    simpa only [show A 0 = 0 from integralPrimitive_zero f,
      show G 0 = 0 from integralPrimitive_zero g, zero_mul, sub_zero] using H
  -- Positivity bounds C/A between zero and G, which tends to zero at entrance.
  have hbound (x : ℝ) (hx : 0 < x) : 0 ≤ C x / A x ∧ C x / A x ≤ G x := by
    refine ⟨div_nonneg (hCnn x hx.le) (hAnn x hx.le), ?_⟩
    apply (div_le_iff₀ (hApos x hx)).2
    rw [((integralPrimitive (f * G)).2 x).2, ((integralPrimitive f).2 x).2,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx.le
      ((f * G).continuous.intervalIntegrable 0 x)
      ((continuous_const.mul f.continuous).intervalIntegrable 0 x)
    intro s hs
    change f s * G s ≤ G x * f s
    rw [mul_comm (G x)]
    exact mul_le_mul_of_nonneg_left (integralPrimitive_mono g hg s x hs.1 hs.2) (hf s hs.1)
  have hGlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
      G.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [show G 0 = 0 from integralPrimitive_zero g] using H
  have hlim : Tendsto (fun x => C x / A x) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hGlim
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hbound x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hbound x hx).2
  -- Differentiate C/A away from zero; its derivative is the braid integrand.
  have hderiv (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => C y / A y)
      (f x * B x / (A x) ^ 2) x := by
    have H := (integralPrimitive_hasDerivAt (f * G) x).div
      (integralPrimitive_hasDerivAt f x) (hApos x hx).ne'
    convert H using 1
    change f x * B x / (A x) ^ 2 = (f x * G x * A x - C x * f x) / (A x) ^ 2
    rw [hparts x]
    ring
  let Q : ℝ → ℝ := Function.update (fun x => C x / A x) 0 0
  have hQcont : ContinuousOn Q (Icc 0 t) := by
    rw [continuousOn_update_iff, Icc_sdiff_left]
    exact ⟨C.continuous.continuousOn.div A.continuous.continuousOn
      (fun x hx => (hApos x hx.1).ne'),
      fun _ => hlim.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
  have hQderiv (x : ℝ) (hx : x ∈ Ioo 0 t) :
      HasDerivAt Q (f x * B x / (A x) ^ 2) x := by
    apply (hderiv x hx.1).congr_of_eventuallyEq
    exact (eventually_ne_nhds hx.1.ne').mono (fun y hy => Function.update_of_ne hy _ _)
  have hpos (x : ℝ) (hx : x ∈ Ioo 0 t) : 0 ≤ f x * B x / (A x) ^ 2 :=
    div_nonneg (mul_nonneg (hf x hx.1.le) (hBnn x hx.1.le)) (sq_nonneg _)
  -- The nonnegative derivative theorem supplies integrability at the entrance.
  have hi : IntervalIntegrable (fun s => f s * B s / (A s) ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hQcont hQderiv hpos)
  refine ⟨hi, ?_⟩
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hQcont hQderiv hi
  simpa only [Q, Function.update_of_ne ht.ne', Function.update_self, sub_zero] using H

/-- The coordinate vector of an elementary transform preceding O'Connell `sym`. -/
def simpleRoot (N : ℕ) (i : Fin N) : Fin (N + 1) → ℝ :=
  Pi.single i.castSucc 1 - Pi.single i.succ 1

/-- Updating a coordinate pair changes its own gap by minus twice the update,
as in the braid calculation preceding O'Connell `sym`. -/
theorem simpleRoot_gap_self (N : ℕ) (i : Fin N) :
    simpleRoot N i i.succ - simpleRoot N i i.castSucc = -2 := by
  simp only [simpleRoot, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> norm_num <;> omega

/-- Updating an adjacent pair changes the next gap by the update, as in the
braid calculation preceding O'Connell `sym`. -/
theorem simpleRoot_gap_adjacent (N : ℕ) (i j : Fin N)
    (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    simpleRoot N i j.succ - simpleRoot N i j.castSucc = 1 := by
  simp only [simpleRoot, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> norm_num <;> omega

/-- The three-step braid calculation preceding O'Connell `sym`: continuous
exponential gaps give the two ordered primitive integrals as the final updates.
Strict positivity precedes both logarithms in the displayed formula. -/
theorem transform_steps_braid_formula (N : ℕ) (i j : Fin N)
    (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (η ξ : EnsemblePaths N) (F G : C(ℝ, ℝ))
    (hF : ∀ s : PositiveTime, Real.exp (η i.succ s - η i.castSucc s) = F s.1)
    (hG : ∀ s : PositiveTime, Real.exp (η j.succ s - η j.castSucc s) = G s.1)
    (hFn : ∀ s, 0 ≤ s → 0 ≤ F s) (hGn : ∀ s, 0 ≤ s → 0 ≤ G s)
    (hξ : transform_steps N [i, j, i] η ξ) (t : PositiveTime) :
    let A := (integralPrimitive F).1
    let H := (integralPrimitive G).1
    let B := (integralPrimitive (G * A)).1
    let C := (integralPrimitive (F * H)).1
    0 < B t.1 ∧ 0 < C t.1 ∧ ∀ k : Fin (N + 1),
      ξ k t = η k t + Real.log (C t.1) * simpleRoot N i k +
        Real.log (B t.1) * simpleRoot N j k := by
  obtain ⟨α, hα, β, hβ, γ, hγ, hξ⟩ := hξ
  subst ξ
  let A := (integralPrimitive F).1
  let H := (integralPrimitive G).1
  let B := (integralPrimitive (G * A)).1
  let C := (integralPrimitive (F * H)).1
  have hAint (s : PositiveTime) :
      (∫ u in Iic s, F u.1 ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) = A s.1 :=
    (positiveTime_integral F s).2.trans (((integralPrimitive F).2 s.1).2.symm)
  have hAval (s : PositiveTime) (k : Fin (N + 1)) :
      α k s = η k s + Real.log (A s.1) * simpleRoot N i k := by
    have Hv := (hα s).2.2 k
    simp_rw [hF] at Hv
    rw [hAint] at Hv
    exact Hv
  have hAp (s : PositiveTime) : 0 < A s.1 := by
    have Hp := (hα s).2.1
    simpa only [hF, hAint] using Hp
  -- The middle integral is the primitive of G times the first primitive.
  have hBgap (s : PositiveTime) : Real.exp (α j.succ s - α j.castSucc s) = (G * A) s.1 := by
    rw [hAval, hAval]
    rw [show η j.succ s + Real.log (A s.1) * simpleRoot N i j.succ -
        (η j.castSucc s + Real.log (A s.1) * simpleRoot N i j.castSucc) =
        (η j.succ s - η j.castSucc s) + Real.log (A s.1) *
          (simpleRoot N i j.succ - simpleRoot N i j.castSucc) by ring,
      simpleRoot_gap_adjacent N i j hij, mul_one, Real.exp_add,
      Real.exp_log (hAp s), hG]
    rfl
  have hBint (s : PositiveTime) :
      (∫ u in Iic s, Real.exp (α j.succ u - α j.castSucc u)
        ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) = B s.1 := by
    simp_rw [hBgap]
    exact (positiveTime_integral (G * A) s).2.trans
      (((integralPrimitive (G * A)).2 s.1).2.symm)
  have hBval (s : PositiveTime) (k : Fin (N + 1)) :
      β k s = α k s + Real.log (B s.1) * simpleRoot N j k := by
    have Hv := (hβ s).2.2 k
    rw [hBint] at Hv
    exact Hv
  have hBp (s : PositiveTime) : 0 < B s.1 := by
    simpa only [hBint] using (hβ s).2.1
  -- The last integral is exactly the quotient in the scalar braid identity.
  have hDgap (s : PositiveTime) : Real.exp (β i.succ s - β i.castSucc s) =
      F s.1 * B s.1 / (A s.1) ^ 2 := by
    rw [hBval, hBval, hAval, hAval]
    rw [show (η i.succ s + Real.log (A s.1) * simpleRoot N i i.succ +
        Real.log (B s.1) * simpleRoot N j i.succ) -
        (η i.castSucc s + Real.log (A s.1) * simpleRoot N i i.castSucc +
          Real.log (B s.1) * simpleRoot N j i.castSucc) =
        (η i.succ s - η i.castSucc s) + Real.log (A s.1) *
          (simpleRoot N i i.succ - simpleRoot N i i.castSucc) + Real.log (B s.1) *
          (simpleRoot N j i.succ - simpleRoot N j i.castSucc) by ring,
      simpleRoot_gap_self, simpleRoot_gap_adjacent N j i hij.symm]
    rw [show (η i.succ s - η i.castSucc s) + Real.log (A s.1) * -2 +
        Real.log (B s.1) * 1 =
        (η i.succ s - η i.castSucc s) + Real.log (B s.1) - 2 * Real.log (A s.1) by ring,
      Real.exp_sub, Real.exp_add, show (2 : ℝ) * Real.log (A s.1) =
        Real.log (A s.1) + Real.log (A s.1) by ring, Real.exp_add, Real.exp_log (hBp s),
      Real.exp_log (hAp s), hF]
    ring
  have hFp (x : ℝ) (hx : 0 < x) : 0 < F x := by
    rw [← hF ⟨x, hx⟩]
    exact Real.exp_pos _
  have hscalar := geometric_braid_integral F G hFn hFp hGn t.1 t.2
  have hDint : (∫ s in Iic t, Real.exp (β i.succ s - β i.castSucc s)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) = C t.1 / A t.1 := by
    simp_rw [hDgap]
    exact (positiveTime_integral_Ioc (fun s => F s * B s / (A s) ^ 2) t
      hscalar.1.1).2.trans ((intervalIntegral.integral_of_le t.2.le).symm.trans hscalar.2)
  have hCp : 0 < C t.1 := by
    have Hp := (hγ t).2.1
    rw [hDint] at Hp
    have Hmul := mul_pos Hp (hAp t)
    rwa [div_mul_cancel₀ _ (hAp t).ne'] at Hmul
  refine ⟨hBp t, hCp, fun k => ?_⟩
  have Hv := (hγ t).2.2 k
  rw [hDint, Real.log_div hCp.ne' (hAp t).ne', hBval, hAval] at Hv
  change γ k t = η k t + Real.log (C t.1) * simpleRoot N i k +
    Real.log (B t.1) * simpleRoot N j k
  change γ k t = η k t + Real.log (A t.1) * simpleRoot N i k +
    Real.log (B t.1) * simpleRoot N j k +
      (Real.log (C t.1) - Real.log (A t.1)) * simpleRoot N i k at Hv
  rw [Hv]
  ring

/-- The two three-step outputs agree in the geometric braid relation preceding
O'Connell `sym`, whenever the initial exponential gaps extend continuously to
the zero entrance and both guarded compositions are given. -/
theorem transform_steps_braid_unique (N : ℕ) (i j : Fin N)
    (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (η ξ ζ : EnsemblePaths N) (F G : C(ℝ, ℝ))
    (hF : ∀ s : PositiveTime, Real.exp (η i.succ s - η i.castSucc s) = F s.1)
    (hG : ∀ s : PositiveTime, Real.exp (η j.succ s - η j.castSucc s) = G s.1)
    (hFn : ∀ s, 0 ≤ s → 0 ≤ F s) (hGn : ∀ s, 0 ≤ s → 0 ≤ G s)
    (hξ : transform_steps N [i, j, i] η ξ)
    (hζ : transform_steps N [j, i, j] η ζ) : ξ = ζ := by
  funext k
  apply ContinuousMap.ext
  intro t
  rw [(transform_steps_braid_formula N i j hij η ξ F G hF hG hFn hGn hξ t).2.2 k,
    (transform_steps_braid_formula N j i hij.symm η ζ G F hG hF hGn hFn hζ t).2.2 k]
  ring

/-- A finite word preceding O'Connell `gmy` leaves curves above all its
elementary indices unchanged. -/
theorem transform_steps_apply_above (N : ℕ) (word : List (Fin N))
    (η ξ : EnsemblePaths N) (h : transform_steps N word η ξ)
    (j : Fin (N + 1)) (hj : ∀ i ∈ word, i.1 + 1 < j.1) : ξ j = η j := by
  induction word generalizing η with
  | nil => exact congrArg (fun ζ => ζ j) h
  | cons i word ih =>
    obtain ⟨ζ, hζ, hξ⟩ := h
    have hij := hj i List.mem_cons_self
    have htail := ih ζ hξ (fun q hq => hj q (List.mem_cons_of_mem i hq))
    exact htail.trans (elementary_transform_apply_of_ne N i η ζ hζ j
      (fun he => by have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this; omega)
      (fun he => by have := congrArg Fin.val he; simp only [Fin.val_succ] at this; omega))

/-- The indices of a descending sweep preceding O'Connell `gmy` are below
the length of that sweep. -/
theorem mem_descendingWord_lt (N r : ℕ) (hr : r ≤ N) (i : Fin N)
    (hi : i ∈ descendingWord N r hr) : i.1 < r := by
  obtain ⟨j, _, he⟩ := List.mem_map.mp hi
  exact he ▸ j.2

/-- The indices of the completed sweeps preceding O'Connell `gmy` are below
the number of completed sweeps. -/
theorem mem_prefixWord_lt (N k : ℕ) (hk : k ≤ N) (i : Fin N)
    (hi : i ∈ prefixWord N k hk) : i.1 < k := by
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hi
  have hiq := mem_descendingWord_lt N (q.1 + 1) _ i hq
  omega

/-- Before the next sweep in O'Connell `gmy`, its new last curve is still
the original input curve. -/
theorem transform_prefix_apply_above (N k : ℕ) (hk : k ≤ N)
    (w : InputPaths N) (η : EnsemblePaths N)
    (hη : transform_steps N (prefixWord N k hk) (positiveRestriction N w) η)
    (j : Fin (N + 1)) (hj : k < j.1) : η j = positiveRestriction N w j := by
  apply transform_steps_apply_above N _ _ _ hη j
  intro i hi
  have := mem_prefixWord_lt N k hk i hi
  omega

/-- The last curve in a new sweep of O'Connell's transform, preceding `dp`,
is obtained by integrating the preceding last curve against the new input.
The remaining elementary steps do not touch this coordinate. -/
theorem transform_prefix_successor_last (N k : ℕ) (hk : k + 1 ≤ N)
    (w : InputPaths N) (ξ : EnsemblePaths N)
    (hξ : transform_steps N (prefixWord N (k + 1) hk) (positiveRestriction N w) ξ) :
    ∃ η : EnsemblePaths N,
      transform_steps N (prefixWord N k (by omega)) (positiveRestriction N w) η ∧
      ∀ t : PositiveTime,
        IntegrableOn (fun s : PositiveTime => Real.exp
          (positiveRestriction N w ⟨k + 1, by omega⟩ s - η ⟨k, by omega⟩ s))
          (Iic t) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
        0 < (∫ s in Iic t, Real.exp
          (positiveRestriction N w ⟨k + 1, by omega⟩ s - η ⟨k, by omega⟩ s)
          ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) ∧
        ξ ⟨k + 1, by omega⟩ t = positiveRestriction N w ⟨k + 1, by omega⟩ t -
          Real.log (∫ s in Iic t, Real.exp
            (positiveRestriction N w ⟨k + 1, by omega⟩ s - η ⟨k, by omega⟩ s)
            ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) := by
  -- Separate the completed prefix from the next descending sweep.
  rw [prefixWord_succ, transform_steps_append] at hξ
  obtain ⟨η, hη, hsweep⟩ := hξ
  rw [descendingWord_succ] at hsweep
  obtain ⟨ζ, hζ, htail⟩ := hsweep
  have hnew := transform_prefix_apply_above N k (by omega) w η hη
    ⟨k + 1, by omega⟩ (by change k < k + 1; omega)
  -- The first elementary step is the only one touching the new last curve.
  have hlast : ξ ⟨k + 1, by omega⟩ = ζ ⟨k + 1, by omega⟩ := by
    apply transform_steps_apply_above N _ _ _ htail ⟨k + 1, by omega⟩
    intro i hi
    have := mem_descendingWord_lt N k _ i hi
    change i.1 + 1 < k + 1
    omega
  refine ⟨η, hη, fun t => ?_⟩
  have hstep := hζ t
  have hsucc : Fin.succ (⟨k, hk⟩ : Fin N) = ⟨k + 1, by omega⟩ := rfl
  have hcast : Fin.castSucc (⟨k, hk⟩ : Fin N) = ⟨k, by omega⟩ := rfl
  simp only [hsucc, hcast] at hstep
  rw [hnew] at hstep
  refine ⟨hstep.1, hstep.2.1, ?_⟩
  rw [hlast]
  have hv := hstep.2.2 (⟨k + 1, by omega⟩ : Fin (N + 1))
  have hne : (⟨k + 1, by omega⟩ : Fin (N + 1)) ≠ ⟨k, by omega⟩ := by
    exact fun he => (by have := congrArg Fin.val he; dsimp only at this; omega)
  rw [hnew] at hv
  simpa only [Pi.single_apply, ite_eq_right hne, ite_true, zero_sub, mul_neg_one,
    ← sub_eq_add_neg] using hv

end PathLaws.Polymer.OCY

end
