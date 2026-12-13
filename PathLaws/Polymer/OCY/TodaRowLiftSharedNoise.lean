module

public import PathLaws.Polymer.OCY.TodaDoobGenerator
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! # Shared increments in the Toda row lift

O'Connell, Section 8: the lower diffusion also drives all but the last upper
coordinate. The final independent scalar is treated separately.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8: the common increments embed in both rows, with a
zero final upper increment. -/
noncomputable def rowSharedLinear (n : ℕ) :
    TodaState n →L[ℝ] TodaState (n + 1) × TodaState n :=
  (ContinuousLinearMap.pi
    (Fin.snoc (fun i : Fin (n + 1) =>
      (ContinuousLinearMap.proj i : TodaState n →L[ℝ] ℝ))
      (0 : TodaState n →L[ℝ] ℝ))).prod
    (ContinuousLinearMap.id ℝ (TodaState n))

/-- O'Connell, Section 8: evaluation of the shared-increment embedding. -/
theorem rowSharedLinear_apply (n : ℕ) (y : TodaState n) :
    rowSharedLinear n y = (Fin.snoc y 0, y) := by
  apply Prod.ext
  · funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [rowSharedLinear, Fin.snoc_last]
    · simp [rowSharedLinear, Fin.snoc_castSucc]
  · rfl

private theorem shared_pullback_compact (n : ℕ)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hc : HasCompactSupport f)
    (z : TodaState (n + 1) × TodaState n) :
    HasCompactSupport (fun y => f (rowSharedLinear n (y - z.2) + z)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hc.isCompact.image continuous_snd)
  intro y hy
  refine ⟨rowSharedLinear n (y - z.2) + z, subset_tsupport f hy, ?_⟩
  change (rowSharedLinear n (y - z.2)).2 + z.2 = y
  rw [rowSharedLinear_apply, sub_add_cancel]

private theorem shared_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (z u v : E) :
    fderiv ℝ (fun p => fderiv ℝ f p (u + v)) z (u + v) =
      fderiv ℝ (fun p => fderiv ℝ f p u) z u +
      fderiv ℝ (fun p => fderiv ℝ f p v) z v +
      2 * fderiv ℝ (fun p => fderiv ℝ f p u) z v := by
  have hd (a b : E) : fderiv ℝ (fun p => fderiv ℝ f p a) z b =
      fderiv ℝ (fderiv ℝ f) z b a := by
    rw [fderiv_clm_apply
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const a)]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      fderiv_const_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [hd, hd, hd, hd]
  have hsym := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) u v
  simp only [map_add, add_apply]
  rw [hsym]
  ring

/-- O'Connell, Section 8: the lower Toda generator, pulled back along the
affine shared-increment map, supplies both lower and shared upper diagonals,
the mixed coefficient one, and both logarithmic drifts. The literal density
also has mass one at every elapsed time. -/
theorem toda_row_lift_shared_noise_generator (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let E := U × V
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let Q := fun t y => (brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R t y v))
    let H₀ := fun (t : ℝ≥0) (z : E) (v : InputPaths n) =>
      (z.1 + (Fin.snoc (fun i => v i t) 0 : U),
        ((fun i => z.2 i + v i t) : V))
  let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
  let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let γ := fun (y : V) (i : Fin (n + 1)) =>
      fderiv ℝ ψ y (Pi.single i 1) / ψ y
    (∀ t y, IsProbabilityMeasure (Q t y)) ∧
    ∀ (z : E) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ t, Integrable (fun v => f (H₀ t z v)) (Q t z.2)) ∧
      Tendsto (fun t : ℝ =>
        ((∫ v, f (H₀ t.toNNReal z v) ∂Q t.toNNReal z.2) - f z) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * ((∑ i : Fin (n + 1),
          fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (X i.castSucc)) +
          ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
          (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
          ∑ i : Fin (n + 1), γ z.2 i *
            (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))) := by
  classical
  intro U V E R Q H₀ X Y γ
  -- Identify the semigroup's selected witness before invoking its generator.
  obtain ⟨Ψ, hs, hΨ, htransition⟩ := exists_smooth_whittaker_doob_semigroup_generator n
  have heq : Ψ = ψ := funext fun y =>
    (existsUnique_whittaker_value n y).unique (hΨ y) (hψ y)
  subst Ψ
  obtain ⟨hcert, K, hsem, hgen, hK⟩ := htransition W hW
  have hprob (t y) : IsProbabilityMeasure (Q t y) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hcert y t).2.2.1
        (ae_of_all _ fun v => le_of_lt ((hcert y t).2.1 v)),
      (hcert y t).2.2.2, ENNReal.ofReal_one]
  refine ⟨hprob, ?_⟩
  intro z f hf hfc
  let A := rowSharedLinear n
  let b := z - A z.2
  let B := fun y => A y + b
  let g := fun y => f (B y)
  have hB (y : V) : B y = rowSharedLinear n (y - z.2) + z := by
    dsimp only [B, b, A]
    rw [map_sub]
    abel
  have hB0 : B z.2 = z := by simp only [B, b, add_sub_cancel]
  have hAz : A z.2 + b = z := hB0
  have hg : ContDiff ℝ ∞ g := hf.comp (A.contDiff.add contDiff_const)
  have hgc : HasCompactSupport g := by
    simpa only [g, hB] using shared_pullback_compact n f hfc z
  have hdir (i : Fin (n + 1)) : A (Pi.single i 1) = X i.castSucc + Y i := by
    rw [rowSharedLinear_apply]
    apply Prod.ext
    · funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.snoc_last, X, Y, Prod.mk_add_mk,
          add_zero, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
      · simp only [Fin.snoc_castSucc, X, Y, Prod.mk_add_mk,
          add_zero, Pi.single_apply, Fin.castSucc_inj]
    · simp only [X, Y, Prod.mk_add_mk, zero_add]
  have hfirst (i : Fin (n + 1)) : fderiv ℝ g z.2 (Pi.single i 1) =
      fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc) := by
    have h := ((hf.differentiable (by simp) (B z.2)).hasFDerivAt.comp z.2
      (A.hasFDerivAt.add_const b)).fderiv
    change fderiv ℝ (f ∘ B) z.2 (Pi.single i 1) = _
    rw [h, ContinuousLinearMap.comp_apply, hB0, hdir, map_add, add_comm]
  have hsecond (i : Fin (n + 1)) :
      fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) z.2 (Pi.single i 1) =
        fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (X i.castSucc) +
        fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i) +
        2 * fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i) := by
    rw [PathLaws.hessian_affine_pullback f hf A b, hAz, hdir]
    exact shared_second f hf z (X i.castSucc) (Y i)
  -- The accepted lower generator acts on the compact affine pullback.
  obtain ⟨hgi, r, hr, hd⟩ := hgen z.2 g hg hgc
  have hvalue : r = (1 / 2 : ℝ) * ((∑ i : Fin (n + 1),
      fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (X i.castSucc)) +
      ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      ∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) := by
    rw [hr.2.2.2]
    simp_rw [hfirst, hsecond, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hendpoint (t : ℝ≥0) (v : InputPaths n) :
      B (fun i => z.2 i + v i t) = H₀ t z v := by
    rw [hB, rowSharedLinear_apply]
    have he : (fun i => z.2 i + v i t) - z.2 = fun i => v i t := by
      funext i
      exact add_sub_cancel_left _ _
    rw [he]
    exact Prod.ext (add_comm _ _) (by funext i; exact add_comm _ _)
  have hmap (t : ℝ≥0) :
      (∫ y, g y ∂K t z.2) = ∫ v, f (H₀ t z v) ∂Q t z.2 := by
    rw [hK]
    have hm : Measurable (fun v : InputPaths n => fun i => z.2 i + v i t) :=
      Measurable.of_eval fun i => measurable_const.add
        ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
    rw [integral_map hm.aemeasurable hg.continuous.aestronglyMeasurable]
    simp only [g, hendpoint]
    rfl
  have hi (t : ℝ≥0) : Integrable (fun v => f (H₀ t z v)) (Q t z.2) := by
    have ht := hgi t
    have hm : Measurable (fun v : InputPaths n => fun i => z.2 i + v i t) :=
      Measurable.of_eval fun i => measurable_const.add
        ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
    rw [hK t (Prod.snd z), integrable_map_measure hg.continuous.aestronglyMeasurable
      hm.aemeasurable] at ht
    simpa only [g, Function.comp_def, hendpoint] using ht
  refine ⟨hi, ?_⟩
  -- Time zero is the identity; the within-Ici derivative yields the right quotient.
  have hz : (∫ y, g y ∂K (0 : ℝ≥0) z.2) = f z := by
    rw [hsem.2.1, Kernel.id_apply, integral_dirac]
    exact congrArg f hB0
  have ht := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mp hd.Ioi_of_Ici
  have ht' : Tendsto (fun t : ℝ => slope
      (fun u : ℝ => ∫ y, g y ∂K u.toNNReal z.2) 0 t) (𝓝[>] 0) (𝓝 r) := ht
  simp only [slope_def_field, sub_zero, Real.toNNReal_zero] at ht'
  rw [hz] at ht'
  simpa only [hmap, hvalue] using ht'

end PathLaws.Polymer.OCY
