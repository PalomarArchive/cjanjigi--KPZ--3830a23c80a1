module

public import PathLaws.Polymer.OCY.TodaIntertwining

@[expose] public section

/-! # The Toda link on joint-row tests

O'Connell, Section 7, equation `i3`, at zero drift.
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace PathLaws.Polymer.OCY

private theorem smooth_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
  (hf.fderiv_right (by simp only [ENat.coe_top_add_one, le_refl])).clm_apply contDiff_const

private theorem compact_section {E U : Type} [TopologicalSpace E] [TopologicalSpace U]
    [T2Space U] {f : E × U → ℝ} (hfc : HasCompactSupport f) (x : E) :
    HasCompactSupport (fun y => f (x, y)) := by
  have hK := hfc.image continuous_snd
  apply HasCompactSupport.intro' hK hK.isClosed
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hxy
  exact hy ⟨(x, y), hxy, rfl⟩

private theorem first_affine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → ℝ) (hf : ContDiff ℝ ∞ f)
    (A : E →L[ℝ] F) (b : F) (x v : E) :
    fderiv ℝ (fun z => f (A z + b)) x v = fderiv ℝ f (A x + b) (A v) := by
  have hd := (hf.differentiable (by simp) (A x + b)).hasFDerivAt.comp x
    (A.hasFDerivAt.add_const b)
  change fderiv ℝ (f ∘ (fun z => A z + b)) x v = _
  rw [hd.fderiv]
  rfl

private theorem diagonal_iterated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) =
      fderiv ℝ (fun p => fderiv ℝ f p v) x v := by
  have hd := hf.differentiable_iteratedFDeriv
    (show (1 : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.natCast_lt_top 1) x
  simpa only [iteratedFDeriv_one_apply, Fin.tail] using
    (hd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 => v))

private theorem hessian_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q f : E → ℝ) (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (p v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => q w * f w) z v) p v =
      fderiv ℝ (fun z => fderiv ℝ q z v) p v * f p +
        2 * (fderiv ℝ q p v * fderiv ℝ f p v) +
          q p * fderiv ℝ (fun z => fderiv ℝ f z v) p v := by
  have hd (z) : fderiv ℝ (fun w => q w * f w) z v =
      q z * fderiv ℝ f z v + f z * fderiv ℝ q z v := by
    rw [fderiv_fun_mul (hq.differentiable (by simp) z) (hf.differentiable (by simp) z)]
    rfl
  simp_rw [hd]
  rw [fderiv_fun_add (f := fun z => q z * fderiv ℝ f z v)
    (g := fun z => f z * fderiv ℝ q z v)
    ((hq.differentiable (by simp) p).mul ((smooth_direction hf v).differentiable (by simp) p))
    ((hf.differentiable (by simp) p).mul ((smooth_direction hq v).differentiable (by simp) p)),
    fderiv_fun_mul (hq.differentiable (by simp) p)
      ((smooth_direction hf v).differentiable (by simp) p),
    fderiv_fun_mul (hf.differentiable (by simp) p)
      ((smooth_direction hq v).differentiable (by simp) p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem link_first (n : ℕ) :
    let q : TodaState (n + 1) × TodaState n → ℝ := fun p =>
      Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (p.2 i - p.1 i.castSucc) + Real.exp (p.1 i.succ - p.2 i)))
    ∀ p,
      (∀ j : Fin (n + 2), fderiv ℝ q p (Pi.single j 1, 0) = q p *
        ((Fin.snoc (fun i => Real.exp (p.2 i - p.1 i.castSucc)) 0 : TodaState (n + 1)) j -
          (Fin.cons 0 (fun i => Real.exp (p.1 i.succ - p.2 i)) : TodaState (n + 1)) j)) ∧
      (∀ i : Fin (n + 1), fderiv ℝ q p (0, Pi.single i 1) =
        q p * (Real.exp (p.1 i.succ - p.2 i) - Real.exp (p.2 i - p.1 i.castSucc))) := by
  classical
  intro q p
  let E := TodaState (n + 1) × TodaState n
  let Px (j : Fin (n + 2)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let Py (i : Fin (n + 1)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let a := fun i => Real.exp (p.2 i - p.1 i.castSucc)
  let b := fun i => Real.exp (p.1 i.succ - p.2 i)
  have hd (z : E) : HasFDerivAt q
      (q z • -(∑ i, (Real.exp (z.2 i - z.1 i.castSucc) • (Py i - Px i.castSucc) +
        Real.exp (z.1 i.succ - z.2 i) • (Px i.succ - Py i)))) z := by
    apply HasFDerivAt.exp
    apply HasFDerivAt.neg
    apply HasFDerivAt.fun_sum
    intro i _
    exact ((Py i - Px i.castSucc).hasFDerivAt.exp).add
      ((Px i.succ - Py i).hasFDerivAt.exp)
  have heval (v : E) : fderiv ℝ q p v = q p *
      (-∑ i, (a i * (v.2 i - v.1 i.castSucc) + b i * (v.1 i.succ - v.2 i))) := by
    rw [(hd p).fderiv]
    simp only [smul_apply, smul_eq_mul, neg_apply, sum_apply, add_apply, sub_apply,
      Px, Py, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  have hcast (c : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
      (∑ i, c i * (Pi.single j 1 : TodaState (n + 1)) i.castSucc) =
        (Fin.snoc c 0 : TodaState (n + 1)) j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Pi.single_apply, Fin.castSucc_ne_last, ite_false, mul_zero,
        Finset.sum_const_zero, Fin.snoc_last]
    · simp only [Pi.single_apply, Fin.castSucc_inj, mul_ite, mul_one, mul_zero,
        Fintype.sum_ite_eq', Fin.snoc_castSucc]
  have hsucc (c : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
      (∑ i, c i * (Pi.single j 1 : TodaState (n + 1)) i.succ) =
        (Fin.cons 0 c : TodaState (n + 1)) j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Pi.single_apply, Fin.succ_ne_zero, ite_false, mul_zero,
        Finset.sum_const_zero, Fin.cons_zero]
    · simp only [Pi.single_apply, Fin.succ_inj, mul_ite, mul_one, mul_zero,
        Fintype.sum_ite_eq', Fin.cons_succ]
  constructor
  · intro j
    rw [heval]
    simp only [Pi.zero_apply, zero_sub, sub_zero, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, hcast, hsucc]
    dsimp only [a, b]
    ring
  · intro i
    rw [heval]
    simp only [Pi.zero_apply, zero_sub, sub_zero, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq']
    dsimp only [a, b]
    ring

private theorem weighted_section {E U : Type} [TopologicalSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasureSpace U] [BorelSpace U] [IsFiniteMeasureOnCompacts (volume : Measure U)]
    (c g : E × U → ℝ)
    (hc : Continuous c) (hg : Continuous g) (hgc : HasCompactSupport g) (x : E) :
    Integrable (fun y => c (x, y) * g (x, y)) :=
  ((hc.mul hg).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (compact_section hgc x).mul_left

private theorem first_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [volume.IsAddHaarMeasure (G := E)]
    (q g : E → ℝ) (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : E) :
    Integrable (fun y => fderiv ℝ q y v * g y) ∧
    Integrable (fun y => q y * fderiv ℝ g y v) ∧
    (∫ y, q y * fderiv ℝ g y v) = -∫ y, fderiv ℝ q y v * g y := by
  have h1 : Integrable (fun y => fderiv ℝ q y v * g y) :=
    ((smooth_direction hq v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left
  have h2 : Integrable (fun y => q y * fderiv ℝ g y v) :=
    (hq.continuous.mul (smooth_direction hg v).continuous).integrable_of_hasCompactSupport
      (hgc.fderiv_apply ℝ v).mul_left
  have h3 : Integrable (fun y => q y * g y) :=
    (hq.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  exact ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun y _ => hq.differentiable (by simp) y) (fun y _ => hg.differentiable (by simp) y)⟩

/-- O'Connell, Section 7, equation `i3`: the zero-drift Toda link intertwines
the upper Toda operator with the joint-row operator on smooth compact tests.
The mixed derivatives have coefficient two, as dictated by Section 8. -/
theorem toda_joint_link_operator_intertwining_zero_drift (n : ℕ)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    let X := fun j : Fin (n + 2) => (Pi.single j 1, (0 : TodaState n))
    let Y := fun i : Fin (n + 1) => ((0 : TodaState (n + 1)), Pi.single i 1)
    let a := fun (p : TodaState (n + 1) × TodaState n) (i : Fin (n + 1)) =>
      Real.exp (p.2 i - p.1 i.castSucc)
    let b := fun (p : TodaState (n + 1) × TodaState n) (i : Fin (n + 1)) =>
      Real.exp (p.1 i.succ - p.2 i)
    let q := fun p => Real.exp (-∑ i, (a p i + b p i))
    let d : (TodaState (n + 1) × TodaState n) → TodaState (n + 1) := fun p =>
      (Fin.snoc (b p) 0 : TodaState (n + 1)) - Fin.cons 0 (b p)
    let V := fun (m : ℕ) (z : TodaState m) => ∑ i : Fin m, Real.exp (z i.succ - z i.castSucc)
    let G := fun x => ∫ y, q (x, y) * f (x, y)
    let A := fun p =>
      (∑ j : Fin (n + 2), fderiv ℝ (fun z => fderiv ℝ f z (X j)) p (X j)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (Y i)) p (Y i)) -
      2 * V n p.2 * f p +
      2 * (∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (X i.castSucc)) p (Y i)) +
      2 * (∑ j : Fin (n + 2), d p j * fderiv ℝ f p (X j))
    (∀ x, Integrable (fun y => q (x, y) * f (x, y))) ∧
    (∀ x, Integrable (fun y => q (x, y) * A (x, y))) ∧ ContDiff ℝ ∞ G ∧
    ∀ x, (∑ j : Fin (n + 2), fderiv ℝ
      (fun z => fderiv ℝ G z (Pi.single j 1)) x (Pi.single j 1)) -
      2 * V (n + 1) x * G x = ∫ y, q (x, y) * A (x, y) := by
  classical
  intro X Y a b q d V G A
  let E := TodaState (n + 1) × TodaState n
  let F := fun (x : TodaState (n + 1)) (y : TodaState n) => q (x, y) * f (x, y)
  have hq : ContDiff ℝ ∞ q := by dsimp only [q, a, b]; fun_prop
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hq.mul hf
  have hfs (x) : ContDiff ℝ ∞ (fun y => f (x, y)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hqs (x) : ContDiff ℝ ∞ (fun y => q (x, y)) :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  -- The lower projection of the joint support is one compact support for the entire family.
  have hK := hfc.image continuous_snd
  obtain ⟨hi, hb⟩ := MeasureTheory.compact_family_derivatives_locally_dominated volume F hF
    (Prod.snd '' tsupport f) hK (fun x y hy => by
      dsimp only [F]
      have hxy : (x, y) ∉ tsupport f := fun h => hy ⟨(x, y), h, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hxy, mul_zero])
  have hG : ContDiff ℝ ∞ G :=
    MeasureTheory.contDiff_integral_of_locally_dominated volume F hF hi hb
  obtain ⟨hdi, hd⟩ :=
    MeasureTheory.iteratedFDeriv_integral_of_locally_dominated volume F hF hi hb
  -- Transfer each scalar coordinate of the upper Hessian through the actual integral.
  have htwo (x) (j : Fin (n + 2)) :
      Integrable (fun y => fderiv ℝ
        (fun p => fderiv ℝ (fun z => q z * f z) p (X j)) (x, y) (X j)) ∧
      fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) x (Pi.single j 1) =
        ∫ y, fderiv ℝ (fun p => fderiv ℝ (fun z => q z * f z) p (X j)) (x, y) (X j) := by
    have heval := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 => TodaState (n + 1)) ℝ (fun _ => Pi.single j 1)).integrable_comp (hdi 2 x)
    have he (y) : iteratedFDeriv ℝ 2 (fun z => F z y) x (fun _ => Pi.single j 1) =
        fderiv ℝ (fun p => fderiv ℝ (fun z => q z * f z) p (X j)) (x, y) (X j) := by
      rw [diagonal_iterated (fun z => F z y)
        ((hq.mul hf).comp (contDiff_id.prodMk contDiff_const))]
      have h := PathLaws.hessian_affine_pullback (fun z => q z * f z) (hq.mul hf)
        (ContinuousLinearMap.inl ℝ _ _) (0, y) x (Pi.single j 1)
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using h
    refine ⟨heval.congr (ae_of_all _ he), ?_⟩
    have h := congrArg (fun T => T (fun _ : Fin 2 => Pi.single j 1)) (hd 2 x)
    rw [ContinuousMultilinearMap.integral_apply (hdi 2 x), diagonal_iterated _ hG] at h
    exact h.trans (integral_congr_ae (ae_of_all _ he))
  have hdx (j) := smooth_direction hf (X j)
  have hhx (j) := smooth_direction (hdx j) (X j)
  have hmix (i) := smooth_direction (hdx i.castSucc) (Y i)
  have hdc (j) := hfc.fderiv_apply ℝ (X j)
  have hxc (j) := (hdc j).fderiv_apply ℝ (X j)
  have hmc (i) := (hdc i.castSucc).fderiv_apply ℝ (Y i)
  -- Continuous weights times sections of the test or its derivatives are integrable.
  have hw (c g : E → ℝ) (hc : Continuous c) (hg : ContDiff ℝ ∞ g)
      (hgc : HasCompactSupport g) (x) := weighted_section c g hc hg.continuous hgc x
  have ha (i : Fin (n + 1)) : Continuous (fun p => q p * a p i) := by
    apply hq.continuous.mul; dsimp only [a]; fun_prop
  have hb' (i : Fin (n + 1)) : Continuous (fun p => q p * b p i) := by
    apply hq.continuous.mul; dsimp only [b]; fun_prop
  have hgrad := link_first n
  change ∀ p, _ at hgrad
  have hgradx (p : E) (j : Fin (n + 2)) : fderiv ℝ q p (X j) =
      q p * ((Fin.snoc (a p) 0 : TodaState (n + 1)) j -
        (Fin.cons 0 (b p) : TodaState (n + 1)) j) :=
    (hgrad p).1 j
  have hgrady (p : E) (i : Fin (n + 1)) : fderiv ℝ q p (Y i) =
      q p * (b p i - a p i) := (hgrad p).2 i
  have hdiff (j) : Continuous (fun z : E => fderiv ℝ q z (X j)) :=
    (smooth_direction hq (X j)).continuous
  suffices hfinish : ∀ x, Integrable (fun y => q (x, y) * A (x, y)) ∧
      (∑ j : Fin (n + 2), fderiv ℝ
        (fun z => fderiv ℝ G z (Pi.single j 1)) x (Pi.single j 1)) -
          2 * V (n + 1) x * G x = ∫ y, q (x, y) * A (x, y) from
    ⟨hi, fun x => (hfinish x).1, hG, fun x => (hfinish x).2⟩
  intro x
  let U := fun y => ∑ j : Fin (n + 2), fderiv ℝ (fun z => fderiv ℝ f z (X j)) (x, y) (X j)
  let L := fun y => (∑ i : Fin (n + 1), fderiv ℝ
    (fun z => fderiv ℝ f z (Y i)) (x, y) (Y i)) - 2 * V n y * f (x, y)
  let M := fun y => ∑ i : Fin (n + 1), fderiv ℝ
    (fun z => fderiv ℝ f z (X i.castSucc)) (x, y) (Y i)
  let R := fun y => ∑ j : Fin (n + 2), d (x, y) j * fderiv ℝ f (x, y) (X j)
  let T := fun y => ∑ j : Fin (n + 2), fderiv ℝ q (x, y) (X j) * fderiv ℝ f (x, y) (X j)
  let P := fun y => ((∑ j : Fin (n + 2), fderiv ℝ
    (fun z => fderiv ℝ q z (X j)) (x, y) (X j)) - 2 * V (n + 1) x * q (x, y)) * f (x, y)
  have hUj (j) := hw q _ hq.continuous (hhx j) (hxc j) x
  have hMj (i) := hw q _ hq.continuous (hmix i) (hmc i) x
  have hTj (j) := hw _ _ (hdiff j) (hdx j) (hdc j) x
  have hRj (j) : Integrable (fun y => q (x, y) * (d (x, y) j * fderiv ℝ f (x, y) (X j))) := by
    have hc : Continuous (fun p : E => q p * d p j) := by
      apply hq.continuous.mul
      dsimp only [d, b, Pi.sub_apply]
      fun_prop
    exact (hw _ _ hc (hdx j) (hdc j) x).congr (ae_of_all _ fun y => by ring)
  have hUi : Integrable (fun y => q (x, y) * U y) := by
    simpa only [U, Finset.mul_sum] using integrable_finsetSum Finset.univ (fun j _ => hUj j)
  have hMi : Integrable (fun y => q (x, y) * M y) := by
    simpa only [M, Finset.mul_sum] using integrable_finsetSum Finset.univ (fun i _ => hMj i)
  have hRi : Integrable (fun y => q (x, y) * R y) := by
    simpa only [R, Finset.mul_sum] using integrable_finsetSum Finset.univ (fun j _ => hRj j)
  have hTi : Integrable T := integrable_finsetSum Finset.univ (fun j _ => hTj j)
  -- The accepted link identity and two integrations by parts handle the pure-link Hessian.
  have hlow (i : Fin (n + 1)) (y) : fderiv ℝ
      (fun z => fderiv ℝ (fun w => f (x, w)) z (Pi.single i 1)) y (Pi.single i 1) =
      fderiv ℝ (fun z => fderiv ℝ f z (Y i)) (x, y) (Y i) := by
    have h := PathLaws.hessian_affine_pullback f hf
      (ContinuousLinearMap.inr ℝ _ _) (x, 0) y (Pi.single i 1)
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
  have hupper (j : Fin (n + 2)) (y) : fderiv ℝ
      (fun z => fderiv ℝ (fun w => q (w, y)) z (Pi.single j 1)) x (Pi.single j 1) =
      fderiv ℝ (fun z => fderiv ℝ q z (X j)) (x, y) (X j) := by
    have h := PathLaws.hessian_affine_pullback q hq
      (ContinuousLinearMap.inl ℝ _ _) (0, y) x (Pi.single j 1)
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using h
  have hp := toda_link_integral_identity n 0 x (fun y => f (x, y)) (hfs x) (compact_section hfc x)
  simp only [zero_mul, zero_sub, zero_pow (by decide : 2 ≠ 0), add_zero] at hp
  change Integrable (fun y => ((∑ j : Fin (n + 2), fderiv ℝ
    (fun z => fderiv ℝ (fun w => q (w, y)) z (Pi.single j 1)) x (Pi.single j 1)) -
    2 * V (n + 1) x * q (x, y)) * f (x, y)) ∧
    Integrable (fun y => q (x, y) * ((∑ i : Fin (n + 1), fderiv ℝ
      (fun z => fderiv ℝ (fun w => f (x, w)) z (Pi.single i 1)) y (Pi.single i 1)) -
      2 * V n y * f (x, y))) ∧
    (∫ y, ((∑ j : Fin (n + 2), fderiv ℝ
      (fun z => fderiv ℝ (fun w => q (w, y)) z (Pi.single j 1)) x (Pi.single j 1)) -
      2 * V (n + 1) x * q (x, y)) * f (x, y)) =
    ∫ y, q (x, y) * ((∑ i : Fin (n + 1), fderiv ℝ
      (fun z => fderiv ℝ (fun w => f (x, w)) z (Pi.single i 1)) y (Pi.single i 1)) -
      2 * V n y * f (x, y)) at hp
  simp_rw [hupper, hlow] at hp
  have hPi : Integrable P := hp.1
  have hLi : Integrable (fun y => q (x, y) * L y) := hp.2.1
  have hPL : (∫ y, P y) = ∫ y, q (x, y) * L y := hp.2.2
  -- A first integration by parts replaces each a-edge by its b-edge and a mixed derivative.
  have hparts (i : Fin (n + 1)) :
      (∫ y, q (x, y) * a (x, y) i * fderiv ℝ f (x, y) (X i.castSucc)) =
      (∫ y, q (x, y) * b (x, y) i * fderiv ℝ f (x, y) (X i.castSucc)) +
        ∫ y, q (x, y) * fderiv ℝ (fun z => fderiv ℝ f z (X i.castSucc)) (x, y) (Y i) := by
    let g := fun y => fderiv ℝ f (x, y) (X i.castSucc)
    have hg : ContDiff ℝ ∞ g := (hdx i.castSucc).comp (contDiff_const.prodMk contDiff_id)
    have hg' (y) : fderiv ℝ g y (Pi.single i 1) =
        fderiv ℝ (fun z => fderiv ℝ f z (X i.castSucc)) (x, y) (Y i) := by
      have h := first_affine _ (hdx i.castSucc)
        (ContinuousLinearMap.inr ℝ _ _) (x, 0) y (Pi.single i 1)
      simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
    have hq' (y) : fderiv ℝ (fun z => q (x, z)) y (Pi.single i 1) =
        q (x, y) * (b (x, y) i - a (x, y) i) := by
      have h := first_affine q hq (ContinuousLinearMap.inr ℝ _ _) (x, 0) y (Pi.single i 1)
      have h' : fderiv ℝ (fun z => q (x, z)) y (Pi.single i 1) = fderiv ℝ q (x, y) (Y i) := by
        simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
      exact h'.trans (hgrady (x, y) i)
    have he := (first_parts _ g (hqs x) hg (compact_section (hdc i.castSucc) x) (Pi.single i 1)).2.2
    simp_rw [hq', hg'] at he
    have hai := hw _ _ (ha i) (hdx i.castSucc) (hdc i.castSucc) x
    have hbi := hw _ _ (hb' i) (hdx i.castSucc) (hdc i.castSucc) x
    have heq (y) : q (x, y) * (b (x, y) i - a (x, y) i) * g y =
        q (x, y) * b (x, y) i * g y - q (x, y) * a (x, y) i * g y := by ring
    simp_rw [heq] at he
    rw [integral_sub hbi hai] at he
    linarith only [he]
  have hTR : (∫ y, T y) = (∫ y, q (x, y) * R y) + ∫ y, q (x, y) * M y := by
    let r := fun (p : E) => (Fin.cons 0 (b p) : TodaState (n + 1))
    have hl (c : Fin (n + 1) → ℝ) (y) :
        (∑ j : Fin (n + 2), (Fin.snoc c 0 : TodaState (n + 1)) j * fderiv ℝ f (x, y) (X j)) =
          ∑ i, c i * fderiv ℝ f (x, y) (X i.castSucc) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    have hiR (j) : Integrable (fun y => q (x, y) * r (x, y) j * fderiv ℝ f (x, y) (X j)) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [r, Fin.cons_zero, mul_zero, zero_mul]; exact integrable_zero _ _ _
      · simpa only [r, Fin.cons_succ] using hw _ _ (hb' i) (hdx i.succ) (hdc i.succ) x
    have hT (y) : T y = (∑ i, q (x, y) * a (x, y) i * fderiv ℝ f (x, y) (X i.castSucc)) -
        ∑ j, q (x, y) * r (x, y) j * fderiv ℝ f (x, y) (X j) := by
      calc
        T y = q (x, y) * ((∑ j : Fin (n + 2),
            (Fin.snoc (a (x, y)) 0 : TodaState (n + 1)) j * fderiv ℝ f (x, y) (X j)) -
            ∑ j, r (x, y) j * fderiv ℝ f (x, y) (X j)) := by
          simp only [T, hgradx, r, mul_sub, sub_mul, Finset.mul_sum,
            Finset.sum_sub_distrib, mul_assoc]
        _ = _ := by rw [hl]; simp only [mul_sub, Finset.mul_sum, mul_assoc]
    have hR (y) : q (x, y) * R y =
        (∑ i, q (x, y) * b (x, y) i * fderiv ℝ f (x, y) (X i.castSucc)) -
        ∑ j, q (x, y) * r (x, y) j * fderiv ℝ f (x, y) (X j) := by
      calc
        q (x, y) * R y = q (x, y) * ((∑ j : Fin (n + 2),
            (Fin.snoc (b (x, y)) 0 : TodaState (n + 1)) j * fderiv ℝ f (x, y) (X j)) -
            ∑ j, r (x, y) j * fderiv ℝ f (x, y) (X j)) := by
          simp only [R, d, Pi.sub_apply, r, sub_mul, Finset.sum_sub_distrib]
        _ = _ := by rw [hl]; simp only [mul_sub, Finset.mul_sum, mul_assoc]
    simp_rw [hT, hR]
    have hia := integrable_finsetSum Finset.univ
      (fun i _ => hw _ _ (ha i) (hdx i.castSucc) (hdc i.castSucc) x)
    have hib := integrable_finsetSum Finset.univ
      (fun i _ => hw _ _ (hb' i) (hdx i.castSucc) (hdc i.castSucc) x)
    have hir := integrable_finsetSum Finset.univ (fun j _ => hiR j)
    rw [integral_sub hia hir, integral_sub hib hir]
    rw [integral_finsetSum _ (fun i _ => hw _ _ (ha i) (hdx i.castSucc) (hdc i.castSucc) x),
      integral_finsetSum _ (fun i _ => hw _ _ (hb' i) (hdx i.castSucc) (hdc i.castSucc) x)]
    simp_rw [hparts, Finset.sum_add_distrib]
    have hm : (∫ y, q (x, y) * M y) = ∑ i, ∫ y,
        q (x, y) * fderiv ℝ (fun z => fderiv ℝ f z (X i.castSucc)) (x, y) (Y i) := by
      simp only [M, Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => hMj i)
    rw [hm]
    ring
  -- Assemble the product Hessian, the pure-link identity, and the mixed drift identity.
  have hA (y) : q (x, y) * A (x, y) = q (x, y) * U y + q (x, y) * L y +
      2 * (q (x, y) * M y) + 2 * (q (x, y) * R y) := by
    dsimp only [A, U, L, M, R]
    ring
  have hAi : Integrable (fun y => q (x, y) * A (x, y)) := by
    simp_rw [hA]
    exact ((hUi.add hLi).add (hMi.const_mul 2)).add (hRi.const_mul 2)
  refine ⟨hAi, ?_⟩
  have hsum := integrable_finsetSum Finset.univ (fun j _ => (htwo x j).1)
  have hC := (hi x).const_mul (2 * V (n + 1) x)
  calc
    _ = ∫ y, (∑ j : Fin (n + 2), fderiv ℝ
        (fun p => fderiv ℝ (fun z => q z * f z) p (X j)) (x, y) (X j)) -
          2 * V (n + 1) x * F x y := by
      simp_rw [(htwo x _).2]
      rw [integral_sub hsum hC, integral_finsetSum _ (fun j _ => (htwo x j).1), integral_const_mul]
    _ = ∫ y, P y + 2 * T y + q (x, y) * U y := by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      dsimp only [P, T, U, F]
      simp only [hessian_mul q f hq hf, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      ring
    _ = (∫ y, q (x, y) * L y) +
        2 * ((∫ y, q (x, y) * R y) + ∫ y, q (x, y) * M y) + ∫ y, q (x, y) * U y := by
      rw [integral_add (f := fun y => P y + 2 * T y) (g := fun y => q (x, y) * U y)
          (hPi.add (hTi.const_mul 2)) hUi,
        integral_add (f := P) (g := fun y => 2 * T y) hPi (hTi.const_mul 2),
        integral_const_mul, hPL, hTR]
    _ = _ := by
      simp_rw [hA]
      rw [integral_add (f := fun y => q (x, y) * U y + q (x, y) * L y + 2 * (q (x, y) * M y))
          (g := fun y => 2 * (q (x, y) * R y)) ((hUi.add hLi).add (hMi.const_mul 2)) (hRi.const_mul 2),
        integral_add (f := fun y => q (x, y) * U y + q (x, y) * L y)
          (g := fun y => 2 * (q (x, y) * M y)) (hUi.add hLi) (hMi.const_mul 2),
        integral_add hUi hLi,
        integral_const_mul, integral_const_mul]
      ring

end PathLaws.Polymer.OCY
