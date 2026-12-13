module

public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosKernel
public import KPZHorizon.OCY.FixedOrderMass
public import GreensCDRP.WalshChaos.RhoKNorm
public import GreensCDRP.Chaos.Transform.Plane
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import KPZHorizon.OCY.GridIntegral
public import PathLaws.Measure.Scheffe

/-! Almost-everywhere convergence and integrability for H `L2diffWN` and `856`.
The scalar mass and L² limits at order zero are included. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZHorizon.FixedOrder

/-- H `WNtrans` and `856`: reversing the deterministic shear contributes
N^(-3k/2) to a k-coordinate integral. -/
theorem shear_integral (k : ℕ) (N : ℕ+) (f : (Fin k → ℝ × ℝ) → ℝ)
    (hf : Integrable f volume) :
    Integrable (fun z : Fin k → ℝ × ℝ =>
      f (fun i => ((N : ℝ) * (z i).1, ocyBrownianCoordinate N (z i).1 (z i).2))) volume ∧
    (∫ z : Fin k → ℝ × ℝ,
      f (fun i => ((N : ℝ) * (z i).1, ocyBrownianCoordinate N (z i).1 (z i).2))) =
      ((Real.sqrt (N : ℝ) ^ 3)⁻¹) ^ k * ∫ z, f z := by
  have hN : 0 < (N : ℝ) := by positivity
  obtain ⟨D, hD, hDv⟩ := GreensCDRP.plane_dilation_map_volume (Real.sqrt (N : ℝ))
    (Real.sqrt_pos.mpr hN)
  obtain ⟨H, hH, hHv⟩ := GreensCDRP.plane_shear_map_volume 0 1
  let F := D.trans H
  let c := ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹)
  have hF (z : ℝ × ℝ) : F z = ((N : ℝ) * z.1, ocyBrownianCoordinate N z.1 z.2) := by
    rw [show F z = H (D z) from rfl, hH, hD, Real.sq_sqrt hN.le]
    simp only [sub_zero, one_mul, ocyBrownianCoordinate]
    exact Prod.ext rfl (by ring)
  have hFv : (volume : Measure (ℝ × ℝ)).map F = c • volume := by
    change (volume : Measure (ℝ × ℝ)).map (H ∘ D) = _
    rw [← Measure.map_map H.measurable D.measurable, hDv, Measure.map_smul, hHv]
    exact H.measurable.aemeasurable
  let E : (Fin k → ℝ × ℝ) ≃ᵐ (Fin k → ℝ × ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ => F)
  let : SigmaFinite ((volume : Measure (ℝ × ℝ)).map F) := F.sigmaFinite_map
  let : SigmaFinite (c • (volume : Measure (ℝ × ℝ))) := by
    rw [← hFv]; exact F.sigmaFinite_map
  have hEv : (volume : Measure (Fin k → ℝ × ℝ)).map E = c ^ k • volume := by
    change (Measure.pi (fun _ : Fin k => (volume : Measure (ℝ × ℝ)))).map
      (fun z i => F (z i)) = _
    rw [Measure.pi_map_pi (fun _ => F.measurable.aemeasurable), hFv,
      GreensCDRP.pi_smul_volume_plane]
    rfl
  have hfi : Integrable f ((volume : Measure (Fin k → ℝ × ℝ)).map E) := by
    rw [hEv]
    exact hf.smul_measure (by dsimp only [c]; finiteness)
  have hcomp : Integrable (f ∘ E) volume :=
    (integrable_map_measure hfi.aestronglyMeasurable E.measurable.aemeasurable).mp hfi
  have he : (f ∘ E) = fun z : Fin k → ℝ × ℝ =>
      f (fun i => ((N : ℝ) * (z i).1, ocyBrownianCoordinate N (z i).1 (z i).2)) := by
    funext z
    change f (E z) = _
    exact congrArg f (funext (fun i => hF (z i)))
  refine ⟨he ▸ hcomp, ?_⟩
  rw [← he]
  change (∫ z, f (E z)) = _
  rw [← integral_map_equiv E f, hEv, integral_smul_measure]
  simp only [ENNReal.toReal_pow, c, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- H `856`: null exceptional sets remain null after the invertible shear. -/
theorem shear_ae (k : ℕ) (N : ℕ+) (P : (Fin k → ℝ × ℝ) → Prop)
    (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume,
      P (fun i => ((N : ℝ) * (z i).1, ocyBrownianCoordinate N (z i).1 (z i).2)) := by
  classical
  let f (z : Fin k → ℝ × ℝ) : ℝ := if P z then 0 else 1
  have hf : f =ᵐ[volume] 0 := hP.mono (fun z hz => ite_eq_left hz)
  have hfi : Integrable f volume := (integrable_zero _ _ _).congr hf.symm
  obtain ⟨hi, hv⟩ := shear_integral k N f hfi
  rw [integral_congr_ae hf] at hv
  simp only [Pi.zero_apply, integral_zero, mul_zero] at hv
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun z => show 0 ≤ f _ by dsimp only [f]; split <;> norm_num)) hi).mp hv
  filter_upwards [hz] with z hz
  by_contra hn
  change (if P _ then (0 : ℝ) else 1) = 0 at hz
  rw [ite_eq_right hn] at hz
  exact one_ne_zero hz

private theorem floor_measure_preserving :
    MeasurePreserving (Int.floor : ℝ → ℤ) volume Measure.count := by
  refine ⟨Int.measurable_floor, ext_of_measurableAtoms fun r => ?_⟩
  simp only [measurableAtom_of_measurableSingletonClass, Measure.map_apply Int.measurable_floor
    (measurableSet_singleton r), Int.preimage_floor_singleton, Measure.count_singleton]
  rw [Real.volume_Ico]
  norm_num

/-- H `856`–`prelimitint`: each unscaled level cell has unit volume, so
flooring every level coordinate replaces Lebesgue measure by counting measure. -/
theorem floor_integral (k : ℕ) (f : (Fin k → ℤ × ℝ) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ).prod volume))) :
    Integrable (fun z : Fin k → ℝ × ℝ => f (fun i => (⌊(z i).1⌋, (z i).2))) volume ∧
    (∫ z : Fin k → ℝ × ℝ, f (fun i => (⌊(z i).1⌋, (z i).2))) =
      ∫ z, f z ∂Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ).prod volume) := by
  have hp : MeasurePreserving (fun z : Fin k → ℝ × ℝ => fun i => (⌊(z i).1⌋, (z i).2))
      volume (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ).prod volume)) :=
    measurePreserving_pi _ _ (fun _ => floor_measure_preserving.prod (MeasurePreserving.id volume))
  refine ⟨hp.integrable_comp_of_integrable hf, ?_⟩
  have hfm : AEStronglyMeasurable f
      (Measure.map (fun z : Fin k → ℝ × ℝ => fun i => (⌊(z i).1⌋, (z i).2)) volume) := by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable hfm
  rw [hp.map_eq] at he
  exact he.symm

/-- H `prelimitint`: a rescaled level cell in k real gap coordinates has
volume N^(-k), so the floor substitution transports its integral to a count sum. -/
theorem scaled_floor_integral (k : ℕ) (N : ℕ+) (f : (Fin k → ℤ) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ)))) :
    Integrable (fun v : Fin k → ℝ => f (fun i => ⌊(N : ℝ) * v i⌋)) volume ∧
    (∫ v : Fin k → ℝ, f (fun i => ⌊(N : ℝ) * v i⌋)) =
      ((N : ℝ)⁻¹) ^ k * ∫ g, f g ∂Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ)) := by
  let c : ℝ≥0 := ⟨(N : ℝ)⁻¹, by positivity⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    exact ENNReal.ofReal_coe_nnreal.symm
  have h1 : (volume : Measure ℝ).map (fun v => ⌊(N : ℝ) * v⌋) = (c : ℝ≥0∞) • Measure.count := by
    rw [show (fun v : ℝ => ⌊(N : ℝ) * v⌋) = Int.floor ∘ (fun v => (N : ℝ) * v) from rfl,
      ← Measure.map_map Int.measurable_floor (by fun_prop), Real.map_volume_mul_left (by positivity),
      Measure.map_smul, floor_measure_preserving.map_eq, abs_of_pos (by positivity), ← hc]
    exact Int.measurable_floor.aemeasurable
  let : SigmaFinite ((volume : Measure ℝ).map (fun v => ⌊(N : ℝ) * v⌋)) := by
    rw [h1]
    change SigmaFinite (c • (Measure.count : Measure ℤ))
    infer_instance
  let : SigmaFinite ((c : ℝ≥0∞) • (Measure.count : Measure ℤ)) :=
    inferInstanceAs (SigmaFinite (c • (Measure.count : Measure ℤ)))
  have hpi : Measure.pi (fun _ : Fin k => (c : ℝ≥0∞) • (Measure.count : Measure ℤ)) =
      (c : ℝ≥0∞) ^ k • Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ)) := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hmap : (volume : Measure (Fin k → ℝ)).map (fun v i => ⌊(N : ℝ) * v i⌋) =
      (c : ℝ≥0∞) ^ k • Measure.pi (fun _ : Fin k => (Measure.count : Measure ℤ)) := by
    rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_map_pi (f := fun _ : Fin k => fun v : ℝ => ⌊(N : ℝ) * v⌋)
        (fun _ => (Int.measurable_floor.comp (by fun_prop)).aemeasurable), h1, hpi]
  have hmeas : Measurable (fun v : Fin k → ℝ => fun i => ⌊(N : ℝ) * v i⌋) := by fun_prop
  have hi : Integrable f ((volume : Measure (Fin k → ℝ)).map (fun v i => ⌊(N : ℝ) * v i⌋)) := by
    rw [hmap]
    exact hf.smul_measure (by finiteness)
  refine ⟨hi.comp_measurable hmeas, ?_⟩
  rw [← integral_map hmeas.aemeasurable hi.aestronglyMeasurable, hmap, integral_smul_measure]
  simp only [ENNReal.toReal_pow, smul_eq_mul]
  rw [hc, ENNReal.toReal_ofReal (by positivity)]

/-- H `L2diffWN`: a nonnegative integrand with a varying integrable bound has
vanishing mass when its pointwise limit is zero and the bound's mass converges. -/
theorem integral_tendsto_zero_of_varying_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f G : ℕ+ → α → ℝ) (g : α → ℝ)
    (hf : ∀ N, Integrable (f N) μ) (hG : ∀ N, Integrable (G N) μ)
    (hg : Integrable g μ) (hf0 : ∀ N x, 0 ≤ f N x) (hg0 : ∀ x, 0 ≤ g x)
    (hb : ∀ N x, f N x ≤ G N x)
    (hflim : ∀ᵐ x ∂μ, Tendsto (fun N => f N x) atTop (𝓝 0))
    (hGlim : ∀ᵐ x ∂μ, Tendsto (fun N => G N x) atTop (𝓝 (g x)))
    (hGi : Tendsto (fun N => ∫ x, G N x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun N => ∫ x, f N x ∂μ) atTop (𝓝 0) := by
  -- Reindex Scheffé's lemma by the monotone cofinal equivalence with ℕ.
  have hsucc : Tendsto Nat.succPNat atTop atTop :=
    Nat.succPNat_mono.tendsto_atTop_atTop
      (fun N => ⟨N.natPred, (PNat.succPNat_natPred N).ge⟩)
  have hpred : Tendsto PNat.natPred atTop atTop :=
    PNat.natPred_monotone.tendsto_atTop_atTop
      (fun n => ⟨n.succPNat, (Nat.natPred_succPNat n).ge⟩)
  have hL1Nat := (PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    μ (fun n => G n.succPNat) g (fun n => hG n.succPNat) hg
    (fun n => Eventually.of_forall (fun x => (hf0 n.succPNat x).trans (hb n.succPNat x)))
    (Eventually.of_forall hg0) (hGlim.mono (fun _ hx => hx.comp hsucc)) (hGi.comp hsucc)).2
  have hL1 : Tendsto (fun N => ∫ x, |G N x - g x| ∂μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, PNat.succPNat_natPred] using hL1Nat.comp hpred
  let t (N : ℕ+) (x : α) := min (f N x) (g x)
  have ht (N) : Integrable (t N) μ := (hf N).inf hg
  -- Truncate the integrand itself at the same fixed integrable density.
  have ht_lim : Tendsto (fun N => ∫ x, t N x ∂μ) atTop (𝓝 0) := by
    have h : Tendsto (fun N => ∫ x, t N x ∂μ) atTop (𝓝 (∫ _x : α, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence g
        (Eventually.of_forall (fun N => (ht N).aestronglyMeasurable)) ?_ hg ?_
      · exact Eventually.of_forall (fun N => Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 N x) (hg0 x))]
          exact min_le_right _ _))
      · filter_upwards [hflim] with x hx
        simpa only [min_eq_left (hg0 x)] using hx.min (tendsto_const_nhds (x := g x))
    simpa only [integral_zero] using h
  -- The discarded part is bounded by the absolute difference of the densities.
  have hsplit (N) (x) : f N x ≤ t N x + |G N x - g x| := by
    dsimp only [t]
    by_cases h : f N x ≤ g x
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · have hgf : g x ≤ f N x := le_of_not_ge h
      rw [min_eq_right hgf, abs_of_nonneg (sub_nonneg.mpr (hgf.trans (hb N x)))]
      linarith only [hb N x]
  apply squeeze_zero (fun N => integral_nonneg (hf0 N))
    (fun N => (integral_mono (hf N) ((ht N).add ((hG N).sub hg).abs) (hsplit N)).trans_eq
      (integral_add (ht N) ((hG N).sub hg).abs))
  simpa only [Pi.sub_apply, add_zero] using ht_lim.add hL1

/-- H `L2diffWN`, KH-E49: the indicator of the two prelimit ordering
constraints agrees with the support of the product of Poisson kernels. -/
theorem kernel_eq_product (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ) :
    scaledChaosKernel k N p z =
      let q := PathLaws.Simplex.withEndpoints k
        (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
      ∏ i : Fin (k + 1),
        pN N (q i.succ).1 (q i.succ).2 (q i.castSucc).1 (q i.castSucc).2 := by
  classical
  by_cases hz : z ∈ scaledChaosDomain k N p
  · exact Set.indicator_of_mem hz _
  · rw [scaledChaosKernel, Set.indicator_of_notMem hz]
    symm
    obtain ⟨i, hi⟩ := not_forall.mp hz
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [pN, PathLaws.Poisson.q, dite_eq_right, mul_zero]
    rintro ⟨hd, hL⟩
    apply hi
    refine ⟨sub_nonneg.mp hd, ?_⟩
    dsimp only [ocyBrownianCoordinate]
    linarith only [hL]

private theorem ae_time_ne (k : ℕ) (i : Fin k) (a : ℝ) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, (z i).1 ≠ a := by
  have hnull : (volume : Measure (ℝ × ℝ)) ({a} ×ˢ Set.univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h := Measure.pi_eval_preimage_null (i := i)
    (fun _ : Fin k => (volume : Measure (ℝ × ℝ))) hnull
  apply measure_mono_null _ h
  intro z hz
  exact ⟨not_not.mp hz, Set.mem_univ _⟩

private theorem ae_time_ne_time (k : ℕ) (i j : Fin k) (hij : i ≠ j) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, (z i).1 ≠ (z j).1 := by
  let L : (Fin k → ℝ × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.proj i) -
      (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.proj j)
  have hproper : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i ((1 : ℝ), (0 : ℝ)) : Fin k → ℝ × ℝ) ∈ LinearMap.ker L := by
      rw [htop]; exact Submodule.mem_top
    have hval := LinearMap.mem_ker.mp hmem
    simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_fst,
      LinearMap.coe_proj, Function.eval, Pi.single_eq_same, Pi.single_eq_of_ne' hij,
      Prod.fst_zero, sub_zero] at hval
    exact one_ne_zero hval
  have hnull := Measure.addHaar_submodule (volume : Measure (Fin k → ℝ × ℝ)) _ hproper
  apply measure_mono_null _ hnull
  intro z hz
  change L z = 0
  have he : (z i).1 = (z j).1 := not_not.mp hz
  simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_fst,
    LinearMap.coe_proj, Function.eval, he, sub_self]

/-- H `L2diffWN`, KH-E49: adjacent augmented time coordinates are distinct
outside a Lebesgue-null union of endpoint and diagonal ties. -/
theorem ae_adjacent_time_ne (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, ∀ i : Fin (k + 1),
      (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
        (p.1.2.2.1, p.1.2.2.2) z i.castSucc).1 ≠
      (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
        (p.1.2.2.1, p.1.2.2.2) z i.succ).1 := by
  have hs := ae_all_iff.mpr (fun i : Fin k => ae_time_ne k i p.1.1)
  have ht := ae_all_iff.mpr (fun i : Fin k => ae_time_ne k i p.1.2.2.1)
  have hp := ae_all_iff.mpr (fun i : Fin k => ae_all_iff.mpr (fun j : Fin k =>
    ae_all_iff.mpr (fun hij : i ≠ j => ae_time_ne_time k i j hij)))
  filter_upwards [hs, ht, hp] with z hzS hzT hzP
  have hi : Function.Injective (fun i => (z i).1) := by
    intro i j he
    by_contra hn
    exact hzP i j hn he
  have hsnoc : Function.Injective (Fin.snoc (fun i => (z i).1) p.1.2.2.1) :=
    Fin.snoc_injective_of_injective hi (by rintro ⟨i, he⟩; exact hzT i he)
  have hcons : Function.Injective (Fin.cons p.1.1
      (Fin.snoc (fun i => (z i).1) p.1.2.2.1)) := by
    apply Fin.cons_injective_of_injective _ hsnoc
    rintro ⟨j, hj⟩
    revert hj
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro hj; exact p.property.ne' (by simpa only [Fin.snoc_last] using hj)
    · intro hj; exact hzS j (by simpa only [Fin.snoc_castSucc] using hj)
  intro i
  change (Prod.fst ∘ Fin.cons (p.1.1, p.1.2.1) (Fin.snoc z (p.1.2.2.1, p.1.2.2.2)))
    i.castSucc ≠ (Prod.fst ∘ Fin.cons (p.1.1, p.1.2.1)
      (Fin.snoc z (p.1.2.2.1, p.1.2.2.2))) i.succ
  simp only [Fin.comp_cons, Fin.comp_snoc]
  exact hcons.ne i.castSucc_lt_succ.ne

/-- H `L2diffWN`: away from equal times, a Poisson kernel converges to its
heat kernel, including the eventually vanishing reversed-time case. -/
theorem pN_tendsto_heat_of_ne (s x t y : ℝ) (hst : s ≠ t) :
    Tendsto (fun N : ℕ+ => pN N t y s x) atTop
      (𝓝 (GreensCDRP.heat (t - s) (y - x))) := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact PoissonHeat.pN_tendsto_heat_impl s x t y h
  · have he : GreensCDRP.heat (t - s) (y - x) = 0 := by
      unfold GreensCDRP.heat
      rw [Set.indicator_of_notMem (show t - s ∉ Set.Ioi 0 from not_lt.mpr (sub_nonpos.mpr h.le)),
        mul_zero]
    rw [he]
    apply tendsto_const_nhds.congr'
    filter_upwards [(scaling_gaps t y s x h).1] with N hN
    symm
    rw [pN, PathLaws.Poisson.q, dite_eq_right, mul_zero]
    intro hh
    linarith only [hh.1, hN.1]

/-- H `L2diffWN`, KH-E49: the deterministic scaled kernel converges
Lebesgue-almost everywhere to the ordered heat-kernel product. -/
theorem kernel_tendsto_ae (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume,
      Tendsto (fun N : ℕ+ => scaledChaosKernel k N p z) atTop
        (𝓝 (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z)) := by
  filter_upwards [ae_adjacent_time_ne k p] with z hz
  simp_rw [kernel_eq_product]
  exact tendsto_finsetProd _ (fun i _ => pN_tendsto_heat_of_ne _ _ _ _ (hz i))

/-- H `856`, KH-E49: the central-binomial majorant converges almost
everywhere to the squared heat-kernel product, and vanishes at reversed times. -/
theorem majorant_tendsto_ae (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume,
      Tendsto (fun N : ℕ+ => scaledChaosMajorant k N p z) atTop
        (𝓝 (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)) := by
  classical
  filter_upwards [ae_adjacent_time_ne k p] with z hz
  let q := PathLaws.Simplex.withEndpoints k
    (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  by_cases ho : ∀ i : Fin (k + 1), (q i.castSucc).1 < (q i.succ).1
  · have hdom := eventually_mem_domain k p z ho
    have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin (k + 1))) (fun i _ =>
      ((PoissonHeat.pN_tendsto_heat_impl (q i.castSucc).1 (q i.castSucc).2
        (q i.succ).1 (q i.succ).2 (ho i)).pow 2).mul
        (binomial_ratio_tendsto.comp (scaling_gaps (q i.castSucc).1 (q i.castSucc).2
          (q i.succ).1 (q i.succ).2 (ho i)).2))
    simp only [mul_one, Finset.prod_pow] at hprod
    apply hprod.congr'
    filter_upwards [hdom] with N hN
    exact (majorant_eq_product k N p z hN).symm
  · obtain ⟨i, hi⟩ := not_forall.mp ho
    have hrev : (q i.succ).1 < (q i.castSucc).1 := lt_of_le_of_ne (le_of_not_gt hi) (hz i).symm
    have hrho : GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change GreensCDRP.heat ((q i.succ).1 - (q i.castSucc).1)
        ((q i.succ).2 - (q i.castSucc).2) = 0
      unfold GreensCDRP.heat
      rw [Set.indicator_of_notMem (show (q i.succ).1 - (q i.castSucc).1 ∉ Set.Ioi 0 from
        not_lt.mpr (sub_nonpos.mpr hrev.le)), mul_zero]
    rw [hrho, zero_pow (by decide : 2 ≠ 0)]
    apply tendsto_const_nhds.congr'
    filter_upwards [(scaling_gaps (q i.succ).1 (q i.succ).2
      (q i.castSucc).1 (q i.castSucc).2 hrev).1] with N hN
    symm
    apply Set.indicator_of_notMem
    intro hh
    have hhi := (hh i).1
    linarith only [hhi, hN.1]

/-- H `rhointcomp`: the squared limiting heat-kernel product is integrable. -/
theorem rho_memLp (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume := by
  have h := (GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq k p.1.1 p.1.2.1
    p.1.2.2.1 p.1.2.2.2 p.property).1.mul_const
      (GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1))
  have hpos := GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.property) (p.1.2.2.2 - p.1.2.1)
  convert h using 1
  ext z
  exact (div_mul_cancel₀ _ hpos.ne').symm

/-- H `rhointcomp`: the squared limiting kernel has finite mass. -/
theorem rho_sq_integrable (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    Integrable (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)
      volume :=
  (memLp_two_iff_integrable_sq (GreensCDRP.measurable_rhoK k p.1.1 p.1.2.1
    p.1.2.2.1 p.1.2.2.2).aestronglyMeasurable).mp (rho_memLp k p)

/-- H `rhointcomp`: the existing heat-convolution norm gives the exact
mass of the squared heat-kernel product. -/
theorem rho_sq_integral (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    Integrable (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) volume ∧
    (∫ z, GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) =
      GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) ^ 2 *
        (Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)) *
          (p.1.2.2.1 - p.1.1) ^ ((k : ℝ) / 2)) := by
  let h := GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)
  have hh : 0 < h := GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.property) _
  obtain ⟨hm, he⟩ := GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq k
    p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.property
  have hmeas := (GreensCDRP.measurable_rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2).div_const h
  have hi := (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mp hm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at he
  have hv := congrArg ENNReal.toReal he
  have hγ : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hT : 0 ≤ p.1.2.2.1 - p.1.1 := (sub_pos.mpr p.property).le
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity)] at hv
  refine ⟨rho_sq_integrable k p, ?_⟩
  have hfn : (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) =
      fun z => h ^ 2 * (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z / h) ^ 2 := by
    funext z
    field_simp
  rw [hfn, integral_const_mul, hv]

/-- H `rhointcomp`: the gap-density mass has the explicit half-power
Dirichlet value, including its integrability. -/
theorem limit_density_integral (k : ℕ) (L : ℝ) (hL : 0 < L) :
    Integrable (PathLaws.FlooredSimplex.limitDensity k L) volume ∧
    (∫ v, PathLaws.FlooredSimplex.limitDensity k L v) =
      L ^ (((k : ℝ) - 1) / 2) * Real.sqrt Real.pi ^ (k + 1) /
        Real.Gamma (((k : ℝ) + 1) / 2) := by
  obtain ⟨hi, _, he⟩ := PathLaws.FlooredSimplex.limit_integral_eq_dirichlet_impl k L hL
  obtain ⟨_, hd⟩ := PathLaws.Simplex.dirichlet_integral_impl k 0 L hL
    (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num)
  refine ⟨hi, he.trans ?_⟩
  rw [hd]
  simp only [sub_zero, Finset.sum_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Real.Gamma_one_half_eq]
  congr 2 <;> congr 1 <;> ring

/-- H `rhointcomp`: the squared heat-kernel mass has precisely the
normalization multiplying the limiting grid mass. -/
theorem rho_sq_integral_eq_grid (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    Integrable (fun z => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) volume ∧
    Integrable (PathLaws.FlooredSimplex.limitDensity k (p.1.2.2.1 - p.1.1)) volume ∧
    (∫ z, GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) =
      Real.sqrt (p.1.2.2.1 - p.1.1) / ((2 : ℝ) ^ k * Real.sqrt Real.pi ^ k) *
        GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) ^ 2 *
          ∫ v, PathLaws.FlooredSimplex.limitDensity k (p.1.2.2.1 - p.1.1) v := by
  obtain ⟨hr, hv⟩ := rho_sq_integral k p
  obtain ⟨hg, hgval⟩ := limit_density_integral k (p.1.2.2.1 - p.1.1) (sub_pos.mpr p.property)
  refine ⟨hr, hg, ?_⟩
  rw [hv, hgval]
  have hpow : Real.sqrt (p.1.2.2.1 - p.1.1) *
      (p.1.2.2.1 - p.1.1) ^ (((k : ℝ) - 1) / 2) =
        (p.1.2.2.1 - p.1.1) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (sub_pos.mpr p.property)]
    congr 1
    ring
  calc
    _ = (Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
        GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) ^ 2 *
          (Real.sqrt (p.1.2.2.1 - p.1.1) *
            (p.1.2.2.1 - p.1.1) ^ (((k : ℝ) - 1) / 2)) := by rw [hpow]; ring
    _ = _ := by
      have hp : Real.sqrt Real.pi ^ k ≠ 0 := by positivity
      field_simp [hp]
      rw [pow_succ (Real.sqrt Real.pi) k]
      ring

/-- H `L2diffWN`: the squared kernel difference is integrable at every scale. -/
theorem difference_sq_integrable (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    Integrable (fun z => (scaledChaosKernel k N p z -
      GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume :=
  (memLp_two_iff_integrable_sq ((measurable_kernel k N p).aestronglyMeasurable.sub
    (GreensCDRP.measurable_rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2).aestronglyMeasurable)).mp
      ((kernel_memLp k N p).sub (rho_memLp k p))

/-- H `L2diffWN`: the squared integrand of the L² difference tends to zero
almost everywhere. -/
theorem difference_sq_tendsto_ae (k : ℕ)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume,
      Tendsto (fun N : ℕ+ => (scaledChaosKernel k N p z -
        GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) atTop (𝓝 0) := by
  filter_upwards [kernel_tendsto_ae k p] with z hz
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
    (hz.sub_const (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z)).pow 2

/-- H `856`–`857`: expanding the square and dropping its nonpositive cross
term bounds the L² integrand by the two nonnegative comparison densities. -/
theorem difference_sq_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ),
      (scaledChaosKernel k N p z -
        GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2 ≤
      C * (scaledChaosMajorant k N p z +
        GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) := by
  obtain ⟨c, _, hc, _, hb⟩ := majorant_comparison k
  refine ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun N p z => ?_⟩
  have hrho : 0 ≤ GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z :=
    Finset.prod_nonneg (fun i _ => GreensCDRP.HeatKernel.heat_nonneg _ _)
  have hcross := mul_nonneg (kernel_bounds k N p z).1 hrho
  have hK := (hb N p z).1
  have hM := (hb N p z).2.1
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left c 1) hM
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right c 1)
    (sq_nonneg (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z))
  nlinarith only [hcross, hK, h₁, h₂]

/-- H `856` and `rhointcomp`: at order zero the mass limit is the scalar
Poisson limit, with integrability and almost-everywhere convergence included. -/
theorem majorant_zero_order (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, Integrable (scaledChaosMajorant 0 N p) volume) ∧
    Integrable (fun z => GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2) volume ∧
    (∀ᵐ z ∂(volume : Measure (Fin 0 → ℝ × ℝ)),
      Tendsto (fun N : ℕ+ => scaledChaosMajorant 0 N p z) atTop
        (𝓝 (GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2))) ∧
    Tendsto (fun N : ℕ+ => ∫ z, scaledChaosMajorant 0 N p z) atTop
      (𝓝 (∫ z, GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z ^ 2)) := by
  refine ⟨fun N => majorant_integrable 0 N p, rho_sq_integrable 0 p,
    majorant_tendsto_ae 0 p, ?_⟩
  have h := majorant_tendsto_ae 0 p
  rw [Measure.volume_pi_eq_dirac, ae_dirac_iff (Set.to_countable _).measurableSet] at h
  have hv : (volume : Measure (Fin 0 → ℝ × ℝ)) =
      Measure.dirac (fun i => isEmptyElim i) := Measure.volume_pi_eq_dirac
  simpa only [hv, integral_dirac] using h

/-- H `L2diffWN`: at order zero the deterministic L² limit is exactly the
scalar Poisson-to-heat limit. -/
theorem kernel_l2_zero_order (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    (∀ N : ℕ+, MemLp (scaledChaosKernel 0 N p) 2 volume) ∧
    MemLp (GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume ∧
    (∀ N : ℕ+, Integrable (fun z => (scaledChaosKernel 0 N p z -
      GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume) ∧
    Tendsto (fun N : ℕ+ => ∫ z, (scaledChaosKernel 0 N p z -
      GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun N => kernel_memLp 0 N p, rho_memLp 0 p,
    fun N => difference_sq_integrable 0 N p, ?_⟩
  have h := difference_sq_tendsto_ae 0 p
  rw [Measure.volume_pi_eq_dirac, ae_dirac_iff (Set.to_countable _).measurableSet] at h
  have hv : (volume : Measure (Fin 0 → ℝ × ℝ)) =
      Measure.dirac (fun i => isEmptyElim i) := Measure.volume_pi_eq_dirac
  simpa only [hv, integral_dirac] using h

end KPZHorizon.FixedOrder

end
