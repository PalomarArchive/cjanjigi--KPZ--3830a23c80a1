module

public import KPZErgodicity.Main.Green.StationaryMean
public import KPZErgodicity.Main.Busemann.ShearRatio

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The canonical shear preserves the product with the unchanged Brownian path.
This is the product form of the action in `is_point_source_ratio_shear_ae`,
used with `greenFunction_and_normalizedGreen_shear_covariance` in the
`KM-PROVE-STATIONARY-TILT-LAW` run. -/
theorem stationary_tilt_shear_measurePreserving
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM] (lam : ℝ) :
    MeasurePreserving
      (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1, p.2))
      (P.1.prod BM) (P.1.prod BM) := by
  -- The canonical action preserves the noise law, hence its product with identity.
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hp := HermiteSobolev.generated_dual_group_measurePreserving
    ι U R P G hG _ (Subgroup.subset_closure ⟨.shear 0 (-lam), rfl⟩)
  change MeasurePreserving (G (.shear 0 (-lam)) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
  rw [hcoe] at hp
  exact hp.prod (MeasurePreserving.id BM)

 /-- The product shear also preserves the completed product measure, as required
for the completed event of `greenFunction_and_normalizedGreen_shear_covariance`;
see `is_point_source_ratio_shear_ae` and the `KM-PROVE-STATIONARY-TILT-LAW` run. -/
theorem stationary_tilt_shear_completion_measurePreserving
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM] (lam : ℝ) :
    @MeasurePreserving (NullMeasurableSpace _ (P.1.prod BM))
      (NullMeasurableSpace _ (P.1.prod BM)) _ _
      (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1, p.2))
      (P.1.prod BM).completion (P.1.prod BM).completion :=
  (stationary_tilt_shear_measurePreserving ι U R P BM lam).completion_self

private theorem tilt_physical_identity
    (z z' : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam : ℝ) (u v : BrownianStartSolution)
    (hu : is_brownian_start_solution z B lam 0 u)
    (hv : is_brownian_start_solution z' B 0 0 v)
    (hc : ∀ (t x y : ℝ) (ht : 0 < t),
      AppendixC.green z 0 y t x ht =
        Real.exp (lam * (x - y) + lam ^ 2 * t / 2) *
          AppendixC.green z' 0 y t (x + lam * t) ht) :
    ∀ (t : Set.Ici (0 : ℝ)) (x : ℝ),
      Real.log (brownianStartValue 0 u t t.2 x) =
        Real.log (brownianStartValue 0 v t t.2 (x + lam * (t : ℝ))) +
          lam * x + lam ^ 2 * (t : ℝ) / 2 := by
  intro t x
  rcases eq_or_lt_of_le t.2 with hz | ht
  · -- The initial profiles give the boundary identity directly.
    have ht0 : t = (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) := Subtype.ext hz.symm
    subst t
    simp only [mul_zero, add_zero]
    rw [brownian_start_initial_height z B lam 0 u hu x,
      brownian_start_initial_height z' B 0 0 v hv x]
    ring
  · -- Physical shear cancels the initial tilt inside the full-line integral.
    have huval := brownianStartValue_solution z B lam 0 u hu t ht x
    have hvval := brownianStartValue_solution z' B 0 0 v hv t ht (x + lam * t)
    have heq : brownianStartValue 0 u t t.2 x =
        Real.exp (lam * x + lam ^ 2 * (t : ℝ) / 2) *
          brownianStartValue 0 v t t.2 (x + lam * t) := by
      rw [huval.2.2.2.2.2.2, hvval.2.2.2.2.2.2, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      change AppendixC.green z 0 y t x ht * Real.exp (B y + lam * y) =
        Real.exp (lam * x + lam ^ 2 * (t : ℝ) / 2) *
          (AppendixC.green z' 0 y t (x + lam * t) ht * Real.exp (B y + 0 * y))
      rw [hc t x y ht]
      have hexp : Real.exp (lam * (x - y) + lam ^ 2 * (t : ℝ) / 2) *
          Real.exp (B y + lam * y) =
          Real.exp (lam * x + lam ^ 2 * (t : ℝ) / 2) * Real.exp (B y + 0 * y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (Real.exp (lam * (x - y) + lam ^ 2 * (t : ℝ) / 2) *
          Real.exp (B y + lam * y)) * AppendixC.green z' 0 y t (x + lam * t) ht := by ring
        _ = _ := by rw [hexp]; ring
    rw [heq, Real.log_mul (Real.exp_ne_zero _) (show brownianStartValue 0 v t t.2 (x + lam * t) ≠ 0 from (v.2 _).ne'), Real.log_exp]
    ring

/-- The Brownian-start height obeys the fixed-tilt shear identity simultaneously
in time and space. This uses `greenFunction_and_normalizedGreen_shear_covariance`
and the action of `is_point_source_ratio_shear_ae`; see the
`KM-PROVE-STATIONARY-TILT-LAW` run. -/
theorem stationary_brownian_start_tilt_pathwise
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM] (lam : ℝ)
    (Vlam Vzero : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVlam : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (Vlam p))
    (hVzero : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (Vzero p)) :
    ∀ᵐ p ∂P.1.prod BM, ∀ (t : Set.Ici (0 : ℝ)) (x : ℝ),
      Real.log (brownianStartValue 0 (Vlam p) t t.2 x) =
        Real.log (brownianStartValue 0
          (Vzero (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1, p.2))
          t t.2 (x + lam * (t : ℝ))) + lam * x + lam ^ 2 * (t : ℝ) / 2 := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := HermiteSobolev.dualSymmetry R (.shear 0 (-lam))
  -- The same canonical action and inverse sign as the ratio shear.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving θ P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shear 0 (-lam), rfl⟩)
    change MeasurePreserving (G (.shear 0 (-lam)) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hnoise (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shearFun 0 lam f) :
      (fun ω => W f (θ ω)) =ᵐ[P.1] W g := by
    have heq : U.1 (.shear 0 lam) f = g :=
      Lp.ext ((U.property (.shear 0 lam) f).trans hg.symm)
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG (.shear 0 (-lam)) f] with ω hω
    change W f ((G (.shear 0 (-lam)) : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe] at hω
    simpa only [θ, HermiteSobolev.inverseSymmetry, neg_neg, heq] using hω
  have hcov := GreensCDRP.greenFunction_and_normalizedGreen_shear_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ 0 lam θ hmp hnoise
  have hprod := stationary_tilt_shear_measurePreserving ι U R P BM lam
  -- Transport the zero-start solution and lift the common Green event to the product.
  filter_upwards [hVlam, hprod.quasiMeasurePreserving.ae hVzero,
    (Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM)).ae hcov] with p hp hq hc
  apply tilt_physical_identity (Z p.1) (Z (θ p.1)) p.2 lam (Vlam p)
    (Vzero (θ p.1, p.2)) hp hq
  intro t x y ht
  have h := hc.2 0 y t x 1 ht
  simpa only [sub_zero, mul_zero, add_zero, AppendixC.green, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    using h.symm

/-- The fixed-tilt height and the original Brownian path have the joint law
obtained by shearing the Green field. This uses
`greenFunction_and_normalizedGreen_shear_covariance`,
`is_point_source_ratio_shear_ae`, and the `KM-PROVE-STATIONARY-TILT-LAW` run. -/
theorem stationary_brownian_start_tilt_joint_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam : ℝ) (Vlam Vzero : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVlam : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (Vlam p))
    (hVzero : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (Vzero p))
    (t : Set.Ici (0 : ℝ)) (x : ℝ) :
    ProbabilityTheory.IdentDistrib
      (fun p => (Real.log (brownianStartValue 0 (Vlam p) t t.2 x), p.2))
      (fun p => (Real.log (brownianStartValue 0 (Vzero p) t t.2 (x + lam * (t : ℝ))) +
        lam * x + lam ^ 2 * (t : ℝ) / 2, p.2)) (P.1.prod BM) (P.1.prod BM) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  let θ := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1, p.2)
  let F := fun p : BrownianStartSample HermiteSobolev.HDual =>
    (Real.log (brownianStartValue 0 (Vzero p) t t.2 (x + lam * (t : ℝ))) +
      lam * x + lam ^ 2 * (t : ℝ) / 2, p.2)
  -- Uniqueness transfers measurability from the accepted measurable solution family.
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider P.1 W hW Z hZ BM hBM
  have hVm0 : Measurable (V (0, 0)) := hVm.comp (measurable_const.prodMk measurable_id)
  have heq : Vzero =ᵐ[μ] V (0, 0) := by
    filter_upwards [hVzero, hV 0 0,
      brownian_start_solution_existsUnique_provider P.1 W hW Z hZ BM hBM] with p hp hq huniq
    exact (huniq 0 0).unique hp hq
  have hFm : AEMeasurable F μ := by
    have hm := measurable_brownian_start_log_value _ hVm0 0 t t.2 (x + lam * (t : ℝ))
    have hm' : Measurable (fun p : BrownianStartSample HermiteSobolev.HDual =>
        (Real.log (brownianStartValue 0 (V (0, 0) p) t t.2 (x + lam * (t : ℝ))) +
          lam * x + lam ^ 2 * (t : ℝ) / 2, p.2)) :=
      ((hm.add_const _).add_const _).prodMk measurable_snd
    apply hm'.aemeasurable.congr
    filter_upwards [heq] with p hp
    simp only [F, hp]
  have hmp : MeasurePreserving θ μ μ := stationary_tilt_shear_measurePreserving ι U R P BM lam
  have hid : ProbabilityTheory.IdentDistrib θ id μ μ :=
    ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, by simpa using hmp.map_eq⟩
  have hshift := hid.comp_of_aemeasurable (by simpa [hmp.map_eq] using hFm)
  have hpath := stationary_brownian_start_tilt_pathwise ι U R P W hW hrecall Z hZ BM lam
    Vlam Vzero hVlam hVzero
  have hevent : (F ∘ θ) =ᵐ[μ]
      (fun p => (Real.log (brownianStartValue 0 (Vlam p) t t.2 x), p.2)) := by
    filter_upwards [hpath] with p hp
    exact Prod.ext (hp t x).symm rfl
  exact (ProbabilityTheory.IdentDistrib.of_ae_eq hshift.aemeasurable_fst hevent).symm.trans hshift

/-- The one-point tilt law follows by projecting the joint law; it uses
`greenFunction_and_normalizedGreen_shear_covariance`,
`is_point_source_ratio_shear_ae`, and the `KM-PROVE-STATIONARY-TILT-LAW` run. -/
theorem stationary_brownian_start_tilt_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam : ℝ) (Vlam Vzero : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVlam : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (Vlam p))
    (hVzero : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (Vzero p))
    (t : Set.Ici (0 : ℝ)) (x : ℝ) :
    ProbabilityTheory.IdentDistrib
      (fun p => Real.log (brownianStartValue 0 (Vlam p) t t.2 x))
      (fun p => Real.log (brownianStartValue 0 (Vzero p) t t.2 (x + lam * (t : ℝ))) +
        lam * x + lam ^ 2 * (t : ℝ) / 2) (P.1.prod BM) (P.1.prod BM) := by
  exact (stationary_brownian_start_tilt_joint_law ι U R P W hW hrecall Z hZ BM hBM
    lam Vlam Vzero hVlam hVzero t x).comp measurable_fst

end KPZErgodicity

end
