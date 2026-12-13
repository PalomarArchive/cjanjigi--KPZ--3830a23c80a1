module

public import PathLaws.Polymer.SemiDiscrete.KernelAux

@[expose] public section

/-! # Semi-discrete kernel and boundary providers

Source: H `OCYpart`, `Zcomp`, `Zf`, and the analytic interfaces of `prop:OCYinvar`.
Definitions and elementary simplex results are in the auxiliary module.
-/

open MeasureTheory Set Filter Topology

namespace PathLaws.Polymer.SemiDiscrete

/-- H `OCYpart`: joint continuity in the continuous environment, temperature and endpoints. -/
theorem continuous_zSd_provider (mn : LevelInterval) :
    Continuous (fun q : Environment × InverseTemperature × OrderedEndpoints =>
      (zSd q.1 q.2.1 mn q.2.2).1) := by
  exact continuous_zSd_joint mn

/-- H `Zf`, the boundary level `-1`: evaluation requires no integration hypothesis. -/
theorem boundary_domain_minus_one_provider (B : Environment) (β : InverseTemperature)
    (f : ℝ → ℝ) (y : ℝ) : boundary_domain B β (-1) f y := by
  refine ⟨le_rfl, ?_⟩
  intro hn
  omega

/-- H `Zf`, the specified value at level `-1`. -/
theorem zBoundary_minus_one_provider (B : Environment) (β : InverseTemperature)
    (f : ℝ → ℝ) (y : ℝ) (h : boundary_domain B β (-1) f y) :
    (zBoundary B β (-1) f y h).1 = f y := by
  exact (zBoundary B β (-1) f y h).2.1 rfl

/-- H `Zf`: nonnegative admissible data give a nonnegative boundary partition value. -/
theorem zBoundary_nonneg_provider (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) (y : ℝ) (h : boundary_domain B β n f y)
    (hf : ∀ x : ℝ, 0 ≤ f x) : 0 ≤ (zBoundary B β n f y h).1 := by
  -- Separate the evaluation level from the integral levels.
  by_cases hb : n = -1
  · subst n
    rw [zBoundary_minus_one_provider]
    exact hf y
  · have hn : 0 ≤ n := by have := h.1; omega
    rw [(zBoundary B β n f y h).2.2 hn |>.2]
    exact integral_nonneg (fun x => mul_nonneg (hf x.1)
      (zSd_nonneg_provider B β ⟨(0, n), hn⟩ ⟨(x.1, y), x.2⟩))

/-- H `Zf`, used in `prop:OCYinvar`: strictly positive admissible data give positive values. -/
theorem zBoundary_pos_provider (B : Environment) (β : InverseTemperature) (n : ℤ)
    (f : ℝ → ℝ) (y : ℝ) (h : boundary_domain B β n f y)
    (hf : ∀ x : ℝ, 0 < f x) : 0 < (zBoundary B β n f y h).1 := by
  -- The evaluation level uses positivity of the datum directly.
  by_cases hb : n = -1
  · subst n
    rw [zBoundary_minus_one_provider]
    exact hf y
  · have hn : 0 ≤ n := by have := h.1; omega
    rw [(zBoundary B β n f y h).2.2 hn |>.2]
    -- Away from the upper endpoint both factors of the integrand are positive.
    have hnonneg : 0 ≤ boundaryWeight B β n hn f y := fun x =>
      mul_nonneg (hf x.1).le (zSd_nonneg_provider B β _ _)
    apply (integral_pos_iff_support_of_nonneg hnonneg (h.2 hn)).2
    let S : Set (Set.Iic y) := {x | x.1 < y}
    have hs : (Subtype.val : Set.Iic y → ℝ) '' S = Set.Iio y := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hx
        exact ⟨⟨x, hx.le⟩, hx, rfl⟩
    have hmass : 0 < (volume.comap (Subtype.val : Set.Iic y → ℝ)) S := by
      rw [comap_subtype_coe_apply measurableSet_Iic, hs]
      simp
    apply lt_of_lt_of_le hmass
    apply measure_mono
    intro x hx
    exact (mul_pos (hf x.1) ((zSd_pos_iff_provider B β ⟨(0, n), hn⟩ ⟨(x.1, y), x.2⟩).2 (Or.inr hx))).ne'

/-- H `Zf`: the subtype domain is equivalent to absolute integrability of
its guarded real-line integrand, also for signed boundary data. -/
theorem boundary_domain_iff_integrable_guarded (B : Environment) (β : InverseTemperature)
    (n : ℤ) (hn : 0 ≤ n) (f : ℝ → ℝ) (y : ℝ) :
    boundary_domain B β n f y ↔ Integrable (fun x : ℝ => if hxy : x ≤ y then
      f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0) volume := by
  classical
  let G := fun x : ℝ => if hxy : x ≤ y then
    f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0
  -- Pull the same coordinate back to the half-line subtype.
  have hs : G ∘ (Subtype.val : Set.Iic y → ℝ) = boundaryWeight B β n hn f y := by
    funext x
    have hx : (x : ℝ) ≤ y := x.2
    simp only [Function.comp_apply, G, dite_eq_left hx, boundaryWeight]
  have hg : (Set.Iic y).indicator G = G := by
    funext x
    by_cases hx : x ≤ y <;> simp only [Set.indicator_apply, Set.mem_Iic, G, hx,
      ↓reduceDIte, ↓reduceIte]
  have hi : Integrable (boundaryWeight B β n hn f y)
      (volume.comap (Subtype.val : Set.Iic y → ℝ)) ↔ Integrable G volume := by
    rw [← hs, ← integrableOn_iff_comap_subtypeVal measurableSet_Iic,
      ← integrable_indicator_iff measurableSet_Iic, hg]
  exact ⟨fun h => hi.mp (h.2 hn), fun h => ⟨by omega, fun _ => hi.mpr h⟩⟩

/-- H `Zf` as a guarded real-line integral, with its integrability certificate. -/
theorem zBoundary_guarded_spec (B : Environment) (β : InverseTemperature)
    (n : ℤ) (hn : 0 ≤ n) (f : ℝ → ℝ) (y : ℝ) (h : boundary_domain B β n f y) :
    Integrable (fun x : ℝ => if hxy : x ≤ y then
      f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0) volume ∧
    (zBoundary B β n f y h).1 = ∫ x : ℝ, if hxy : x ≤ y then
      f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0 := by
  classical
  let G := fun x : ℝ => if hxy : x ≤ y then
    f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0
  have hs : G ∘ (Subtype.val : Set.Iic y → ℝ) = boundaryWeight B β n hn f y := by
    funext x
    have hx : (x : ℝ) ≤ y := x.2
    simp only [Function.comp_apply, G, dite_eq_left hx, boundaryWeight]
  have hg : (Set.Iic y).indicator G = G := by
    funext x
    by_cases hx : x ≤ y <;> simp [G, hx]
  refine ⟨(boundary_domain_iff_integrable_guarded B β n hn f y).mp h, ?_⟩
  -- The subtype and guarded integrals use the identical real coordinate.
  rw [(zBoundary B β n f y h).2.2 hn |>.2, ← hs]
  change (∫ x : Set.Iic y, G x.1 ∂(volume.comap Subtype.val)) = ∫ x, G x
  rw [integral_subtype_comap measurableSet_Iic,
    ← integral_indicator measurableSet_Iic, hg]

/-- Joint measurability of the guarded integrand in H `Zf`. -/
theorem measurable_boundary_integrand (β : InverseTemperature) (n : ℤ) (hn : 0 ≤ n) :
    Measurable (fun p : (Environment × C(ℝ, ℝ) × ℝ) × ℝ =>
      if hxy : p.2 ≤ p.1.2.2 then
        p.1.2.1 p.2 * (zSd p.1.1 β ⟨(0, n), hn⟩ ⟨(p.2, p.1.2.2), hxy⟩).1
      else 0) := by
  classical
  let S : Set ((Environment × C(ℝ, ℝ) × ℝ) × ℝ) := {p | p.2 ≤ p.1.2.2}
  have hs : MeasurableSet S := measurableSet_le measurable_snd
    (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have he : Measurable (fun p : S => p.1.1.2.1 p.1.2) := by
    exact continuous_eval.measurable.comp
      (((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
        measurable_subtype_coe))).prodMk (measurable_snd.comp measurable_subtype_coe)))
  have hz : Measurable (fun p : S =>
      (zSd p.1.1.1 β ⟨(0, n), hn⟩ ⟨(p.1.2, p.1.1.2.2), p.2⟩).1) := by
    have hm : Measurable (fun p : S =>
        (p.1.1.1, (β, (⟨(p.1.2, p.1.1.2.2), p.2⟩ : OrderedEndpoints)))) := by
      exact (measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        (measurable_const.prodMk ((measurable_snd.comp measurable_subtype_coe).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp
            measurable_subtype_coe)))).subtype_mk)
    exact (measurable_zSd_provider ⟨(0, n), hn⟩).comp hm
  exact (he.mul hz).dite measurable_const hs

/-- H `Zf`, used in `prop:OCYinvar`: the valid integral domain is Borel for continuous data. -/
-- ERRATUM KH-E52: restrict random continuous inputs to the measurable finite-integral domain.
theorem measurableSet_boundary_domain_provider (β : InverseTemperature) (n : ℤ) :
    MeasurableSet {q : Environment × C(ℝ, ℝ) × ℝ |
      boundary_domain q.1 β n q.2.1 q.2.2} := by
  classical
  by_cases hn : 0 ≤ n
  · let G := fun (q : Environment × C(ℝ, ℝ) × ℝ) (x : ℝ) =>
      if hxy : x ≤ q.2.2 then
        q.2.1 x * (zSd q.1 β ⟨(0, n), hn⟩ ⟨(x, q.2.2), hxy⟩).1 else 0
    have heq (q : Environment × C(ℝ, ℝ) × ℝ) :
        boundary_domain q.1 β n q.2.1 q.2.2 ↔ Integrable (G q) volume := by
      exact boundary_domain_iff_integrable_guarded q.1 β n hn q.2.1 q.2.2
    simp_rw [heq]
    exact measurableSet_integrable (measurable_boundary_integrand β n hn).stronglyMeasurable
  · have heq : {q : Environment × C(ℝ, ℝ) × ℝ |
        boundary_domain q.1 β n q.2.1 q.2.2} =
        if -1 ≤ n then Set.univ else ∅ := by
      ext q
      simp [boundary_domain, hn]
    rw [heq]
    split <;> simp

/-- H `Zf`, used in `prop:OCYinvar`: boundary evaluation is Borel on its actual domain. -/
-- ERRATUM KH-E52: measurability is asserted on the finite-integral subtype.
theorem measurable_zBoundary_provider (β : InverseTemperature) (n : ℤ) :
    Measurable (fun q : {q : Environment × C(ℝ, ℝ) × ℝ //
      boundary_domain q.1 β n q.2.1 q.2.2} =>
        (zBoundary q.1.1 β n q.1.2.1 q.1.2.2 q.2).1) := by
  classical
  by_cases hn : 0 ≤ n
  · let G := fun (q : Environment × C(ℝ, ℝ) × ℝ) (x : ℝ) =>
      if hxy : x ≤ q.2.2 then
        q.2.1 x * (zSd q.1 β ⟨(0, n), hn⟩ ⟨(x, q.2.2), hxy⟩).1 else 0
    have hm : Measurable (fun q : {q : Environment × C(ℝ, ℝ) × ℝ //
        boundary_domain q.1 β n q.2.1 q.2.2} => ∫ x, G q.1 x) :=
      ((measurable_boundary_integrand β n hn).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.comp measurable_subtype_coe
    convert hm using 1
    funext q
    exact (zBoundary_guarded_spec q.1.1 β n hn q.1.2.1 q.1.2.2 q.2).2
  · have heq : (fun q : {q : Environment × C(ℝ, ℝ) × ℝ //
        boundary_domain q.1 β n q.2.1 q.2.2} =>
          (zBoundary q.1.1 β n q.1.2.1 q.1.2.2 q.2).1) =
        fun q => q.1.2.1 q.1.2.2 := by
      funext q
      have hb : n = -1 := by have := q.2.1; omega
      exact (zBoundary q.1.1 β n q.1.2.1 q.1.2.2 q.2).2.1 hb
    rw [heq]
    exact continuous_eval.measurable.comp
      (((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))))

/-- Absolute endpoint domination of the guarded integrand in H `Zf`.
Only the kernel is nonnegative; the boundary datum may have either sign. -/
theorem norm_boundary_integrand_le_right (B : Environment) (β : InverseTemperature)
    (n : ℤ) (hn : 0 ≤ n) (f : ℝ → ℝ) (x y R C : ℝ) (hyR : y ≤ R)
    (hC : 0 ≤ C) (hφC : Real.exp (β.1 * (B n y - B n R)) ≤ C) :
    ‖(if hxy : x ≤ y then
      f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0)‖ ≤
      C * |(if hxR : x ≤ R then
        f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, R), hxR⟩).1 else 0)| := by
  -- Compare the nested simplexes before taking the absolute boundary weight.
  by_cases hx : x ≤ y
  · have hxR : x ≤ R := hx.trans hyR
    have hz := (zSd_le_right B β ⟨(0, n), hn⟩ x y R hx hyR).trans
      (mul_le_mul_of_nonneg_right hφC (zSd_nonneg_provider B β _ _))
    simp only [dite_eq_left hx, dite_eq_left hxR, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (zSd_nonneg_provider B β _ _)]
    calc
      _ ≤ |f x| * (C * (zSd B β ⟨(0, n), hn⟩ ⟨(x, R), hxR⟩).1) :=
        mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = _ := by ring
  · simp only [dite_eq_right hx, norm_zero]
    exact mul_nonneg hC (abs_nonneg _)

/-- H `Zf`, used in `prop:OCYinvar`: the boundary integral is continuous in its endpoint. -/
-- ERRATUM KH-E52: retain the whole-line integral domain before asserting a continuous path.
theorem continuous_zBoundary_provider (B : Environment) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (f : ℝ → ℝ) (h : boundary_path_domain B β n f) :
    Continuous (fun y : ℝ => (zBoundary B β n f y (h y)).1) := by
  classical
  let G := fun y x : ℝ => if hxy : x ≤ y then
    f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0
  have hi (y : ℝ) : Integrable (G y) volume := (zBoundary_guarded_spec B β n hn f y (h y)).1
  have he (y : ℝ) : (zBoundary B β n f y (h y)).1 = ∫ x, G y x :=
    (zBoundary_guarded_spec B β n hn f y (h y)).2
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro y₀
  let R := y₀ + 1
  have hφ : Continuous (fun y : ℝ => Real.exp (β.1 * (B n y - B n R))) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (y₀ - 1) R)).bddAbove_image
    hφ.continuousOn
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound : ∀ᶠ y in 𝓝 y₀, ∀ᵐ x ∂volume, ‖G y x‖ ≤ C * |G R x| := by
    have hnear : Set.Icc (y₀ - 1) R ∈ 𝓝 y₀ := Icc_mem_nhds (by linarith) (by dsimp [R]; linarith)
    filter_upwards [hnear] with y hy
    apply Filter.Eventually.of_forall
    intro x
    exact norm_boundary_integrand_le_right B β n hn f x y R C hy.2 hC
      ((hM (Set.mem_image_of_mem _ hy)).trans (le_max_left _ _))
  apply continuousAt_of_dominated (Filter.Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    hbound ((hi R).abs.const_mul C)
  filter_upwards [Measure.ae_ne volume y₀] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hc : Continuous (fun y : ℝ =>
        f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, max x y), le_max_left _ _⟩).1) := by
      have hm : Continuous (fun y : ℝ =>
          (B, (β, (⟨(x, max x y), le_max_left _ _⟩ : OrderedEndpoints)))) := by fun_prop
      exact continuous_const.mul ((continuous_zSd_provider ⟨(0, n), hn⟩).comp hm)
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hlt] with y hy
    have hxy : x ≤ y := hy.le
    simp only [G, dite_eq_left hxy]
    have hpoint : (⟨(x, max x y), le_max_left _ _⟩ : OrderedEndpoints) =
        ⟨(x, y), hxy⟩ := Subtype.ext (Prod.ext rfl (max_eq_right hxy))
    exact (congrArg (fun p : OrderedEndpoints =>
      f x * (zSd B β ⟨(0, n), hn⟩ p).1) hpoint).symm
  · apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) y₀ from
      continuousAt_const).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hgt] with y hy
    simp only [G, dite_eq_right (not_le.mpr hy)]

/-- H `Zf`, used in `prop:OCYinvar`: measurable admissible continuous inputs produce a
measurable continuous-path-valued boundary function. No output map is chosen in this draft. -/
-- ERRATUM KH-E52: continuous path laws require a measurable path-valued realization.
theorem exists_measurable_boundary_path_provider {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → Environment) (f : Ω → C(ℝ, ℝ)) (hB : Measurable B) (hf : Measurable f)
    (β : InverseTemperature) (n : ℤ) (hn : 0 ≤ n)
    (h : ∀ ω, boundary_path_domain (B ω) β n (f ω)) :
    ∃ F : Ω → C(ℝ, ℝ), Measurable F ∧
      ∀ ω y, F ω y = (zBoundary (B ω) β n (f ω) y (h ω y)).1 := by
  let F : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun y => (zBoundary (B ω) β n (f ω) y (h ω y)).1,
      continuous_zBoundary_provider (B ω) β n hn (f ω) (h ω)⟩
  refine ⟨F, ?_, fun _ _ => rfl⟩
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  have hm : Measurable (fun ω => (⟨(B ω, (f ω, y)), h ω y⟩ :
      {q : Environment × C(ℝ, ℝ) × ℝ // boundary_domain q.1 β n q.2.1 q.2.2})) :=
    (hB.prodMk (hf.prodMk measurable_const)).subtype_mk
  exact (measurable_zBoundary_provider β n).comp hm

/-- For continuous boundary data in H `Zf`, integrability propagates to earlier endpoints. -/
theorem boundary_domain_of_le (B : Environment) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (f : C(ℝ, ℝ)) (y R : ℝ) (hyR : y ≤ R)
    (hR : boundary_domain B β n f R) : boundary_domain B β n f y := by
  classical
  let G := fun y x : ℝ => if hxy : x ≤ y then
    f x * (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 else 0
  let A := Real.exp (β.1 * (B n y - B n R))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hiR : Integrable (G R) volume := (zBoundary_guarded_spec B β n hn f R hR).1
  have hm : Measurable (G y) :=
    (measurable_boundary_integrand β n hn).comp
      (show Measurable (fun x : ℝ => ((B, (f, y)), x)) from
        measurable_const.prodMk measurable_id)
  have hi : Integrable (G y) volume := (hiR.abs.const_mul A).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x =>
      norm_boundary_integrand_le_right B β n hn f x y R A hyR hA le_rfl)
  exact (boundary_domain_iff_integrable_guarded B β n hn f y).mpr hi

/-- H `Zf`, used in `prop:OCYinvar`: the whole-line integral domain is Borel. -/
-- ERRATUM KH-E52: measurable restriction uses the domain at every endpoint.
theorem measurableSet_boundary_path_domain_provider (β : InverseTemperature) (n : ℤ) :
    MeasurableSet {q : Environment × C(ℝ, ℝ) |
      boundary_path_domain q.1 β n q.2} := by
  -- Nonnegative integer endpoints are cofinal, so a countable intersection suffices.
  have heq (q : Environment × C(ℝ, ℝ)) : boundary_path_domain q.1 β n q.2 ↔
      ∀ k : ℕ, boundary_domain q.1 β n q.2 (k : ℝ) := by
    constructor
    · exact fun h k => h k
    · intro hk y
      by_cases hn : 0 ≤ n
      · obtain ⟨k, hky⟩ := exists_nat_ge y
        exact boundary_domain_of_le q.1 β n hn q.2 y k hky (hk k)
      · exact ⟨(hk 0).1, fun hn' => (hn hn').elim⟩
  simp_rw [heq, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => (measurableSet_boundary_domain_provider β n).preimage
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- First-coordinate Fubini decomposition of H `OCYpart`. -/
theorem integral_simplex_first (B : Environment) (β : InverseTemperature)
    (m : ℤ) (d : ℕ) (x y : ℝ) :
    IntegrableOn (simplexWeight B β m (d + 1) x y) (simplex (d + 1) x y) volume ∧
    IntegrableOn (fun w => Real.exp (β.1 * (B m w - B m x)) *
      ∫ u in simplex d w y, simplexWeight B β (m + 1) d w y u) (Set.Icc x y) volume ∧
    (∀ w, IntegrableOn (simplexWeight B β (m + 1) d w y) (simplex d w y) volume) ∧
    (∫ v in simplex (d + 1) x y, simplexWeight B β m (d + 1) x y v) =
      ∫ w in Set.Icc x y, Real.exp (β.1 * (B m w - B m x)) *
        ∫ u in simplex d w y, simplexWeight B β (m + 1) d w y u := by
  classical
  let F := (simplex (d + 1) x y).indicator (simplexWeight B β m (d + 1) x y)
  have hF : Integrable F volume :=
    (integrableOn_simplexWeight B β m (d + 1) x y).integrable_indicator
      (isCompact_simplex (d + 1) x y).measurableSet
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have he (p : ℝ × (Fin d → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk, cast_eq]
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0).symm
  have hp : Integrable (fun p : ℝ × (Fin d → ℝ) => F (Fin.cons p.1 p.2))
      (volume.prod volume) := by
    simpa only [Function.comp_def, he] using
      (hmp.integrable_comp_emb e.measurableEmbedding).2 hF
  have hsection (w : ℝ) : (∫ u, F (Fin.cons w u)) =
      (Set.Icc x y).indicator (fun w => Real.exp (β.1 * (B m w - B m x)) *
        ∫ u in simplex d w y, simplexWeight B β (m + 1) d w y u) w := by
    by_cases hw : w ∈ Set.Icc x y
    · have heq : (fun u => F (Fin.cons w u)) = (simplex d w y).indicator
          (fun u => Real.exp (β.1 * (B m w - B m x)) * simplexWeight B β (m + 1) d w y u) := by
        funext u
        by_cases hu : u ∈ simplex d w y
        · simp only [F, Set.indicator_of_mem ((cons_mem_simplex_iff d x y w u).2 ⟨hw, hu⟩),
            Set.indicator_of_mem hu, simplexWeight_cons]
        · simp only [F, Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (fun h => hu ((cons_mem_simplex_iff d x y w u).1 h).2)]
      rw [heq, integral_indicator (isCompact_simplex d w y).measurableSet,
        integral_const_mul, Set.indicator_of_mem hw]
    · have heq : (fun u => F (Fin.cons w u)) = 0 := by
        funext u
        exact Set.indicator_of_notMem (fun h => hw ((cons_mem_simplex_iff d x y w u).1 h).1) _
      rw [heq, Set.indicator_of_notMem hw]
      exact integral_zero _ _
  have hi := hp.integral_prod_left
  simp_rw [hsection] at hi
  refine ⟨integrableOn_simplexWeight B β m (d + 1) x y,
    (integrable_indicator_iff measurableSet_Icc).1 hi,
    fun w => integrableOn_simplexWeight B β (m + 1) d w y, ?_⟩
  calc
    _ = ∫ v, F v := (integral_indicator (isCompact_simplex (d + 1) x y).measurableSet).symm
    _ = ∫ p : ℝ × (Fin d → ℝ), F (Fin.cons p.1 p.2) ∂volume.prod volume := by
      simpa only [he] using (hmp.integral_comp' F).symm
    _ = ∫ w, ∫ u, F (Fin.cons w u) := integral_prod _ hp
    _ = _ := by simp_rw [hsection]; exact integral_indicator measurableSet_Icc

/-- H `Zcomp` at the first level above the starting level. -/
theorem zSd_first (B : Environment) (β : InverseTemperature) (m n : ℤ)
    (hmn : m < n) (x y : ℝ) (hxy : x ≤ y) :
    Integrable (fun w : Set.Icc x y =>
      Real.exp (β.1 * (B m w.1 - B m x)) *
        (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(w.1, y), w.2.2⟩).1)
      (volume.comap (Subtype.val : Set.Icc x y → ℝ)) ∧
    (zSd B β ⟨(m, n), hmn.le⟩ ⟨(x, y), hxy⟩).1 =
      ∫ w : Set.Icc x y, Real.exp (β.1 * (B m w.1 - B m x)) *
        (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(w.1, y), w.2.2⟩).1
        ∂(volume.comap (Subtype.val : Set.Icc x y → ℝ)) := by
  let d := (n - (m + 1)).toNat
  have hd : (n - m).toNat = d + 1 := by dsimp [d]; omega
  have hi := integral_simplex_first B β m d x y
  have hs : (fun w : Set.Icc x y => Real.exp (β.1 * (B m w.1 - B m x)) *
      (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(w.1, y), w.2.2⟩).1) =
      (fun w => Real.exp (β.1 * (B m w - B m x)) *
        ∫ u in simplex d w y, simplexWeight B β (m + 1) d w y u) ∘ Subtype.val := by
    rfl
  constructor
  · rw [hs, ← integrableOn_iff_comap_subtypeVal measurableSet_Icc]
    exact hi.2.1
  · rw [hs]
    change (∫ v in simplex (n - m).toNat x y,
      simplexWeight B β m (n - m).toNat x y v) = _
    rw [hd, hi.2.2.2]
    exact (integral_subtype_comap measurableSet_Icc _).symm

/-- The finite-layer exponential estimate for H `Zf` from affine path envelopes. -/
theorem simplexWeight_le_exp (B : Environment) (β : InverseTemperature) (m : ℤ)
    (d : ℕ) (x y ε : ℝ) (hxy : x ≤ y) (hε : 0 ≤ ε) (C : Fin (d + 1) → ℝ)
    (hC : ∀ i : Fin (d + 1), ∀ t ≤ y, |B (m + (i.val : ℤ)) t| ≤ C i - ε * t)
    (w : Fin d → ℝ) (hw : w ∈ simplex d x y) :
    simplexWeight B β m d x y w ≤
      Real.exp (2 * β.1 * ∑ i, C i - 2 * β.1 * ε * (d + 1) * x) := by
  have hl (i : Fin (d + 1)) : x ≤ (Fin.cons x w : Fin (d + 1) → ℝ) i ∧ (Fin.cons x w : Fin (d + 1) → ℝ) i ≤ y := by
    cases i using Fin.cases with
    | zero => exact ⟨le_rfl, hxy⟩
    | succ i => exact ⟨hw.1.1 i, hw.1.2 i⟩
  have hr (i : Fin (d + 1)) : x ≤ (Fin.snoc w y : Fin (d + 1) → ℝ) i ∧ (Fin.snoc w y : Fin (d + 1) → ℝ) i ≤ y := by
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using And.intro hxy (le_rfl : y ≤ y)
    | cast i => simpa only [Fin.snoc_castSucc] using And.intro (hw.1.1 i) (hw.1.2 i)
  have hi (i : Fin (d + 1)) :
      B (m + (i.val : ℤ)) ((Fin.snoc w y : Fin (d + 1) → ℝ) i) - B (m + (i.val : ℤ)) ((Fin.cons x w : Fin (d + 1) → ℝ) i) ≤
        2 * C i - 2 * ε * x := by
    have h1 := hC i _ (hr i).2
    have h2 := hC i _ (hl i).2
    have h3 := (le_abs_self (B (m + (i.val : ℤ)) ((Fin.snoc w y : Fin (d + 1) → ℝ) i)))
    have h4 := neg_le_abs (B (m + (i.val : ℤ)) ((Fin.cons x w : Fin (d + 1) → ℝ) i))
    have h5 := mul_le_mul_of_nonneg_left (hr i).1 hε
    have h6 := mul_le_mul_of_nonneg_left (hl i).1 hε
    linarith only [h1, h2, h3, h4, h5, h6]
  apply Real.exp_le_exp.mpr
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)) β.2.le
  refine hs.trans_eq ?_
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Triangular Fubini interchange used in the induction for H `Zcomp`. -/
theorem integral_triangle_swap (f : ℝ × ℝ → ℝ) (hf : Continuous f) (x y : ℝ) :
    (∀ u, IntegrableOn (fun w => f (u, w)) (Set.Icc u y) volume) ∧
    (∀ w, IntegrableOn (fun u => f (u, w)) (Set.Icc x w) volume) ∧
    IntegrableOn (fun u => ∫ w in Set.Icc u y, f (u, w)) (Set.Icc x y) volume ∧
    IntegrableOn (fun w => ∫ u in Set.Icc x w, f (u, w)) (Set.Icc x y) volume ∧
    (∫ u in Set.Icc x y, ∫ w in Set.Icc u y, f (u, w)) =
      ∫ w in Set.Icc x y, ∫ u in Set.Icc x w, f (u, w) := by
  classical
  let D : Set (ℝ × ℝ) := Set.Icc (x, x) (y, y) ∩ {p | p.1 ≤ p.2}
  have hD : IsCompact D := isCompact_Icc.inter_right (isClosed_le continuous_fst continuous_snd)
  let F := D.indicator f
  have hF : Integrable F (volume.prod volume) :=
    (hf.continuousOn.integrableOn_compact hD).integrable_indicator hD.measurableSet
  have hleft (u w : ℝ) : (u, w) ∈ D ↔ u ∈ Set.Icc x y ∧ w ∈ Set.Icc u y := by
    change ((x ≤ u ∧ x ≤ w) ∧ (u ≤ y ∧ w ≤ y)) ∧ u ≤ w ↔ _
    constructor
    · rintro ⟨⟨hl, hr⟩, hle⟩
      exact ⟨⟨hl.1, hr.1⟩, ⟨hle, hr.2⟩⟩
    · rintro ⟨hu, hw⟩
      exact ⟨⟨⟨hu.1, hu.1.trans hw.1⟩, ⟨hu.2, hw.2⟩⟩, hw.1⟩
  have hright (u w : ℝ) : (u, w) ∈ D ↔ w ∈ Set.Icc x y ∧ u ∈ Set.Icc x w := by
    change ((x ≤ u ∧ x ≤ w) ∧ (u ≤ y ∧ w ≤ y)) ∧ u ≤ w ↔ _
    constructor
    · rintro ⟨⟨hl, hr⟩, hle⟩
      exact ⟨⟨hl.2, hr.2⟩, ⟨hl.1, hle⟩⟩
    · rintro ⟨hw, hu⟩
      exact ⟨⟨⟨hu.1, hw.1⟩, ⟨hu.2.trans hw.2, hw.2⟩⟩, hu.2⟩
  have hl (u : ℝ) : (∫ w, F (u, w)) =
      (Set.Icc x y).indicator (fun u => ∫ w in Set.Icc u y, f (u, w)) u := by
    by_cases hu : u ∈ Set.Icc x y
    · have he : (fun w => F (u, w)) = (Set.Icc u y).indicator (fun w => f (u, w)) := by
        funext w
        simp only [F, Set.indicator_apply, hleft, hu, true_and]
      rw [he, integral_indicator measurableSet_Icc, Set.indicator_of_mem hu]
    · have he : (fun w => F (u, w)) = fun _ => 0 := by
        funext w
        simp only [F, Set.indicator_apply, hleft, hu, false_and, ite_false]
      rw [he, integral_zero, Set.indicator_of_notMem hu]
  have hr (w : ℝ) : (∫ u, F (u, w)) =
      (Set.Icc x y).indicator (fun w => ∫ u in Set.Icc x w, f (u, w)) w := by
    by_cases hw : w ∈ Set.Icc x y
    · have he : (fun u => F (u, w)) = (Set.Icc x w).indicator (fun u => f (u, w)) := by
        funext u
        simp only [F, Set.indicator_apply, hright, hw, true_and]
      rw [he, integral_indicator measurableSet_Icc, Set.indicator_of_mem hw]
    · have he : (fun u => F (u, w)) = fun _ => 0 := by
        funext u
        simp only [F, Set.indicator_apply, hright, hw, false_and, ite_false]
      rw [he, integral_zero, Set.indicator_of_notMem hw]
  have hiL := hF.integral_prod_left
  have hiR := hF.integral_prod_right
  simp_rw [hl] at hiL
  simp_rw [hr] at hiR
  refine ⟨fun u => (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc,
    fun w => (hf.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact isCompact_Icc,
    (integrable_indicator_iff measurableSet_Icc).1 hiL,
    (integrable_indicator_iff measurableSet_Icc).1 hiR, ?_⟩
  have he := integral_integral_swap (f := fun u w : ℝ => F (u, w)) hF
  simpa only [hl, hr, integral_indicator measurableSet_Icc] using he

end PathLaws.Polymer.SemiDiscrete
