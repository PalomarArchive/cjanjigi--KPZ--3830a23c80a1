module

public import KPZHorizon.HighTemperatureLimitAux
public import KPZHorizon.InputsLaw
public import KPZHorizon.Horizon

@[expose] public section

/-!
# Two-profile concentration for the high-temperature limit

H `thm:lambda-F`, `inc_dist`, and `thm:SHlimit`.
The Gamma input is the settled interface H `lem:int_Gamma`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open PathLaws PathLaws.Queues
open scoped ENNReal

universe u

namespace KPZHorizon.HighTemperature

/-- H `inc_dist`: split the queue integral at zero and subtract the
driver. The queue input supplies the half-line integral guards. -/
theorem d_difference_log (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) :
    IntervalIntegrable (queueWeight β p.1.1 p.1.2) volume 0 y ∧
      d β p y - p.1.1 y = β.1⁻¹ * Real.log (1 +
        (queueWeightIntegral β p 0)⁻¹ *
          ∫ x in 0..y, queueWeight β p.1.1 p.1.2 x) := by
  have hi : IntervalIntegrable (queueWeight β p.1.1 p.1.2) volume 0 y :=
    (continuous_queueWeight β p.1.1 p.1.2).intervalIntegrable _ _
  have hpos0 : 0 < queueWeightIntegral β p 0 := (p.2.2 0).2.2
  have hposy : 0 < queueWeightIntegral β p y := (p.2.2 y).2.2
  -- H `inc_dist`: pinning makes the endpoint weight one, so the shared
  -- cumulative-integral split gives the normalized queue ratio.
  have hweight0 : queueWeight β p.1.1 p.1.2 0 = 1 := by
    simp only [queueWeight, p.1.1.property, p.1.2.property, sub_self,
      mul_zero, Real.exp_zero]
  have hr : queueWeightIntegral β p y / queueWeightIntegral β p 0 =
      1 + (queueWeightIntegral β p 0)⁻¹ *
        ∫ x in 0..y, queueWeight β p.1.1 p.1.2 x := by
    have hs := cumulative_ratio_split (fun t => (p.2.2 t).2.1)
      (by rw [hweight0]; exact one_ne_zero) hpos0.ne' (y := y)
    simp only [hweight0, div_one] at hs
    change queueWeightIntegral β p y / queueWeightIntegral β p 0 =
      1 + (∫ x in 0..y, queueWeight β p.1.1 p.1.2 x) / queueWeightIntegral β p 0 at hs
    simpa only [div_eq_mul_inv, mul_comm] using hs
  refine ⟨hi, ?_⟩
  rw [← hr, Real.log_div hposy.ne' hpos0.ne']
  unfold d
  rw [q_eq_log_weightIntegral, q_eq_log_weightIntegral]
  rw [p.1.1.property, p.1.2.property]
  ring

/-- H `thm:lambda-F` and `FYXrep_expand`: the positive-position
departure-minus-driver difference converges in probability to its drift.
Uses the Gamma law H `lem:int_Gamma`. -/
theorem queue_difference_concentration
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ℕ → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) atTop (𝓝 0))
    (a b : ℝ) (hab : a < b) (B Y : Ω → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).1) P 1 b)
    (hi : IndepFun (fun ω => (B ω).1) (fun ω => (Y ω).1) P)
    (D : ℕ → Ω → PinnedPath)
    (hD : ∀ n, ∀ᵐ ω ∂P, is_d (γ n) (B ω) (Y ω) (D n ω))
    (y : ℝ) (hy : 0 < y) :
    TendstoInMeasure P (fun n ω => D n ω y - B ω y) atTop
      (fun _ => (b - a) * y) := by
  -- The input difference has diffusivity two; its centered normalization
  -- is the single standard Brownian path in the source representation.
  have hdiff := (brownian_sum_sub_independent_provider P
    (fun ω => (B ω).1) (fun ω => (Y ω).1) 1 a b hB hY hi).2.1
  let W : Ω → C(ℝ, ℝ) := fun ω => (Real.sqrt 2)⁻¹ •
    ((Y ω).1 - (B ω).1 - linearDriftPath (b - a))
  have hW : IsTwoSidedBrownianReal W P := by
    simpa only [mul_one] using hdiff.2
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he (n : ℕ) (ω : Ω) :
      (fun x => Real.exp (Real.sqrt 2 * (γ n).1 * W ω x + (b - a) * (γ n).1 * x)) =
        queueWeight (γ n) (B ω) (Y ω) := by
    funext x
    congr 1
    change Real.sqrt 2 * (γ n).1 *
      ((Real.sqrt 2)⁻¹ * (Y ω x - B ω x - (b - a) * x)) +
        (b - a) * (γ n).1 * x = (γ n).1 * (Y ω x - B ω x)
    field_simp [hsqrt]
    ring
  choose X hX hXlaw using fun n =>
    reciprocal_exponential_functional_gamma_provider P W hW (γ n) (b - a) (sub_pos.mpr hab)
  -- The Gamma concentration is applied to X/γ, as corrected in KH-E8.
  have ht := (log_integral_inMeasure P γ hγ (b - a) y (sub_pos.mpr hab) hy
    W hW.aemeasurable_and_zero_provider.1 X hXlaw).2
  apply ht.congr_left
  intro n
  filter_upwards [hX n, hD n] with ω hω hωD
  obtain ⟨p, hp, hd⟩ := hωD
  have hpB : p.1.1 = B ω := congrArg Prod.fst hp
  have hpY : p.1.2 = Y ω := congrArg Prod.snd hp
  have hx : X n ω = (queueWeightIntegral (γ n) p 0)⁻¹ := by
    rw [hω.2.2.2]
    simp only [he, queueWeightIntegral, hpB, hpY]
  rw [he, hx, hd y, ← hpB, ← hpY]
  exact (d_difference_log (γ n) p y).2.symm

/-- H `mubeta` and `FY500`: realize all inverse temperatures of a fixed finite
drift vector on one Brownian input space, using only the actual slope domain. -/
theorem finite_realization {k : ℕ} (lam : OrderedDrifts k)
    (γ : ℕ → PositiveTemperature) (P : ℕ → Measure HorizonPath)
    (hP : ∀ n, is_kpz_horizon_law (γ n) (P n)) :
    ∃ Q : Measure (ySpaceReal k), IsProbabilityMeasure Q ∧
      is_nu lam (Q.map Subtype.val) ∧
      ∃ F : ℕ → ySpaceReal k → xSpaceReal k,
        (∀ n Y, is_script_d (γ n) Y.1 (F n Y).1) ∧
        (∀ n, Measurable (F n)) ∧
        ∀ n, (P n).map (PathLaws.Cadlag.profileProjection lam.1) =
          Q.map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => ((F n Y).1 i).1)) := by
  obtain ⟨ν, hν, _⟩ := nu_exists_unique_provider k lam
  let : IsProbabilityMeasure ν := hν.1
  have mS := measurableSet_ySpace_provider k Set.univ MeasurableSet.univ
  obtain ⟨Q, hQ, he⟩ := supported_subtype_law ν (ySpaceReal k) mS
    ((mem_ae_iff_prob_eq_one mS).mpr (nu_supported_provider lam ν hν).2)
  have hmaps (n : ℕ) : ∃ F : ySpaceReal k → xSpaceReal k,
      (∀ Y, is_script_d (γ n) Y.1 (F Y).1) ∧ Measurable F :=
    script_d_map_measurable_provider (γ n) k Set.univ MeasurableSet.univ
  choose F hF mF using hmaps
  have hQν : is_nu lam (Q.map Subtype.val) := he.symm ▸ hν
  refine ⟨Q, hQ, hQν, F, hF, mF, ?_⟩
  intro n
  obtain ⟨μ, hμ, hmap⟩ := (hP n).2 k lam
  have hμ' : is_mu (γ n) lam (Q.map (fun Y => (F n Y).1)) :=
    ⟨Q, hQν, F n, hF n, mF n, rfl⟩
  rw [hmap, mu_unique (γ n) lam μ _ hμ hμ']
  have mG : Measurable (fun Y : ySpaceReal k => (F n Y).1) :=
    measurable_subtype_coe.comp (mF n)
  have mV : Measurable (fun Y : Fin k → PinnedPath =>
      PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)) :=
    PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
      measurable_forget_pinning
  exact Measure.map_map mV mG

/-- H `thm:lambda-F` and `XYconv`: tail probabilities of the positive
spatial two-profile difference vanish. -/
theorem horizon_difference_positive
    (γ : ℕ → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) atTop (𝓝 0))
    (P : ℕ → Measure HorizonPath) (hP : ∀ n, is_kpz_horizon_law (γ n) (P n))
    (a b : ℝ) (hab : a < b) (y : ℝ) (hy : 0 < y) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (P n) {F | ε ≤ |F.1 b y - F.1 a y - (b - a) * y|})
      atTop (𝓝 0) := by
  let lam : OrderedDrifts 2 := ⟨![a, b], Fin.strictMono_iff_lt_succ.mpr (fun i => by
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    exact hab)⟩
  obtain ⟨Q, hQ, hν, F, hF, mF, hmap⟩ := finite_realization lam γ P hP
  let : IsProbabilityMeasure Q := hQ
  have hb (i : Fin 2) : is_two_sided_brownian_with_drift
      (fun Z : ySpaceReal 2 => (Z.1 i).1) Q 1 (lam.1 i) :=
    (brownian_map_iff Q Subtype.val measurable_subtype_coe
      (fun Z : Fin 2 → PinnedPath => (Z i).1)
      (measurable_subtype_coe.comp (measurable_pi_apply i)) 1 (lam.1 i)).mp (hν.2.2 i)
  have hi : IndepFun (fun Z : ySpaceReal 2 => (Z.1 0).1)
      (fun Z : ySpaceReal 2 => (Z.1 1).1) Q := by
    have h := (indep_map_iff Q Subtype.val measurable_subtype_coe
      (fun (i : Fin 2) (Z : Fin 2 → PinnedPath) => (Z i).1)
      (fun i => measurable_subtype_coe.comp (measurable_pi_apply i))).mp hν.2.1
    exact h.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hfirst (n : ℕ) (Z : ySpaceReal 2) : (F n Z).1 0 = Z.1 0 := hF n Z 0
  have hd (n : ℕ) (Z : ySpaceReal 2) :
      is_d (γ n) (Z.1 0) (Z.1 1) ((F n Z).1 1) := by
    have h := hF n Z 1
    change ∃ V, V = Z.1 1 ∧ is_d (γ n) (Z.1 0) V ((F n Z).1 1) at h
    obtain ⟨V, rfl, hV⟩ := h
    exact hV
  have ht := queue_difference_concentration Q γ hγ
    a b hab (fun Z : ySpaceReal 2 => Z.1 0) (fun Z => Z.1 1) (hb 0) (hb 1) hi
    (fun n Z => (F n Z).1 1) (fun n => .of_forall (hd n)) y hy
  have heval : Measurable (fun f : C(ℝ, Fin 2 → ℝ) => f y 1 - f y 0) := by
    fun_prop
  have hdist (n : ℕ) : IdentDistrib
      (fun Z : ySpaceReal 2 => (F n Z).1 1 y - Z.1 0 y)
      (fun G : HorizonPath => G.1 b y - G.1 a y) Q (P n) := by
    have h : IdentDistrib
        (fun Z => PathLaws.WholeLine.bundleProfiles (fun i => ((F n Z).1 i).1))
        (PathLaws.Cadlag.profileProjection lam.1) Q (P n) :=
      ⟨(PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
          (measurable_forget_pinning.comp (measurable_subtype_coe.comp (mF n)))).aemeasurable,
        (PathLaws.Cadlag.measurable_profileProjection_provider lam.1).aemeasurable,
        (hmap n).symm⟩
    have h' := h.comp heval
    change IdentDistrib (fun Z => (F n Z).1 1 y - (F n Z).1 0 y)
      (fun G => G.1 b y - G.1 a y) Q (P n) at h'
    simpa only [hfirst] using h'
  have hevent (n : ℕ) :
      Q {Z | ε ≤ |(F n Z).1 1 y - Z.1 0 y - (b - a) * y|} =
        (P n) {G | ε ≤ |G.1 b y - G.1 a y - (b - a) * y|} :=
    (hdist n).measure_mem_eq (s := {z : ℝ | ε ≤ |z - (b - a) * y|})
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
  simpa only [Real.dist_eq, hevent] using (tendstoInMeasure_iff_dist.mp ht ε hε)

/-- H `thm:SHlimit`: negative spatial positions follow from `itm:shinv`
and pinning, as corrected in KH-E8. Equal drifts and zero position are
included for the finite union bound. -/
theorem horizon_difference_tail
    (γ : ℕ → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) atTop (𝓝 0))
    (P : ℕ → Measure HorizonPath) (hP : ∀ n, is_kpz_horizon_law (γ n) (P n))
    (a b : ℝ) (hab : a ≤ b) (y ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (P n) {F | ε ≤ |F.1 b y - F.1 a y - (b - a) * y|})
      atTop (𝓝 0) := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa only [sub_self, zero_mul, abs_zero, not_le_of_gt hε, ofPred_false,
      measure_empty] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hpin (n : ℕ) (c : ℝ) : ∀ᵐ F ∂P n, F.1 c 0 = 0 :=
    (is_two_sided_brownian_with_drift_aemeasurable_zero_provider (P n)
      (PathLaws.Cadlag.eval c) 1 c
      (horizon_brownian (γ n) (P n) (hP n) c)).2
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have ht := horizon_difference_positive
      γ hγ P hP a b hab (-y) (neg_pos.mpr hy) ε hε
    have he (n : ℕ) :
        (P n) {F | ε ≤ |F.1 b y - F.1 a y - (b - a) * y|} =
          (P n) {F | ε ≤ |F.1 b (-y) - F.1 a (-y) - (b - a) * (-y)|} := by
      have hm : Measurable (fun G : ℝ → C(ℝ, ℝ) => G b (-y) - G a (-y)) :=
        ((ContinuousMap.measurable_eval (-y)).comp (measurable_pi_apply b)).sub
          ((ContinuousMap.measurable_eval (-y)).comp (measurable_pi_apply a))
      have hd := (horizon_translation_invariance_provider (γ n) y (P n) (hP n)).comp hm
      let S : Set ℝ := {z | ε ≤ |z - (b - a) * (-y)|}
      have mS : MeasurableSet S :=
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
      calc
        _ = (P n) ((fun F => horizonReanchorFamily y F b (-y) -
            horizonReanchorFamily y F a (-y)) ⁻¹' S) := by
          apply measure_congr
          filter_upwards [hpin n a, hpin n b] with F hFa hFb
          apply propext
          change (ε ≤ |F.1 b y - F.1 a y - (b - a) * y|) ↔
            ε ≤ |(F.1 b (-y + y) - F.1 b y) -
              (F.1 a (-y + y) - F.1 a y) - (b - a) * (-y)|
          rw [neg_add_cancel, hFa, hFb]
          have ha : (0 - F.1 b y) - (0 - F.1 a y) - (b - a) * (-y) =
              -(F.1 b y - F.1 a y - (b - a) * y) := by ring
          rw [ha, abs_neg]
        _ = _ := hd.measure_mem_eq mS
    simpa only [← he] using ht
  · have he (n : ℕ) : (P n) {F | ε ≤ |F.1 b 0 - F.1 a 0 - (b - a) * 0|} = 0 := by
      calc
        _ = (P n) ∅ := by
          apply measure_congr
          filter_upwards [hpin n a, hpin n b] with F hFa hFb
          simp only [hFa, hFb, sub_self, mul_zero, abs_zero,
            not_le_of_gt hε, mem_empty_iff_false]
        _ = 0 := measure_empty
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · exact horizon_difference_positive
      γ hγ P hP a b hab y hy ε hε

/-- H `thm:SHlimit`: the finite union bound, the fixed first Brownian
marginal and Slutsky's theorem identify the joint finite spatial limits. -/
theorem horizon_fdd_limit
    {k : ℕ} (lam : OrderedDrifts (k + 1))
    (γ : ℕ → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) atTop (𝓝 0))
    (P : ℕ → Measure HorizonPath) (hP : ∀ n, is_kpz_horizon_law (γ n) (P n))
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : IsTwoSidedBrownianReal (fun B => B) W) (A : Finset ℝ) :
    Tendsto (fun n =>
      ProbabilityMeasure.map (ProbabilityMeasure.map
        (⟨P n, (hP n).1⟩ : ProbabilityMeasure HorizonPath)
        (PathLaws.Cadlag.profileProjection lam.1)) (PathLaws.WholeLine.finiteSpatialEval A))
      atTop (𝓝 (W.map (fun B => fun x : A => fun i => B x.1 + lam.1 i * x.1))) := by
  classical
  obtain ⟨Q, hQ, hν, F, hF, mF, hmap⟩ := finite_realization lam γ P hP
  let : IsProbabilityMeasure Q := hQ
  let X : ℕ → ySpaceReal (k + 1) → A → Fin (k + 1) → ℝ :=
    fun n Z x i => (F n Z).1 i x.1
  let Z : ySpaceReal (k + 1) → A → Fin (k + 1) → ℝ :=
    fun Z x i => Z.1 0 x.1 + (lam.1 i - lam.1 0) * x.1
  have mX (n : ℕ) : Measurable (X n) :=
    Measurable.of_eval fun x => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval x.1).comp (measurable_subtype_coe.comp
        ((measurable_pi_apply i).comp (measurable_subtype_coe.comp (mF n))))
  have mfirst : Measurable (fun ω : ySpaceReal (k + 1) => ω.1 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have mfirstVal : Measurable (fun ω : ySpaceReal (k + 1) => (ω.1 0).1) :=
    measurable_subtype_coe.comp mfirst
  have mZ : Measurable Z :=
    Measurable.of_eval fun x => Measurable.of_eval fun _ =>
      ((ContinuousMap.measurable_eval x.1).comp mfirstVal).add_const _
  have hfirst (n : ℕ) (ω : ySpaceReal (k + 1)) : (F n ω).1 0 = ω.1 0 := hF n ω 0
  have hvector (n : ℕ) : IdentDistrib
      (fun ω => PathLaws.WholeLine.bundleProfiles (fun i => ((F n ω).1 i).1))
      (PathLaws.Cadlag.profileProjection lam.1) Q (P n) :=
    ⟨(PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
        (measurable_forget_pinning.comp (measurable_subtype_coe.comp (mF n)))).aemeasurable,
      (PathLaws.Cadlag.measurable_profileProjection_provider lam.1).aemeasurable, (hmap n).symm⟩
  -- H `thm:SHlimit`: the finite union bound makes all differences from
  -- the first coordinate converge to their deterministic drift differences.
  have hdifferences : TendstoInMeasure Q (fun n ω => X n ω - Z ω) atTop 0 := by
    apply inMeasure_pi Q
    intro x
    apply inMeasure_pi Q
    intro i
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have ht := horizon_difference_tail
      γ hγ P hP (lam.1 0) (lam.1 i) (lam.2.monotone (Fin.zero_le i)) x.1 ε hε
    have he (n : ℕ) : Q {ω | ε ≤ ‖X n ω x i - Z ω x i‖} =
        (P n) {G | ε ≤ |G.1 (lam.1 i) x.1 - G.1 (lam.1 0) x.1 -
          (lam.1 i - lam.1 0) * x.1|} := by
      have hm : Measurable (fun f : C(ℝ, Fin (k + 1) → ℝ) => f x.1 i - f x.1 0) := by
        fun_prop
      have hid := (hvector n).comp hm
      have hs : MeasurableSet {z : ℝ | ε ≤ |z - (lam.1 i - lam.1 0) * x.1|} :=
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)).measurableSet
      calc
        _ = Q {ω | ε ≤ |(F n ω).1 i x.1 - (F n ω).1 0 x.1 -
            (lam.1 i - lam.1 0) * x.1|} := by
          congr 1
          ext ω
          dsimp only [X, Z, mem_ofPred_eq]
          rw [Real.norm_eq_abs, hfirst, sub_add_eq_sub_sub]
        _ = _ := hid.measure_mem_eq hs
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, he] using ht
  -- The first output is the common first input. Centering it produces
  -- the single Brownian motion shared by all limiting coordinates.
  have hb : is_two_sided_brownian_with_drift
      (fun ω : ySpaceReal (k + 1) => (ω.1 0).1) Q 1 (lam.1 0) :=
    (brownian_map_iff Q Subtype.val measurable_subtype_coe
      (fun Y : Fin (k + 1) → PinnedPath => (Y 0).1)
      (measurable_subtype_coe.comp (measurable_pi_apply 0)) 1 (lam.1 0)).mp (hν.2.2 0)
  have hstd : IsTwoSidedBrownianReal
      (fun ω : ySpaceReal (k + 1) => (ω.1 0).1 - linearDriftPath (lam.1 0)) Q := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using hb.2
  have hid : IdentDistrib Z
      (fun B : C(ℝ, ℝ) => fun x : A => fun i => B x.1 + lam.1 i * x.1) Q W := by
    have hm : Measurable (fun B : C(ℝ, ℝ) => fun x : A => fun i : Fin (k + 1) =>
        B x.1 + lam.1 i * x.1) :=
      Measurable.of_eval fun x => Measurable.of_eval fun _ =>
        (ContinuousMap.measurable_eval x.1).add_const _
    have h := (hstd.identDistrib_provider hW).comp hm
    simp only [Function.comp_def] at h
    convert h using 1
    funext ω x i
    change ω.1 0 x.1 + (lam.1 i - lam.1 0) * x.1 =
      ω.1 0 x.1 - lam.1 0 * x.1 + lam.1 i * x.1
    ring
  -- The first marginal has a constant Brownian law. Slutsky's theorem
  -- adds the vanishing vector of errors to this common Brownian vector.
  have hconstant : TendstoInDistribution (fun _ : ℕ => Z) atTop Z
      (fun _ => Q) Q := tendstoInDistribution_const mZ.aemeasurable
  have hsum (n : ℕ) : Z + (fun ω => X n ω - Z ω) = X n := by
    funext ω x i
    change Z ω x i + (X n ω x i - Z ω x i) = X n ω x i
    ring
  have hd := hconstant.add_of_tendstoInMeasure_const hdifferences
    (fun n => (mX n).aemeasurable.sub mZ.aemeasurable)
  simp only [hsum] at hd
  change TendstoInDistribution X atTop (fun ω => Z ω + 0) (fun _ => Q) Q at hd
  simp only [add_zero] at hd
  have hprob (n : ℕ) : (⟨Q.map (X n), inferInstance⟩ :
      ProbabilityMeasure (A → Fin (k + 1) → ℝ)) =
      ProbabilityMeasure.map (ProbabilityMeasure.map
        (⟨P n, (hP n).1⟩ : ProbabilityMeasure HorizonPath)
        (PathLaws.Cadlag.profileProjection lam.1)) (PathLaws.WholeLine.finiteSpatialEval A) := by
    apply Subtype.ext
    change Q.map (X n) = ((P n).map (PathLaws.Cadlag.profileProjection lam.1)).map _
    rw [hmap n]
    have mE : Measurable (PathLaws.WholeLine.finiteSpatialEval A :
        C(ℝ, Fin (k + 1) → ℝ) → A → Fin (k + 1) → ℝ) :=
      Measurable.of_eval fun x => ContinuousMap.measurable_eval x.1
    have mG : Measurable (fun ω : ySpaceReal (k + 1) =>
        PathLaws.WholeLine.bundleProfiles (fun i => ((F n ω).1 i).1)) :=
      PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
        (measurable_forget_pinning.comp (measurable_subtype_coe.comp (mF n)))
    exact (Measure.map_map mE mG).symm
  have hlimit : (⟨Q.map Z, inferInstance⟩ :
      ProbabilityMeasure (A → Fin (k + 1) → ℝ)) =
      W.map (fun B => fun x : A => fun i => B x.1 + lam.1 i * x.1) := Subtype.ext hid.map_eq
  simpa only [hprob, hlimit] using hd.tendsto

/-- H `thm:SHlimit`: joint finite spatial convergence and tightness of
the fixed Brownian marginals give whole-line path convergence. -/
theorem horizon_path_limit
    {k : ℕ} (lam : OrderedDrifts k)
    (γ : ℕ → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) atTop (𝓝 0))
    (P : ℕ → Measure HorizonPath) (hP : ∀ n, is_kpz_horizon_law (γ n) (P n))
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨P n, (hP n).1⟩ : ProbabilityMeasure HorizonPath)
      (PathLaws.Cadlag.profileProjection lam.1)) atTop
      (𝓝 (W.map (fun B => PathLaws.WholeLine.bundleProfiles
        (fun i => B + linearDriftPath (lam.1 i))))) := by
  cases k with
  | zero =>
    apply tendsto_const_nhds.congr'
    exact .of_forall fun _ => probabilityMeasure_eq_of_subsingleton _ _
  | succ k =>
    let V (n : ℕ) : ProbabilityMeasure C(ℝ, Fin (k + 1) → ℝ) :=
      ProbabilityMeasure.map (⟨P n, (hP n).1⟩ : ProbabilityMeasure HorizonPath)
        (PathLaws.Cadlag.profileProjection lam.1)
    let U : ProbabilityMeasure C(ℝ, Fin (k + 1) → ℝ) :=
      W.map (fun B => PathLaws.WholeLine.bundleProfiles (fun i => B + linearDriftPath (lam.1 i)))
    have hU : Continuous (fun B : C(ℝ, ℝ) => PathLaws.WholeLine.bundleProfiles
        (fun i : Fin (k + 1) => B + linearDriftPath (lam.1 i))) :=
      PathLaws.WholeLine.continuous_bundleProfiles_provider.comp
        (continuous_pi fun _ => continuous_id.add continuous_const)
    apply PathLaws.WholeLine.tendsto_vector_paths_of_tight_window_marginals_of_fdd_provider V U
    · intro i m
      have mR := (PathLaws.WholeLine.continuous_restrictToWindow_provider (E := ℝ) m).measurable
      have mE : Measurable (fun f : C(ℝ, Fin (k + 1) → ℝ) =>
          PathLaws.WholeLine.restrictToWindow m (PathLaws.WholeLine.profileCoordinate i f)) :=
        mR.comp (ContinuousMap.continuous_postcomp (ContinuousMap.eval i)).measurable
      have he (n : ℕ) :
          ((V n).map (fun f => PathLaws.WholeLine.restrictToWindow m
            (PathLaws.WholeLine.profileCoordinate i f))).toMeasure =
          ((V 0).map (fun f => PathLaws.WholeLine.restrictToWindow m
            (PathLaws.WholeLine.profileCoordinate i f))).toMeasure := by
        have hb (n : ℕ) := horizon_brownian (γ n) (P n) (hP n) (lam.1 i)
        have hid := (identDistrib_two_sided_brownian_with_drift_provider (P n) (P 0)
          (PathLaws.Cadlag.eval (lam.1 i)) (PathLaws.Cadlag.eval (lam.1 i))
          1 (lam.1 i) (hb n) (hb 0)).comp mR
        change ((P n).map (PathLaws.Cadlag.profileProjection lam.1)).map _ =
          ((P 0).map (PathLaws.Cadlag.profileProjection lam.1)).map _
        rw [Measure.map_map mE (PathLaws.Cadlag.measurable_profileProjection_provider lam.1),
          Measure.map_map mE (PathLaws.Cadlag.measurable_profileProjection_provider lam.1)]
        exact hid.map_eq
      simpa only [he, Set.range_const] using
        (isTightMeasureSet_singleton (μ := ((V 0).map (fun f =>
          PathLaws.WholeLine.restrictToWindow m (PathLaws.WholeLine.profileCoordinate i f))).toMeasure))
    · intro A
      have mE : Measurable (PathLaws.WholeLine.finiteSpatialEval A :
          C(ℝ, Fin (k + 1) → ℝ) → A → Fin (k + 1) → ℝ) :=
        Measurable.of_eval fun x => ContinuousMap.measurable_eval x.1
      have he : U.map (PathLaws.WholeLine.finiteSpatialEval A) =
          W.map (fun B => fun x : A => fun i => B x.1 + lam.1 i * x.1) := by
        apply Subtype.ext
        exact Measure.map_map mE hU.measurable
      rw [he]
      exact horizon_fdd_limit lam γ hγ P hP W hW A

end KPZHorizon.HighTemperature
