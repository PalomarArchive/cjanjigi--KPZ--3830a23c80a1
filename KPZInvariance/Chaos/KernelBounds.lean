module
public import KPZInvariance.Chaos.KernelBoundsAux
public import KPZInvariance.Mollified.PathKernelsAux
public import KPZInvariance.Mollified.HeightMeasurable
public import GaussianAnalysis.Operators.SpatialConvolution
public import GaussianAnalysis.Mollifier.Approximation
public import GaussianAnalysis.MultipleIntegral.TimeCellProductsAux
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators Convolution
namespace KPZInvariance
/-- The mollified Brownian interval tests converge in spatial L²; [BI-6.1]. -/
theorem intervalTest_tendsto (φ : GaussianAnalysis.RealMollifier) (y : ℝ) : Tendsto (fun ε : {a : ℝ // 0 < a} => φ.intervalTest ε y) (comap
    Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (GaussianAnalysis.orientedIntervalTest y)) :=
  GaussianAnalysis.intervalTest_tendsto φ y
section Exponentials
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω]
variable (P : Measure Ω) (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
include hW
/-- The Wick exponential in L²; [BI-6.1]. -/
noncomputable def wickL2 (h : H) : Lp ℝ 2 P :=
  (GaussianAnalysis.memLp_two_wickExp P W hW h).toLp (GaussianAnalysis.wickExp W h)
private theorem wickL2_coe (h : H) : (wickL2 P W hW h : Ω → ℝ) =ᵐ[P] GaussianAnalysis.wickExp W h :=
  (GaussianAnalysis.memLp_two_wickExp P W hW h).coeFn_toLp
/-- Gaussian exponentials depend continuously in L² on the Hilbert test; [BI-6.1]. -/
noncomputable def gaussianExpL2 (h : H) : Lp ℝ 2 P :=
  Real.exp (‖h‖ ^ 2 / 2) • wickL2 P W hW h
/-- The L² exponential has its literal Gaussian representative; [BI-6.1]. -/
theorem gaussianExpL2_coe (h : H) : (gaussianExpL2 P W hW h : Ω → ℝ) =ᵐ[P] fun ω => Real.exp (W h ω) := by
  filter_upwards [Lp.coeFn_smul (Real.exp (‖h‖ ^ 2 / 2)) (wickL2 P W hW h),
    wickL2_coe P W hW h] with ω hs hw
  simp only [gaussianExpL2, hs, Pi.smul_apply, hw, smul_eq_mul,
    GaussianAnalysis.wickExp, ← Real.exp_add]
  congr 1
  ring
/-- Continuity of the Gaussian exponential as a map into L²; [BI-6.1]. -/
theorem continuous_gaussianExpL2 : Continuous (gaussianExpL2 P W hW) := by
  obtain ⟨C, _, hestimate⟩ := integral_sq_sub_exp_isonormal_le P W hW
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  -- Compare the literal exponentials before applying Cauchy–Schwarz.
  have hnorm (h : H) : ‖gaussianExpL2 P W hW h - gaussianExpL2 P W hW g‖ ^ 2 =
      ∫ ω, (Real.exp (W h ω) - Real.exp (W g ω)) ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, ← pow_two]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (gaussianExpL2 P W hW h) (gaussianExpL2 P W hW g),
      gaussianExpL2_coe P W hW h, gaussianExpL2_coe P W hW g] with ω hs hh hg
    simp only [hs, Pi.sub_apply, hh, hg]
  -- The fourth Gaussian difference moment vanishes; exponential moments stay continuous.
  have hc : Continuous (fun h : H => Real.sqrt (C * ‖h - g‖ ^ 4) *
      Real.sqrt (8 * (Real.exp (8 * ‖h‖ ^ 2) + Real.exp (8 * ‖g‖ ^ 2)))) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 4)).sqrt.mul
      (continuous_const.mul ((continuous_const.mul (continuous_norm.pow 2)).rexp.add
        continuous_const)).sqrt
  have ht : Tendsto (fun h : H => ‖gaussianExpL2 P W hW h - gaussianExpL2 P W hW g‖ ^ 2)
      (𝓝 g) (𝓝 0) := by
    apply squeeze_zero (fun h => sq_nonneg _) (fun h => ?_)
      (by simpa only [sub_self, norm_zero, zero_pow (by decide : 4 ≠ 0),
        mul_zero, Real.sqrt_zero, zero_mul] using hc.tendsto g)
    rw [hnorm]
    exact (hestimate h g).2
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt
/-- The L² norm of a Gaussian exponential is the exponential of the test's squared norm; [BI-6.1]. -/
theorem gaussianExpL2_norm (h : H) : ‖gaussianExpL2 P W hW h‖ = Real.exp (‖h‖ ^ 2) := by
  let F := gaussianExpL2 P W hW h
  have hi : ‖F‖ ^ 2 = ∫ ω, F ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, pow_two]
  have he : (fun ω => F ω ^ 2) =ᵐ[P] fun ω => Real.exp (2 * W h ω) := by
    filter_upwards [gaussianExpL2_coe P W hW h] with ω hω
    rw [hω, ← Real.exp_nat_mul]
    norm_num
  have hm := (GaussianAnalysis.integral_exp_sum_isonormal_provider P W hW 1
    (fun _ => (2 : ℝ)) (fun _ => h)).2
  simp only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hm
  rw [integral_congr_ae he] at hi
  have hi' : ‖F‖ ^ 2 = Real.exp (‖h‖ ^ 2) ^ 2 := by
    rw [hi, hm, ← Real.exp_nat_mul]
    norm_num
    ring
  exact (sq_eq_sq₀ (norm_nonneg F) (Real.exp_nonneg _)).mp hi'
end Exponentials
/-- Jensen-first domination gives square-integrable chronological kernels and their Gamma bound; [BI-6.1]. -/
theorem memLp_rhoK_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (b : ℝ → E) (hb : StronglyMeasurable b)
    (hbound : ∀ y, ‖b y‖ ≤ Real.exp |y|) (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) : (∀ p : Fin n → ℝ × ℝ, Integrable (fun y =>
    GreensCDRP.rhoK n s y (s + T) x p • b y)) ∧ MemLp (fun p : Fin n → ℝ × ℝ => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y) 2 volume ∧
    eLpNorm (fun p : Fin n → ℝ × ℝ => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y) 2 volume ^ 2 ≤ ENNReal.ofReal (4 * Real.exp (2 * T) *
    Real.exp (2 * |x|) * initialChaosMajorant T n) := by
  let Q := fun c (p : Fin n → ℝ × ℝ) => ∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp (c * y)
  let M := fun p => Q 0 p * (Q 2 p + Q (-2) p)
  let F := fun p : Fin n → ℝ × ℝ => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y
  have hF := stronglyMeasurable_rhoK_integral b hb hbound n s (s + T) x
  -- Apply Jensen before squaring the tail transitions.
  have hpoint (p : Fin n → ℝ × ℝ) : ‖F p‖ ^ 2 ≤ M p := (rhoK_integral_jensen_bound b hb hbound n s T x p).2.2
  have hmajor := (rhoK_jensen_majorant n s T x).2
  -- The integrated majorant gives finite L² norm and the Gamma estimate.
  have hmem : MemLp F 2 volume := hmajor.1.of_le hF.2.aestronglyMeasurable (Eventually.of_forall fun p => by
    change ‖F p‖ ≤ ‖Real.sqrt (M p)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.le_sqrt_of_sq_le (hpoint p))
  refine ⟨hF.1, hmem, ?_⟩
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hmem.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at he
  rw [he]
  refine (lintegral_mono fun p => ?_).trans hmajor.2
  change ‖F p‖ₑ ^ 2 ≤ ENNReal.ofReal (M p)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  exact ENNReal.ofReal_le_ofReal (hpoint p)
/-- Banach-valued endpoint integrals admit joint L² representatives with guarded scalar sections and the integrated Gamma bound; [BI-6.1]. -/
theorem exists_joint_l2_kernel_representative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P] (b : ℝ → Lp ℝ 2 P) (hb : StronglyMeasurable b)
    (hbound : ∀ y, ‖b y‖ ≤ Real.exp |y|) (H : ℝ × Ω → ℝ) (hH : StronglyMeasurable H) (hrep : ∀ y, (b y : Ω → ℝ) =ᵐ[P] fun ω => H (y, ω)) (n
    : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) : ∃ K : Lp ℝ 2 ((volume : Measure (Fin n → ℝ × ℝ)).prod P), (∀ p : Fin n → ℝ × ℝ, Integrable
    (fun y => GreensCDRP.rhoK n s y (s + T) x p • b y)) ∧ (∀ᵐ p ∂(volume : Measure (Fin n → ℝ × ℝ)), (fun ω => K (p, ω)) =ᵐ[P] (∫ y,
    GreensCDRP.rhoK n s y (s + T) x p • b y : Lp ℝ 2 P)) ∧ (∀ᵐ q ∂(volume : Measure (Fin n → ℝ × ℝ)).prod P, ∃ _hi : Integrable (fun y =>
    GreensCDRP.rhoK n s y (s + T) x q.1 * H (y, q.2)), K q = ∫ y, GreensCDRP.rhoK n s y (s + T) x q.1 * H (y, q.2)) ∧ eLpNorm (K : (Fin n →
    ℝ × ℝ) × Ω → ℝ) 2 (volume.prod P) = eLpNorm (fun p : Fin n → ℝ × ℝ => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y) 2 volume ∧ ‖K‖ ^ 2 ≤
    4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n := by
  -- Integrate in L²(P) first, and use the measurable representative isometry to preserve its norm.
  let F := fun p : Fin n → ℝ × ℝ => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y
  have hm := memLp_rhoK_integral b hb hbound n s T x
  have hF := (stronglyMeasurable_rhoK_integral b hb hbound n s (s + T) x).2
  obtain ⟨R, hR, hsections⟩ := GaussianAnalysis.exists_joint_l2_representative P F hF
  have hn := GaussianAnalysis.eLpNorm_joint_l2_representative volume P F hF.aestronglyMeasurable
    R hR (Eventually.of_forall hsections)
  have hmem : MemLp R 2 (volume.prod P) := by
    change eLpNorm R 2 (volume.prod P) < ∞
    rw [hn]
    exact hm.2.1.eLpNorm_lt_top
  let K := hmem.toLp R
  have hK : (K : (Fin n → ℝ × ℝ) × Ω → ℝ) =ᵐ[volume.prod P] R := hmem.coeFn_toLp
  have hKn : eLpNorm (K : (Fin n → ℝ × ℝ) × Ω → ℝ) 2 (volume.prod P) = eLpNorm F 2 volume :=
    (eLpNorm_congr_ae hK).trans hn
  -- Fubini identifies almost every scalar section with its guarded endpoint integral.
  let J := fun q : ((Fin n → ℝ × ℝ) × Ω) × ℝ =>
    GreensCDRP.rhoK n s q.2 (s + T) x q.1.1 * H (q.2, q.1.2)
  have hJ : StronglyMeasurable J :=
    (measurable_rhoK_comp n measurable_const measurable_snd measurable_const
      measurable_const measurable_fst.fst).stronglyMeasurable.mul
      (hH.comp_measurable (measurable_snd.prodMk measurable_fst.snd))
  have hgraph : MeasurableSet {q : (Fin n → ℝ × ℝ) × Ω |
      Integrable (fun y => J (q, y)) ∧ R q = ∫ y, J (q, y)} :=
    (_root_.measurableSet_integrable (μ := (volume : Measure ℝ))
      (f := fun q y => J (q, y)) hJ).inter
      (measurableSet_eq_fun hR.measurable hJ.integral_prod_right'.measurable)
  have hG : ∀ᵐ q ∂(volume : Measure (Fin n → ℝ × ℝ)).prod P,
      Integrable (fun y => J (q, y)) ∧ R q = ∫ y, J (q, y) := by
    apply (Measure.ae_prod_iff_ae_ae hgraph).mpr
    apply Eventually.of_forall
    intro p
    have hval := GaussianAnalysis.integral_l2_coeFn volume P
      (fun y => GreensCDRP.rhoK n s y (s + T) x p • b y)
      (fun q : ℝ × Ω => GreensCDRP.rhoK n s q.1 (s + T) x p * H q)
      (hm.1 p)
      ((measurable_rhoK_comp n measurable_const measurable_fst measurable_const
        measurable_const measurable_const).stronglyMeasurable.mul hH)
      (fun y => by
        filter_upwards [Lp.coeFn_smul (GreensCDRP.rhoK n s y (s + T) x p) (b y), hrep y] with ω h1 h2
        simp only [h1, Pi.smul_apply, smul_eq_mul, h2])
    filter_upwards [hval, hsections p] with ω hv hr
    exact ⟨hv.1, hr.trans hv.2⟩
  -- Transfer the Jensen/Gamma estimate to the chosen scalar representative.
  refine ⟨K, hm.1, ?_, ?_, hKn, ?_⟩
  · have hKsections : ∀ᵐ p ∂(volume : Measure (Fin n → ℝ × ℝ)),
        (fun ω => K (p, ω)) =ᵐ[P] fun ω => R (p, ω) := Measure.ae_ae_of_ae_prod hK
    filter_upwards [hKsections] with p hp
    exact hp.trans (hsections p)
  · filter_upwards [hG, hK] with q hq hk
    exact ⟨hq.1, hk.trans hq.2⟩
  · have he : ENNReal.ofReal ‖K‖ ^ 2 ≤
        ENNReal.ofReal (4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n) := by
      rw [ofReal_norm, Lp.enorm_def, hKn]
      exact hm.2.2
    have hj : 0 ≤ initialChaosMajorant T n := (initialChaosMajorant_summable_provider T).2.1 n
    have hre := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n)] using hre
/-- Order zero is the random initial heat average `P_T b(x)` in [BI-6.1], rather than the constant one of the normalized point-to-point Green field. -/
theorem initialChaosKernel_zero_provider (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) (b : ℝ → ℝ) (r z : Fin 0 → ℝ) (hb : Integrable (fun y =>
    GreensCDRP.rhoK 0 s y (s + T) x (fun i => (r i, z i)) * b y) (volume : Measure ℝ)) : ∃ hheat : Integrable (fun y => GreensCDRP.heat T (x
    - y) * b y) (volume : Measure ℝ), initialChaosKernel 0 s T x b r z hb = initialHeatAverage T b x hheat :=
    by
  -- The empty product in rhoK leaves the single heat transition.
  have hkernel (y : ℝ) :
      GreensCDRP.rhoK 0 s y (s + T) x (fun i => (r i, z i)) =
        GreensCDRP.heat T (x - y) := by
    simp [GreensCDRP.rhoK, Fin.snoc]
  have hheat : Integrable (fun y => GreensCDRP.heat T (x - y) * b y)
      (volume : Measure ℝ) := by
    simpa only [hkernel] using hb
  refine ⟨hheat, ?_⟩
  unfold initialChaosKernel initialHeatAverage
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg (fun a => a * b y) (hkernel y))
/-- The kernels of [BI-6.1] vanish outside the strict chronological time region, including its boundary. At order zero the condition is vacuous. -/
theorem initialChaosKernel_eq_zero_of_not_chronological_provider (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) (b : ℝ → ℝ) (r z : Fin n →
    ℝ) (hr : r ∉ chronologicalTimeRegion n s (s + T)) (hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, z i)) * b
    y) (volume : Measure ℝ)) : initialChaosKernel n s T x b r z hb = 0 := by
  -- Positivity of rhoK forces precisely the strict chronological region.
  have hzero (y : ℝ) :
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, z i)) = 0 := by
    apply le_antisymm _ (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)
    apply le_of_not_gt
    intro hpos
    have htimes := (GreensCDRP.rhoK_pos_iff _ _ _ _ _ _).mp hpos
    exact hr ⟨htimes.2.1, htimes.2.2⟩
  unfold initialChaosKernel
  simp only [hzero, zero_mul, integral_zero]
/-- The initial-endpoint integral has exactly the first heat factor and the `n+1` subsequent transitions prescribed in [BI-6.1], at positive order. No symmetric-kernel factorial occurs. -/
theorem initialChaosKernel_succ_provider (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) (b : ℝ → ℝ) (r z : Fin (n + 1) → ℝ) (hr : r ∈
    chronologicalTimeRegion (n + 1) s (s + T)) (hb : Integrable (fun y => GreensCDRP.rhoK (n + 1) s y (s + T) x (fun i => (r i, z i)) * b y)
    (volume : Measure ℝ)) : ∃ hheat : Integrable (fun y => GreensCDRP.heat (r 0 - s) (z 0 - y) * b y) (volume : Measure ℝ),
    initialChaosKernel (n + 1) s T x b r z hb = initialHeatAverage ⟨r 0 - s, sub_pos.mpr (hr.2 0).1⟩ b (z 0) hheat * ∏ i : Fin (n + 1),
    GreensCDRP.heat (Fin.snoc (α := fun _ => ℝ) r (s + T) i.succ - r i)
            (Fin.snoc (α := fun _ => ℝ) z x i.succ - z i) := by
  -- Split the first heat transition from the chronological product.
  have hfactor (y : ℝ) :
      GreensCDRP.rhoK (n + 1) s y (s + T) x (fun i => (r i, z i)) =
        GreensCDRP.heat (r 0 - s) (z 0 - y) *
          ∏ i : Fin (n + 1),
            GreensCDRP.heat
              (Fin.snoc (α := fun _ => ℝ) r (s + T) i.succ - r i)
              (Fin.snoc (α := fun _ => ℝ) z x i.succ - z i) := by
    have hpair (i : Fin (n + 2)) :
        Fin.snoc (α := fun _ => ℝ × ℝ) (fun j => (r j, z j)) (s + T, x) i =
          (Fin.snoc (α := fun _ => ℝ) r (s + T) i, Fin.snoc (α := fun _ => ℝ) z x i) := by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]
      | cast i => simp only [Fin.snoc_castSucc]
    unfold GreensCDRP.rhoK
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_apply_zero, hpair]
  let c := ∏ i : Fin (n + 1),
    GreensCDRP.heat
      (Fin.snoc (α := fun _ => ℝ) r (s + T) i.succ - r i)
      (Fin.snoc (α := fun _ => ℝ) z x i.succ - z i)
  -- Strict chronology makes the remaining heat product strictly positive.
  have hc : 0 < c := by
    apply Finset.prod_pos
    intro i _
    apply GreensCDRP.HeatKernel.heat_pos
    apply sub_pos.mpr
    induction i using Fin.lastCases with
    | last => simpa only [Fin.succ_last, Fin.snoc_last] using (hr.2 (Fin.last n)).2
    | cast i =>
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using
        hr.1 i.castSucc_lt_succ
  have heq : (fun y =>
      GreensCDRP.rhoK (n + 1) s y (s + T) x (fun i => (r i, z i)) * b y) =
      fun y => (GreensCDRP.heat (r 0 - s) (z 0 - y) * b y) * c := by
    funext y
    rw [hfactor]
    dsimp [c]
    ring
  -- Divide by the nonzero product to recover integrability of the first factor.
  have hheat : Integrable (fun y => GreensCDRP.heat (r 0 - s) (z 0 - y) * b y)
      (volume : Measure ℝ) := by
    rw [heq] at hb
    exact (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp hb
  refine ⟨hheat, ?_⟩
  unfold initialChaosKernel initialHeatAverage
  rw [heq, integral_mul_const]
/-- Separating time and space preserves the joint kernel norm in [BI-6.1]. Thus the representatives above enter the accepted chronological multiple integral API on `Fin n → ℝ × ℝ`, with no factorial or order-zero exception. -/
theorem initial_kernel_chronological_transport_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P] (n : ℕ) (F :
    RandomInitialKernelL2 P n) : MemLp (fun q : Ω × (Fin n → ℝ × ℝ) => F ((q.1, fun i => (q.2 i).1), fun i => (q.2 i).2)) 2 (P.prod volume)
    ∧ eLpNorm (fun q : Ω × (Fin n → ℝ × ℝ) => F ((q.1, fun i => (q.2 i).1), fun i => (q.2 i).2)) 2 (P.prod volume) = ENNReal.ofReal ‖F‖ :=
    by
  -- Splitting each time-space coordinate preserves product Lebesgue measure.
  have hsplit := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hprod := (MeasurePreserving.id P).prod hsplit
  -- Reassociate the initial probability coordinate without changing the measure.
  have htransport := (measurePreserving_prodAssoc P
    (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))).symm.comp hprod
  have hmem := (Lp.memLp F).comp_measurePreserving htransport
  have hnorm := eLpNorm_comp_measurePreserving (p := 2) (Lp.memLp F).aestronglyMeasurable htransport
  exact ⟨hmem, hnorm.trans ((Lp.enorm_def F).symm.trans (ofReal_norm F).symm)⟩
/-- The coupled initial exponentials converge in `L²(P)` at each spatial point, and both second moments are bounded by `exp(2|y|)`; [BI-6.1]. The same Brownian path is used at every scale. -/
theorem initialProfile_mollification_L2_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P) (φ
    : GaussianAnalysis.RealMollifier) (y : ℝ) : MemLp (fun ω => initialProfile (S.B ω) 0 y) 2 P ∧ Integrable (fun ω => (initialProfile (S.B
    ω) 0 y) ^ 2) P ∧ (∫ ω, (initialProfile (S.B ω) 0 y) ^ 2 ∂P) ≤ Real.exp (2 * |y|) ∧ (∀ ε : {a : ℝ // 0 < a}, MemLp (fun ω =>
    mollifiedInitialProfile φ ε (S.B ω) y) 2 P ∧ Integrable (fun ω => (mollifiedInitialProfile φ ε (S.B ω) y) ^ 2) P ∧ (∫ ω,
    (mollifiedInitialProfile φ ε (S.B ω) y) ^ 2 ∂P) ≤ Real.exp (2 * |y|)) ∧ Tendsto (fun ε : {a : ℝ // 0 < a} => eLpNorm (fun ω =>
    mollifiedInitialProfile φ ε (S.B ω) y - initialProfile (S.B ω) 0 y) 2 P) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  -- Realize the coupled initial data in the same spatial Gaussian space.
  obtain ⟨ζ, hζ, _⟩ := GaussianAnalysis.exists_brownian_interval_linearIsometry_provider P S.B
    S.brownian.1 S.brownian.2.1 S.brownian.2.2
  let W := fun h => (ζ h : Ω → ℝ)
  have hW : GaussianAnalysis.IsIsonormalProcess P W := hζ.2.2.1
  let j := GaussianAnalysis.orientedIntervalTest y
  let E := gaussianExpL2 P W hW j
  let Eε := fun ε : {a : ℝ // 0 < a} => gaussianExpL2 P W hW (φ.intervalTest ε y)
  -- Identify both exponentials with the same spatial isonormal realization.
  have he : (E : Ω → ℝ) =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y := by
    filter_upwards [gaussianExpL2_coe P W hW j, hζ.2.1 y] with ω h1 h2
    simpa only [initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero, W, j, h2] using h1
  have heε (ε : {a : ℝ // 0 < a}) :
      (Eε ε : Ω → ℝ) =ᵐ[P] fun ω => mollifiedInitialProfile φ ε (S.B ω) y := by
    filter_upwards [gaussianExpL2_coe P W hW (φ.intervalTest ε y),
      (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε y).1] with ω h1 h2
    exact h1.trans (congrArg Real.exp h2.symm)
  have hmem : MemLp (fun ω => initialProfile (S.B ω) 0 y) 2 P :=
    (memLp_congr_ae he).mp (Lp.memLp E)
  have hmemε (ε : {a : ℝ // 0 < a}) :
      MemLp (fun ω => mollifiedInitialProfile φ ε (S.B ω) y) 2 P :=
    (memLp_congr_ae (heε ε)).mp (Lp.memLp (Eε ε))
  -- The Gaussian moment formula and contraction give the common exponential envelope.
  have hm := initialProfile_moment_provider P S 0 2 y (by norm_num)
  have hi : Integrable (fun ω => (initialProfile (S.B ω) 0 y) ^ 2) P :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hb : (∫ ω, (initialProfile (S.B ω) 0 y) ^ 2 ∂P) ≤ Real.exp (2 * |y|) := by
    simpa only [Real.rpow_two, abs_zero, mul_zero, zero_add,
      show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using hm.2.2
  have hbounds (ε : {a : ℝ // 0 < a}) :
      MemLp (fun ω => mollifiedInitialProfile φ ε (S.B ω) y) 2 P ∧
      Integrable (fun ω => (mollifiedInitialProfile φ ε (S.B ω) y) ^ 2) P ∧
      (∫ ω, (mollifiedInitialProfile φ ε (S.B ω) y) ^ 2 ∂P) ≤ Real.exp (2 * |y|) := by
    refine ⟨hmemε ε, (memLp_two_iff_integrable_sq (hmemε ε).aestronglyMeasurable).mp (hmemε ε), ?_⟩
    have hmε := (mollifiedHeight_exponential_moment_provider P S φ ε 2 y).2.2
    simpa only [mollifiedInitialProfile, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℝ) ^ 2 = 4 by norm_num, show ∀ a : ℝ, 4 * a / 2 = 2 * a by intro a; ring]
      using hmε
  -- Strong convergence of the spatial tests passes through the continuous Gaussian exponential.
  have ht : Tendsto Eε (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 E) :=
    ((continuous_gaussianExpL2 P W hW).tendsto j).comp (intervalTest_tendsto φ y)
  have hn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Eε E).mp ht
  refine ⟨hmem, hi, hb, hbounds, ?_⟩
  have hnorm (ε : {a : ℝ // 0 < a}) :
      eLpNorm (fun ω => mollifiedInitialProfile φ ε (S.B ω) y - initialProfile (S.B ω) 0 y) 2 P =
        eLpNorm ((Eε ε : Ω → ℝ) - (E : Ω → ℝ)) 2 P :=
    eLpNorm_congr_ae ((heε ε).sub he).symm
  simpa only [hnorm] using hn
/-- Dominated convergence of exponentially bounded initial data passes through each fixed chronological kernel; [BI-6.1]. -/
theorem rhoK_integral_tendsto {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {l : Filter I}
    [l.IsCountablyGenerated] (b : ℝ → E) (bs : I → ℝ → E) (hb : StronglyMeasurable b) (hbs : ∀ i, StronglyMeasurable (bs i)) (hbound : ∀ y,
    ‖b y‖ ≤ Real.exp |y|) (hbounds : ∀ i y, ‖bs i y‖ ≤ Real.exp |y|) (hlim : ∀ y, Tendsto (fun i => bs i y) l (𝓝 (b y))) (n : ℕ) (s t x :
    ℝ) (p : Fin n → ℝ × ℝ) : Integrable (fun y => GreensCDRP.rhoK n s y t x p • b y) ∧ (∀ i, Integrable (fun y => GreensCDRP.rhoK n s y t x
    p • bs i y)) ∧ Tendsto (fun i => ∫ y, GreensCDRP.rhoK n s y t x p • bs i y) l (𝓝 (∫ y, GreensCDRP.rhoK n s y t x p • b y)) := by
  have hi := rhoK_integrable b hb hbound n s t x p
  have his (i : I) := rhoK_integrable (bs i) (hbs i) (hbounds i) n s t x p
  refine ⟨hi, his, ?_⟩
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => GreensCDRP.rhoK n s y t x p * Real.exp y +
      GreensCDRP.rhoK n s y t x p * Real.exp (-y))
    (Eventually.of_forall fun i => (his i).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro i
    apply Eventually.of_forall
    intro y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)]
    have he : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_neg (lt_of_not_ge hy)]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    simpa only [mul_add] using mul_le_mul_of_nonneg_left ((hbounds i y).trans he)
      (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)
  · simpa only [one_mul, neg_one_mul, Pi.add_apply] using
      (rhoK_exp_integrable n s t x 1 p).fun_add (rhoK_exp_integrable n s t x (-1) p)
  · exact Eventually.of_forall fun y => tendsto_const_nhds.smul (hlim y)
/-- Dominated convergence in L² for a countably generated scale filter; [BI-6.1]. -/
theorem tendsto_eLpNorm_filter_dominated {A E I : Type*} [MeasurableSpace A] [NormedAddCommGroup E] {μ : Measure A} {l : Filter I}
    [l.IsCountablyGenerated] (f : I → A → E) (G : A → ℝ) (hm : ∀ i, AEStronglyMeasurable (f i) μ) (hG : MemLp G 2 μ) (hb : ∀ i, ∀ᵐ a ∂μ, ‖f
    i a‖ ≤ ‖G a‖) (hz : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 0)) : Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0) := by
  have ht : Tendsto (fun i => ∫⁻ a, ‖f i a‖ₑ ^ (2 : ℝ) ∂μ) l (𝓝 0) := by
    have hpoint : ∀ᵐ a ∂μ, Tendsto (fun i => ‖f i a‖ₑ ^ (2 : ℝ)) l (𝓝 0) := by
      filter_upwards [hz] with a ha
      simpa only [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        ha.enorm.ennrpow_const (2 : ℝ)
    simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence'
      (f := fun _ => 0) (fun a => ‖G a‖ₑ ^ (2 : ℝ))
      (Eventually.of_forall fun i => (hm i).enorm.pow_const 2)
      (Eventually.of_forall fun i => (hb i).mono fun a ha =>
        ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ha) (by norm_num))
      (by simpa only [ENNReal.toReal_ofNat] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hG).ne) hpoint
  have hroot := ht.ennrpow_const (1 / 2 : ℝ)
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top (hm _),
    ENNReal.toReal_ofNat, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hroot
/-- Kernel endpoint integration preserves exponentially dominated L² convergence; [BI-6.1]. -/
theorem kernel_integral_L2_tendsto {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {l : Filter I}
    [l.IsCountablyGenerated] (b : ℝ → E) (bs : I → ℝ → E) (hb : StronglyMeasurable b) (hbs : ∀ i, StronglyMeasurable (bs i)) (hbound : ∀ y,
    ‖b y‖ ≤ Real.exp |y|) (hbounds : ∀ i y, ‖bs i y‖ ≤ Real.exp |y|) (hlim : ∀ y, Tendsto (fun i => bs i y) l (𝓝 (b y))) (n : ℕ) (s : ℝ) (T
    : {a : ℝ // 0 < a}) (x : ℝ) : (∀ p : Fin n → ℝ × ℝ, Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x p • b y)) ∧ (∀ i (p : Fin n → ℝ
    × ℝ), Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x p • bs i y)) ∧ Tendsto (fun i => eLpNorm (fun p : Fin n → ℝ × ℝ => (∫ y,
    GreensCDRP.rhoK n s y (s + T) x p • bs i y) - (∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y)) 2 volume) l (𝓝 0) := by
  -- Jensen first controls each initial heat average, including the order-zero term.
  let Q := fun c (p : Fin n → ℝ × ℝ) => ∫ y, GreensCDRP.rhoK n s y (s + T) x p * Real.exp (c * y)
  let G := fun p : Fin n → ℝ × ℝ => Real.sqrt (Q 0 p * (Q 2 p + Q (-2) p))
  have hG : MemLp (fun p => 2 * G p) 2 volume := (rhoK_jensen_majorant n s T x).2.1.const_mul 2
  have hF := stronglyMeasurable_rhoK_integral b hb hbound n s (s + T) x
  have hFs (i : I) := stronglyMeasurable_rhoK_integral (bs i) (hbs i) (hbounds i) n s (s + T) x
  have hpoint (v : ℝ → E) (hv : StronglyMeasurable v) (hvb : ∀ y, ‖v y‖ ≤ Real.exp |y|)
      (p : Fin n → ℝ × ℝ) : ‖∫ y, GreensCDRP.rhoK n s y (s + T) x p • v y‖ ≤ G p :=
    Real.le_sqrt_of_sq_le ((rhoK_integral_jensen_bound v hv hvb n s T x p).2.2)
  refine ⟨hF.1, fun i => (hFs i).1, ?_⟩
  -- The integrated squared-transition/time-gap estimate supplies one L² majorant for all scales.
  apply tendsto_eLpNorm_filter_dominated _ (fun p => 2 * G p)
    (fun i => ((hFs i).2.sub hF.2).aestronglyMeasurable) hG
  · intro i
    apply Eventually.of_forall
    intro p
    have hn := (norm_sub_le _ _).trans (add_le_add (hpoint (bs i) (hbs i) (hbounds i) p) (hpoint b hb hbound p))
    change ‖(∫ y, GreensCDRP.rhoK n s y (s + T) x p • bs i y) -
      (∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y)‖ ≤ ‖2 * G p‖
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _)), two_mul]
    exact hn
  · apply Eventually.of_forall
    intro p
    -- Dominated convergence in the initial endpoint gives convergence of the first heat factor.
    have ht := (rhoK_integral_tendsto b bs hb hbs hbound hbounds hlim n s (s + T) x p).2.2
    simpa only [Pi.sub_apply, sub_self] using ht.sub
      (tendsto_const_nhds (x := ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y))
universe u
/-- Joint initial kernels have Gamma bounds and matched-scale L² limits; [BI-6.1]. -/
theorem exists_initial_chaos_kernels_provider (T : {a : ℝ // 0 < a}) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Setting P) (φ : GaussianAnalysis.RealMollifier) (s : ℝ), ∃ (K : (x : ℝ) → (n : ℕ) → RandomInitialKernelL2
    P n) (Kε : {a : ℝ // 0 < a} → (x : ℝ) → (n : ℕ) → RandomInitialKernelL2 P n), ∀ (x : ℝ) (n : ℕ), (∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ)
    ∂(P.prod volume).prod volume, ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x (fun i => (q.1.2 i, q.2 i)) * initialProfile
    (S.B q.1.1) 0 y) (volume : Measure ℝ), K x n q = initialChaosKernel n s T x (initialProfile (S.B q.1.1) 0) q.1.2 q.2 hb) ∧ (∀ ε : {a : ℝ
    // 0 < a}, ∀ᵐ q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ) ∂(P.prod volume).prod volume, ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s +
    T) x (fun i => (q.1.2 i, q.2 i)) * mollifiedInitialProfile φ ε (S.B q.1.1) y) (volume : Measure ℝ), Kε ε x n q = initialChaosKernel n s
    T x (mollifiedInitialProfile φ ε (S.B q.1.1)) q.1.2 q.2 hb) ∧ ‖K x n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant T n ∧ (∀ ε :
    {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 → ‖Kε ε x n‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant T n) ∧ Tendsto (fun ε : {a : ℝ // 0 < a}
    => Kε ε x n) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (K x n)) ∧ (∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 → ‖φ.convolveSpatialL2 (P.prod
    (volume : Measure (Fin n → ℝ))) n ε (Kε ε x n)‖ ^ 2 ≤ C * Real.exp (2 * |x|) * initialChaosMajorant T n) ∧ Tendsto (fun ε : {a : ℝ // 0
    < a} => φ.convolveSpatialL2 (P.prod (volume : Measure (Fin n → ℝ))) n ε (Kε ε x n)) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (K x n)) :=
    by
  classical
  refine ⟨4 * Real.exp (2 * T), by positivity, ?_⟩
  intro Ω _ P _ S φ s
  obtain ⟨ζ, hζ, _⟩ := GaussianAnalysis.exists_brownian_interval_linearIsometry_provider P S.B
    S.brownian.1 S.brownian.2.1 S.brownian.2.2
  let W := fun h => (ζ h : Ω → ℝ)
  have hW : GaussianAnalysis.IsIsonormalProcess P W := hζ.2.2.1
  let b := fun y => gaussianExpL2 P W hW (GaussianAnalysis.orientedIntervalTest y)
  let bs := fun (ε : {a : ℝ // 0 < a}) y => gaussianExpL2 P W hW (φ.intervalTest ε y)
  have hb : Continuous b := (continuous_gaussianExpL2 P W hW).comp GaussianAnalysis.continuous_orientedIntervalTest
  have hbs (ε : {a : ℝ // 0 < a}) : Continuous (bs ε) :=
    (continuous_gaussianExpL2 P W hW).comp (φ.intervalTest_properties_provider ε).1.continuous
  have hlim (y : ℝ) : Tendsto (fun ε => bs ε y)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (b y)) :=
    ((continuous_gaussianExpL2 P W hW).tendsto _).comp (intervalTest_tendsto φ y)
  have hboundε (ε : {a : ℝ // 0 < a}) (y : ℝ) : ‖bs ε y‖ ≤ Real.exp |y| := by
    rw [gaussianExpL2_norm]
    exact Real.exp_le_exp.mpr ((φ.intervalTest_properties_provider ε).2.2.1 y)
  have : NeBot (comap (Subtype.val : {a : ℝ // 0 < a} → ℝ) (𝓝[>] (0 : ℝ))) :=
    (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem (by
      filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with r hr
      exact ⟨⟨r, hr⟩, rfl⟩)
  have hbound (y : ℝ) : ‖b y‖ ≤ Real.exp |y| :=
    le_of_tendsto' (hlim y).norm (fun ε => hboundε ε y)
  -- Choose a measurable Brownian version before constructing joint kernel representatives.
  have hBm := S.brownian.aemeasurable_and_zero_provider.1
  let B := hBm.mk S.B
  have hB : Measurable B := hBm.measurable_mk
  have hBeq : S.B =ᵐ[P] B := hBm.ae_eq_mk
  let H := fun q : ℝ × Ω => initialProfile (B q.2) 0 q.1
  let Hs := fun (ε : {a : ℝ // 0 < a}) (q : ℝ × Ω) => mollifiedInitialProfile φ ε (B q.2) q.1
  have hH : StronglyMeasurable H := by
    change StronglyMeasurable (fun q : ℝ × Ω => Real.exp (B q.2 q.1 + 0 * q.1))
    exact ((continuous_eval.measurable.comp ((hB.comp measurable_snd).prodMk measurable_fst)).add
      (measurable_const.mul measurable_fst)).exp.stronglyMeasurable
  have hHs (ε : {a : ℝ // 0 < a}) : StronglyMeasurable (Hs ε) :=
    (((mollifiedHeight_joint_measurable φ ε).comp
      ((hB.comp measurable_snd).prodMk measurable_fst)).exp).stronglyMeasurable
  have hrep (y : ℝ) : (b y : Ω → ℝ) =ᵐ[P] fun ω => H (y, ω) := by
    filter_upwards [gaussianExpL2_coe P W hW (GaussianAnalysis.orientedIntervalTest y),
      hζ.2.1 y, hBeq] with ω h1 h2 h3
    simpa only [H, initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero, W, h2, h3] using h1
  have hreps (ε : {a : ℝ // 0 < a}) (y : ℝ) : (bs ε y : Ω → ℝ) =ᵐ[P] fun ω => Hs ε (y, ω) := by
    filter_upwards [gaussianExpL2_coe P W hW (φ.intervalTest ε y),
      (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε y).1, hBeq] with ω h1 h2 h3
    exact h1.trans (congrArg Real.exp (h2.symm.trans (congrArg (fun C => mollifiedHeight φ ε C y) h3)))
  -- Integrate the initial endpoint in L²(P), then choose jointly measurable scalar representatives.
  choose R hR using fun x n => exists_joint_l2_kernel_representative P b hb.stronglyMeasurable hbound H hH hrep n s T x
  choose Rs hRs using fun ε x n => exists_joint_l2_kernel_representative P (bs ε) (hbs ε).stronglyMeasurable
    (hboundε ε) (Hs ε) (hHs ε) (hreps ε) n s T x
  let F := fun x n (p : Fin n → ℝ × ℝ) => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • b y
  let Fs := fun ε x n (p : Fin n → ℝ × ℝ) => ∫ y, GreensCDRP.rhoK n s y (s + T) x p • bs ε y
  -- Jensen domination passes fixed-order convergence through the joint representative isometry.
  have hconv (x : ℝ) (n : ℕ) : Tendsto (fun ε => Rs ε x n)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (R x n)) := by
    have ht := (kernel_integral_L2_tendsto b bs hb.stronglyMeasurable
      (fun ε => (hbs ε).stronglyMeasurable) hbound hboundε hlim n s T x).2.2
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun ε => Rs ε x n) (R x n)).mpr
    have hn (ε : {a : ℝ // 0 < a}) :
        eLpNorm ((Rs ε x n : (Fin n → ℝ × ℝ) × Ω → ℝ) - (R x n : (Fin n → ℝ × ℝ) × Ω → ℝ))
          2 (volume.prod P) = eLpNorm (fun p => Fs ε x n p - F x n p) 2 volume := by
      apply GaussianAnalysis.eLpNorm_joint_l2_representative volume P
        (fun p => Fs ε x n p - F x n p)
        (((stronglyMeasurable_rhoK_integral (bs ε) (hbs ε).stronglyMeasurable
          (hboundε ε) n s (s + T) x).2.sub
          (stronglyMeasurable_rhoK_integral b hb.stronglyMeasurable hbound n s (s + T) x).2).aestronglyMeasurable)
        _ ((Lp.stronglyMeasurable (Rs ε x n)).sub (Lp.stronglyMeasurable (R x n)))
      filter_upwards [(hRs ε x n).2.1, (hR x n).2.1] with p hpε hp
      filter_upwards [hpε, hp, Lp.coeFn_sub (Fs ε x n p) (F x n p)] with ω h1 h2 h3
      simpa only [Pi.sub_apply, h1, h2] using h3.symm
    simpa only [hn] using ht
  -- Separate time and space by measure-preserving coordinate maps; no factorial enters.
  have he (n : ℕ) : MeasurePreserving
      (fun q : (Ω × (Fin n → ℝ)) × (Fin n → ℝ) =>
        ((fun i => (q.1.2 i, q.2 i)), q.1.1))
      ((P.prod volume).prod volume) ((volume : Measure (Fin n → ℝ × ℝ)).prod P) := by
    have hs := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    exact (Measure.measurePreserving_swap (μ := P) (ν := volume)).comp
      (((MeasurePreserving.id P).prod hs.symm).comp (measurePreserving_prodAssoc P volume volume))
  let L (n : ℕ) : Lp ℝ 2 ((volume : Measure (Fin n → ℝ × ℝ)).prod P) →ₗᵢ[ℝ] RandomInitialKernelL2 P n :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (he n)
  refine ⟨fun x n => L n (R x n), fun ε x n => L n (Rs ε x n), ?_⟩
  intro x n
  obtain ⟨_, _, hRaw, _, hKernelBound⟩ := hR x n
  choose _ _ hRawε _ hKernelBoundε using fun ε => hRs ε x n
  have hraw : ∀ᵐ q ∂(volume : Measure (Fin n → ℝ × ℝ)).prod P,
      ∃ hi : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x q.1 * initialProfile (S.B q.2) 0 y),
        R x n q = ∫ y, GreensCDRP.rhoK n s y (s + T) x q.1 * initialProfile (S.B q.2) 0 y := by
    filter_upwards [hRaw, Measure.quasiMeasurePreserving_snd.ae hBeq] with q hq hqB
    simpa only [H, ← hqB] using hq
  have hraws (ε : {a : ℝ // 0 < a}) : ∀ᵐ q ∂(volume : Measure (Fin n → ℝ × ℝ)).prod P,
      ∃ hi : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x q.1 * mollifiedInitialProfile φ ε (S.B q.2) y),
        Rs ε x n q = ∫ y, GreensCDRP.rhoK n s y (s + T) x q.1 * mollifiedInitialProfile φ ε (S.B q.2) y := by
    filter_upwards [hRawε ε, Measure.quasiMeasurePreserving_snd.ae hBeq] with q hq hqB
    simpa only [Hs, ← hqB] using hq
  have hn : ‖L n (R x n)‖ ^ 2 ≤ 4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n := by
    rw [(L n).norm_map]
    exact hKernelBound
  have hns (ε : {a : ℝ // 0 < a}) : ‖L n (Rs ε x n)‖ ^ 2 ≤
      4 * Real.exp (2 * T) * Real.exp (2 * |x|) * initialChaosMajorant T n := by
    rw [(L n).norm_map]
    exact hKernelBoundε ε
  have ht : Tendsto (fun ε => L n (Rs ε x n))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (L n (R x n))) :=
    (L n).continuous.continuousAt.tendsto.comp (hconv x n)
  -- Spatial convolution is a contraction, and its approximate identity preserves the varying-kernel limit.
  refine ⟨?_, ?_, hn, fun ε _ => hns ε, ht, ?_, ?_⟩
  · filter_upwards [(he n).quasiMeasurePreserving.ae hraw,
      Lp.coeFn_compMeasurePreserving (R x n) (he n)] with q hq hk
    exact ⟨hq.choose, hk.trans hq.choose_spec⟩
  · intro ε
    filter_upwards [(he n).quasiMeasurePreserving.ae (hraws ε),
      Lp.coeFn_compMeasurePreserving (Rs ε x n) (he n)] with q hq hk
    exact ⟨hq.choose, hk.trans hq.choose_spec⟩
  · intro ε _
    exact (pow_le_pow_left₀ (norm_nonneg _) ((φ.convolveSpatialL2_linear_contraction_provider
      (P.prod volume) n ε).2.2 _) 2).trans (hns ε)
  · exact φ.convolveSpatialL2_tendsto_of_tendsto_provider (P.prod volume) n _ _ ht
end KPZInvariance
