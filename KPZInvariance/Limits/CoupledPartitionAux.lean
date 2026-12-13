module

public import KPZInvariance.Chaos.GreenIdentification
public import PathLaws.StochasticIntegral.L2Aux
public import GreensCDRP.External.Provider.MultipleWienerIntegralExists
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

universe u v

namespace KPZInvariance

/-- The square roots of the integrated initial-data gamma majorant are summable;
[BI-6.1]. This gives a common summable envelope for the chaos series. -/
theorem summable_sqrt_initialChaosMajorant (T : {a : ℝ // 0 < a}) :
    Summable (fun n => Real.sqrt (initialChaosMajorant T n)) := by
  -- The square-root ratio tends to zero separately in each parity.
  have hp (j : ℕ) : Summable (fun k : ℕ => Real.sqrt (initialChaosMajorant T (2 * k + j))) := by
    apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
      (Filter.Eventually.of_forall fun k => (Real.sqrt_pos.mpr (initialChaosMajorant_pos T _)).ne')
    have hr (k : ℕ) :
        ‖Real.sqrt (initialChaosMajorant T (2 * (k + 1) + j))‖ /
          ‖Real.sqrt (initialChaosMajorant T (2 * k + j))‖ =
        Real.sqrt (T / 4 / ((k : ℝ) + (1 + (j : ℝ) / 2))) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_div (initialChaosMajorant_pos T _).le]
      rw [show 2 * (k + 1) + j = (2 * k + j) + 2 by omega, initialChaosMajorant_add_two]
      have hd : 1 + ((2 * k + j : ℕ) : ℝ) / 2 = (k : ℝ) + (1 + (j : ℝ) / 2) := by
        push_cast
        ring
      rw [hd, mul_div_cancel_left₀ _ (initialChaosMajorant_pos T _).ne']
    simp_rw [hr]
    simpa only [Real.sqrt_zero] using
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 + (j : ℝ) / 2)
          tendsto_natCast_atTop_atTop) :
        Tendsto (fun k : ℕ => T / 4 / ((k : ℝ) + (1 + (j : ℝ) / 2))) atTop (𝓝 0)).sqrt
  exact Summable.even_add_odd (by simpa only [Nat.add_zero] using hp 0) (hp 1)

/-- A common summable norm envelope bounds any sum of chaos terms; [BI-6.1]. -/
theorem norm_hasSum_le_initialChaosMajorant {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    (T : {a : ℝ // 0 < a}) (a : ℝ) (ha : 0 ≤ a)
    {Q : ℕ → E} {V : E} (hQ : HasSum Q V)
    (hb : ∀ n, ‖Q n‖ ^ 2 ≤ a * initialChaosMajorant T n) :
    ‖V‖ ≤ Real.sqrt a * ∑' n, Real.sqrt (initialChaosMajorant T n) := by
  have hn (n : ℕ) : ‖Q n‖ ≤ Real.sqrt a * Real.sqrt (initialChaosMajorant T n) := by
    rw [← Real.sqrt_mul ha]
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha ((initialChaosMajorant_summable_provider T).2.1 n))).mpr (hb n)
  have hs := (summable_sqrt_initialChaosMajorant T).mul_left (Real.sqrt a)
  have hnorm : Summable (fun n => ‖Q n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hn
  rw [← hQ.tsum_eq]
  calc
    ‖∑' n, Q n‖ ≤ ∑' n, ‖Q n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, Real.sqrt a * Real.sqrt (initialChaosMajorant T n) :=
      hnorm.tsum_le_tsum hn hs
    _ = _ := tsum_mul_left

/-- Fixed-order convergence and the common gamma envelope imply convergence
of the full chaos sums; [BI-6.1]. -/
theorem tendsto_hasSum_initialChaosMajorant {E A : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {l : Filter A}
    (T : {a : ℝ // 0 < a}) (a : ℝ) (ha : 0 ≤ a)
    {Q : A → ℕ → E} {R : ℕ → E} {V : A → E} {U : E}
    (hQ : ∀ z, HasSum (Q z) (V z)) (hR : HasSum R U)
    (hc : ∀ n, Tendsto (fun z => Q z n) l (𝓝 (R n)))
    (hb : ∀ᶠ z in l, ∀ n, ‖Q z n‖ ^ 2 ≤ a * initialChaosMajorant T n) :
    Tendsto V l (𝓝 U) := by
  have hbound : ∀ᶠ z in l, ∀ n,
      ‖Q z n‖ ≤ Real.sqrt a * Real.sqrt (initialChaosMajorant T n) := by
    filter_upwards [hb] with z hz n
    rw [← Real.sqrt_mul ha]
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha ((initialChaosMajorant_summable_provider T).2.1 n))).mpr (hz n)
  have ht := tendsto_tsum_of_dominated_convergence
    ((summable_sqrt_initialChaosMajorant T).mul_left (Real.sqrt a)) hc hbound
  simpa only [(hQ _).tsum_eq, hR.tsum_eq] using ht

/-- Sectionwise equality after separating time and space determines a joint
kernel; [BI-6.1]. -/
theorem jointKernel_ext {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (n : ℕ)
    {F G : RandomInitialKernelL2 P n}
    (h : ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      F ((ω, fun i => (z i).1), fun i => (z i).2) =
      G ((ω, fun i => (z i).1), fun i => (z i).2)) : F = G := by
  let e : (Ω × (Fin n → ℝ × ℝ)) → ((Ω × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    fun q => ((q.1, fun i => (q.2 i).1), fun i => (q.2 i).2)
  have he : MeasurePreserving e (P.prod volume) ((P.prod volume).prod volume) :=
    (measurePreserving_prodAssoc P (volume : Measure (Fin n → ℝ))
      (volume : Measure (Fin n → ℝ))).symm.comp
      ((MeasurePreserving.id P).prod (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)))
  apply (Lp.compMeasurePreservingₗᵢ ℝ _ he).injective
  apply Lp.ext
  have hh : ∀ᵐ q ∂P.prod (volume : Measure (Fin n → ℝ × ℝ)), F (e q) = G (e q) :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((Lp.stronglyMeasurable F).measurable.comp he.measurable)
        ((Lp.stronglyMeasurable G).measurable.comp he.measurable))).mpr h
  filter_upwards [Lp.coeFn_compMeasurePreserving F he,
    Lp.coeFn_compMeasurePreserving G he, hh] with q hF hG hq
  exact hF.trans (hq.trans hG.symm)

/-- The uncurrying isometry identifies kernels from their literal sections;
[BI-6.1]. -/
theorem initialKernel_uncurry_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (n : ℕ)
    (E : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P ≃ₗᵢ[ℝ]
      RandomInitialKernelL2 P n)
    (hE : ∀ F, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      E F ((ω, fun i => (z i).1), fun i => (z i).2) = F ω z)
    (F : Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
    (G : RandomInitialKernelL2 P n)
    (h : ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      F ω z = G ((ω, fun i => (z i).1), fun i => (z i).2)) : E F = G := by
  apply jointKernel_ext P n
  filter_upwards [hE F, h] with ω hω hh
  filter_upwards [hω, hh] with z hz hh
  exact hz.trans hh

/-- Almost everywhere joint kernel facts hold in almost every initial and
noise section; [BI-6.1]. -/
theorem jointKernel_ae_sections {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (n : ℕ)
      {p : ((Ω × (Fin n → ℝ)) × (Fin n → ℝ)) → Prop}
      (hp : ∀ᵐ q ∂(P.prod volume).prod volume, p q) :
      ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        p ((ω, fun i => (z i).1), fun i => (z i).2) := by
    have he : MeasurePreserving
        (fun q : Ω × (Fin n → ℝ × ℝ) => ((q.1, fun i => (q.2 i).1), fun i => (q.2 i).2))
        (P.prod volume) ((P.prod volume).prod volume) :=
      (measurePreserving_prodAssoc P (volume : Measure (Fin n → ℝ))
        (volume : Measure (Fin n → ℝ))).symm.comp
        ((MeasurePreserving.id P).prod (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)))
    exact Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae hp)

/-- Convergence of expected squared errors yields an almost surely convergent
subsequence; the subsequence step in [BI-6.1]. -/
theorem exists_subseq_ae_of_integral_sq_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (herrors : (∀ n, Integrable (fun ω => (f n ω - g ω) ^ 2) P) ∧
      Tendsto (fun n => ∫ ω, (f n ω - g ω) ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => f (k n) ω) atTop (𝓝 (g ω)) := by
  let F (n : ℕ) := (hf n).toLp (f n)
  let G := hg.toLp g
  have hnorm (n : ℕ) : ‖F n - G‖ ^ 2 = ∫ ω, (f n ω - g ω) ^ 2 ∂P := by
    rw [← (PathLaws.integral_sq_eq_norm_sq (F n - G)).2]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_sub (F n) G]
      with ω hf hg hs
    rw [hs, Pi.sub_apply, hf, hg]
  have hlim : Tendsto F atTop (𝓝 G) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh : Tendsto (fun n => ‖F n - G‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hnorm] using herrors.2
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt
  have hm := tendstoInMeasure_of_tendsto_Lp hlim
  have hm' : TendstoInMeasure P f atTop g :=
    hm.congr (fun n => (hf n).coeFn_toLp) hg.coeFn_toLp
  exact hm'.exists_seq_tendsto_ae

/-- Fatou transfers a uniform integral bound to a nonnegative almost sure
limit; [BI-6.1]. -/
theorem integrable_nonneg_limit_of_uniform_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n, Integrable (f n) P)
    (hfn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ f n ω) (hg : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hb : ∀ n, (∫ ω, f n ω ∂P) ≤ C)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ (∫ ω, g ω ∂P) ≤ C := by
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hf n).aestronglyMeasurable) ht
  have he (n : ℕ) : eLpNorm (f n) 1 P = ENNReal.ofReal (∫ ω, f n ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hf n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hf n)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hfn n] with ω hω
    exact Real.norm_of_nonneg hω
  -- The L¹ form of Fatou bounds the limit's norm before asserting integrability.
  have hbound : eLpNorm g 1 P ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall fun n => (he n).trans_le (ENNReal.ofReal_le_ofReal (hb n)))
      (fun n => (hf n).aestronglyMeasurable) hgm ht
  have hi : Integrable g P := (memLp_one_iff_integrable).mp
    (show MemLp g 1 P from hbound.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  have he' : eLpNorm g 1 P = ENNReal.ofReal (∫ ω, g ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm hgm,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    congr 1
    apply integral_congr_ae
    filter_upwards [hg] with ω hω
    exact Real.norm_of_nonneg hω
  rw [he'] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hbound

end KPZInvariance

end
