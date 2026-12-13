module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.Analysis.MomentChaosTail
public import GreensCDRP.WalshChaos.ChaosMild
public import GreensCDRP.WalshChaos.ChaosSumConventions
public import GreensCDRP.WalshChaos.ChaosSumScaling
public import GreensCDRP.WalshChaos.MultipleIntegralSucc
public import GreensCDRP.Walsh.MomentInequality
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Finite-sum preparation for the mild-integrand tail (`lem:mombd`) -/

@[expose] public section

namespace GreensCDRP.MomentMildTail

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- An equality of integrands passes to almost every time-space section (`eq:SHEchaos`, `lem:mombd`). -/
theorem ae_section_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {f g : Ω × (ℝ × ℝ) → ℝ} (h : f =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] g) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), (fun ω => f (ω, q)) =ᵐ[P] fun ω => g (ω, q) := by
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := P)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with q hq
  exact hq


/-- Finite sums of L² classes agree with the sums of their representatives (`eq:SHEchaos`, `lem:mombd`). -/
theorem coeFn_sum_range_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℕ → ℝ) (Z : ℕ → Lp ℝ 2 μ) (N : ℕ) :
    ((∑ m ∈ Finset.range N, c m • Z m : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun a => ∑ m ∈ Finset.range N, c m * (Z m : α → ℝ) a := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact Lp.coeFn_zero ℝ 2 μ
  | succ N ih =>
    filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range N, c m • Z m) (c N • Z N),
      Lp.coeFn_smul (c N) (Z N), ih] with a h1 h2 h3
    rw [Finset.sum_range_succ, h1, Pi.add_apply, h2, h3, Finset.sum_range_succ, Pi.smul_apply,
      smul_eq_mul]


private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ m ∈ Finset.range n, f (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]


private lemma rhoK_eq_zero_of_le (k : ℕ) (s y r z : ℝ) (p : Fin k → ℝ × ℝ) (h : r ≤ s) :
    rhoK k s y r z p = 0 :=
  le_antisymm (not_lt.1 fun hpos => absurd ((rhoK_pos_iff k s y r z p).1 hpos).1 (not_lt.2 h))
    (rhoK_nonneg k s y r z p)


/-- The successor kernel vanishes off the chronological region (`eq:SHEchaos`, `lem:mombd`). -/
theorem rhoK_succ_eq_zero (k : ℕ) (s y t x : ℝ) (p : Fin (k + 1) → ℝ × ℝ)
    (h : ¬ (s < (p 0).1 ∧ StrictMono fun i => (p i).1)) : rhoK (k + 1) s y t x p = 0 := by
  refine le_antisymm (not_lt.1 fun hpos => h ?_) (rhoK_nonneg _ s y t x p)
  obtain ⟨-, hmono, hmem⟩ := (rhoK_pos_iff _ s y t x p).1 hpos
  exact ⟨(hmem 0).1, hmono⟩


/-- The order-zero kernel is the heat kernel (`eq:SHEchaos`, `lem:mombd`). -/
theorem rhoK_zero_apply (s y r z : ℝ) (p : Fin 0 → ℝ × ℝ) :
    rhoK 0 s y r z p = heat (r - s) (z - y) := by
  delta rhoK
  simp [Fin.snoc]


/-- The last heat factor restricts a chaos section to the open time interval (`eq:SHEchaos`, `lem:mombd`). -/
theorem heat_mul_rhoK_eq_indicator (k : ℕ) (s y t x r z : ℝ) (p : Fin k → ℝ × ℝ) :
    heat (t - r) (x - z) * rhoK k s y r z p =
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) r * heat (t - r) (x - z) *
        rhoK k s y r z p := by
  by_cases hr : r ∈ Set.Ioo s t
  · rw [Set.indicator_of_mem hr, one_mul]
  · rw [Set.indicator_of_notMem hr, zero_mul, zero_mul]
    rcases le_or_gt r s with hrs | hrs
    · rw [rhoK_eq_zero_of_le k s y r z p hrs, mul_zero]
    · have htr : t ≤ r := not_lt.1 fun hrt => hr ⟨hrs, hrt⟩
      rw [HeatKernel.heat_eq_zero_of_nonpos (sub_nonpos.2 htr) _, zero_mul]


private lemma bridge_kernel (s y t x : ℝ) (q : ℝ × ℝ) :
    rhoK 1 s y t x (fun _ => q) / heat (t - s) (x - y) =
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
        (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
          heat (t - s) (x - y)) := by
  have he : (fun _ : Fin 1 => q) = Fin.snoc (α := fun _ => ℝ × ℝ)
      (fun i : Fin 0 => i.elim0) q := by
    funext i
    exact Fin.lastCases rfl (fun j => j.elim0) i
  rw [he]
  have hr := rhoK_succ_snoc 0 s y t x q.1 q.2 (fun i => i.elim0)
  rw [Prod.mk.eta] at hr
  rw [hr, rhoK_zero_apply]
  have hm := heat_mul_rhoK_eq_indicator 0 s y t x q.1 q.2 (fun i => i.elim0)
  rw [rhoK_zero_apply] at hm
  calc _ = ((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
        heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y)) /
          heat (t - s) (x - y) := congrArg (fun v => v / heat (t - s) (x - y)) hm
    _ = _ := by ring

/-- The normalized bridge kernel has the first chaos squared norm (`eq:SHEchaos`, `lem:mombd`). -/
theorem bridge_integral (s y t x : ℝ) (hst : s < t) :
    (∫⁻ q : ℝ × ℝ, ENNReal.ofReal
      (((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
        (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
          heat (t - s) (x - y))) ^ 2)) =
      ENNReal.ofReal ((Real.sqrt Real.pi /
        ((2 : ℝ) ^ (1 : ℕ) * Real.Gamma (((1 : ℝ) + 1) / 2))) * Real.sqrt (t - s)) := by
  have he : MeasurePreserving (fun q : ℝ × ℝ => fun _ : Fin 1 => q)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (Fin 1 → ℝ × ℝ)) :=
    MeasurePreserving.symm (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ))
      (volume_preserving_funUnique (Fin 1) (ℝ × ℝ))
  have hi := he.lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)).symm.measurableEmbedding
    (fun q => ENNReal.ofReal ((rhoK 1 s y t x q / heat (t - s) (x - y)) ^ 2))
  simp_rw [bridge_kernel] at hi
  rw [hi, (memLp_and_lintegral_normalized_rhoK_sq 1 s y t x hst).2]
  congr 2 <;> norm_num [Real.sqrt_eq_rpow]

/-- The normalized chaos sections assemble into a mild integrand (`eq:SHEchaos`, `lem:mombd`). -/
theorem normalized_mild_exists {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ)
    (G : (r : ℝ) → s ≤ r → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k)) (y β : ℝ)
    (V : ℝ → ℝ → Lp ℝ 2 P)
    (hV : ∀ r z, s < r → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y r z q / heat (r - s) (z - y)) (V r z))
    (t x : ℝ) (hst : s < t) (Φ0 : walshDomain P s G)
    (hΦ0 : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((Φ0 : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) =ᵐ[P]
        fun _ => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
          (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
            heat (t - s) (x - y))) :
    ∃ X : walshDomain P s G,
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) =ᵐ[P]
          fun ω => ((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
              heat (t - s) (x - y))) * (1 + V q.1 q.2 ω)) ∧ β • J X = V t x := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hh : heat (t - s) (x - y) ≠ 0 := (HeatKernel.heat_pos (sub_pos.mpr hst) _).ne'
  let B : ℝ × ℝ → ℝ := fun q =>
    (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
      (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
        heat (t - s) (x - y))
  change ∃ X : walshDomain P s G,
    (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q)) =ᵐ[P]
        fun ω => B q * (1 + V q.1 q.2 ω)) ∧ β • J X = V t x
  by_cases hβ : β = 0
  · have hVz : ∀ r z, s < r → V r z = 0 := by
      intro r z hr
      exact chaosSeriesSum_eq_zero_of_beta_eq_zero P I _ (V r z) (hβ ▸ hV r z hr)
    refine ⟨Φ0, ?_, ?_⟩
    · filter_upwards [hΦ0] with q hq
      by_cases hr : s < q.1
      · have hv : (V q.1 q.2 : Ω → ℝ) =ᵐ[P] 0 := by
          rw [hVz q.1 q.2 hr]
          exact Lp.coeFn_zero ℝ 2 P
        filter_upwards [hq, hv] with ω h1 h4
        rw [h1, h4]
        simp only [B, Pi.zero_apply, add_zero, mul_one]
      · have hB : B q = 0 := by
          dsimp only [B]
          rw [Set.indicator_of_notMem (fun h => hr h.1), zero_mul]
        filter_upwards [hq] with ω h1
        rw [h1]
        change B q = B q * (1 + V q.1 q.2 ω)
        rw [hB, zero_mul]
    · rw [hβ, zero_smul, hVz t x hst]
  · have hU : ∀ r z, s < r → HasChaosSeriesSum P I β
        (fun k q => rhoK k s y r z q) (heat (r - s) (z - y) • V r z) := by
      intro r z hr
      have hd : heat (r - s) (z - y) ≠ 0 := (HeatKernel.heat_pos (sub_pos.mpr hr) _).ne'
      convert hasChaosSeriesSum_const_mul P I β (heat (r - s) (z - y)) _
        (V r z) (hV r z hr) using 1
      funext k u
      field_simp [hd]
    obtain ⟨U, hUsec, hUJ⟩ := exists_walshDomain_chaos_mild P W s G hG J hJ I hI y β hβ
      (fun r z => heat (r - s) (z - y) • V r z) hU t x hst
    let X : walshDomain P s G := (heat (t - s) (x - y))⁻¹ • U
    have hXs := ae_section_of_ae_eq P (Lp.coeFn_smul (heat (t - s) (x - y))⁻¹
      (U : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
    refine ⟨X, ?_, ?_⟩
    · filter_upwards [hUsec, hXs] with q h1 h2
      filter_upwards [h1, h2, Lp.coeFn_smul (heat (q.1 - s) (q.2 - y)) (V q.1 q.2)]
        with ω h3 h4 h5
      dsimp only [X]
      simp only [Submodule.coe_smul]
      rw [h4, Pi.smul_apply, smul_eq_mul, h3, h5, Pi.smul_apply, smul_eq_mul]
      dsimp only [B]
      ring
    · have hj : J U = β⁻¹ • (heat (t - s) (x - y) • V t x) :=
        Lp.ext (hUJ.trans (Lp.coeFn_smul β⁻¹ _).symm)
      dsimp only [X]
      rw [map_smul, hj, smul_smul, smul_smul, smul_smul]
      rw [show β * (heat (t - s) (x - y))⁻¹ * β⁻¹ * heat (t - s) (x - y) = 1 by field_simp [hh, hβ], one_smul]

/-- Each finite chaos section has the normalized Lᵖ tail bound (`eq:SHEchaos`, `lem:mombd`). -/
theorem normalized_section_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (p s y t x β T : ℝ) (hp : 2 ≤ p) (hT : t - s ≤ T)
    (q : ℝ × ℝ) (V : Lp ℝ 2 P)
    (hV : s < q.1 → HasChaosSeriesSum P I β
      (fun k u => rhoK k s y q.1 q.2 u / heat (q.1 - s) (q.2 - y)) V)
    (one : Lp ℝ 2 P) (hone : (one : Ω → ℝ) =ᵐ[P] fun _ => (1 : ℝ))
    (F : (j : ℕ) → Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)))
    (f : ℕ → Ω → ℝ) (hFI : ∀ j, f j =ᵐ[P] (I j (F j) : Ω → ℝ))
    (hFc : ∀ j, (F j : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume] fun u =>
      (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 * heat (t - q.1) (x - q.2) *
        rhoK j s y q.1 q.2 u / heat (t - s) (x - y))
    (hF0 : I 0 (F 0) = ((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
      (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
        heat (t - s) (x - y))) • one)
    (N : ℕ) (A : Ω → ℝ)
    (hA : A =ᵐ[P] fun ω => ((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
      (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
        heat (t - s) (x - y))) * (1 + V ω) -
          ∑ j ∈ Finset.range (N + 1), β ^ j * f j ω) :
    let a : ℕ → ℝ := fun k => Real.sqrt Real.pi /
      ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))
    let c : ℝ := (p - 1) *
      (eLpNorm (fun z : ℝ => z) (ENNReal.ofReal p) (gaussianReal 0 1)).toReal ^ 2
    let l : ℝ := Real.sqrt c * |β| * T ^ (1 / 4 : ℝ)
    eLpNorm A (ENNReal.ofReal p) P ≤ ENNReal.ofReal
      (|((Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
        (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
          heat (t - s) (x - y)))| *
        (∑' k : ℕ, Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1))) := by
  intro a c l
  let B : ℝ × ℝ → ℝ := fun v =>
    (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) v.1 *
      (heat (t - v.1) (x - v.2) * heat (v.1 - s) (v.2 - y) /
        heat (t - s) (x - y))
  let H : ℝ := ∑' k : ℕ, Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)
  change eLpNorm A (ENNReal.ofReal p) P ≤ ENNReal.ofReal (|B q| * H)
  change A =ᵐ[P] (fun ω => B q * (1 + V ω) -
    ∑ j ∈ Finset.range (N + 1), β ^ j * f j ω) at hA
  change I 0 (F 0) = B q • one at hF0
  have hsum : Summable (fun k : ℕ => Real.sqrt (a k) * l ^ k) := by
    simpa only [pow_zero, one_mul] using summable_sqrt_rhoK_norm_coefficient 0 l
  have hshift : Summable (fun k : ℕ => Real.sqrt (a (k + N + 1)) * l ^ (k + N + 1)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).2 hsum
  by_cases hqin : q.1 ∈ Set.Ioo s t
  · obtain ⟨gq, hgq, hbound⟩ := normalized_chaos_sum_lp_tail_le P W hW I hI p s y
      q.1 q.2 β (V) hp hqin.1 (hV hqin.1)
    have hd : heat (q.1 - s) (q.2 - y) ≠ 0 := (HeatKernel.heat_pos (sub_pos.mpr hqin.1) _).ne'
    have hFj : ∀ j, 1 ≤ j → F j = B q • gq j := by
      intro j hj
      apply Lp.ext
      filter_upwards [hFc j, hgq j hj, Lp.coeFn_smul (B q) (gq j)] with u h1 h2 h3
      rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
      dsimp only [B]
      field_simp [hd]
    let R : Lp ℝ 2 P := V - ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (gq k)
    have he : A =ᵐ[P]
          fun ω => B q * R ω := by
      have hhead : (∑ j ∈ Finset.range (N + 1), β ^ j • I j (F j) : Lp ℝ 2 P) =
          B q • (one + ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (gq k)) := by
        rw [Finset.sum_range_succ', pow_zero, one_smul, hF0,
          sum_Icc_one_eq_sum_range, smul_add, Finset.smul_sum, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [hFj (j + 1) (by omega), map_smul, smul_comm]
      have hheadcoe := coeFn_sum_range_smul (fun j => β ^ j) (fun j => I j (F j)) (N + 1)
      filter_upwards [hA, ae_all_iff.2 hFI, hheadcoe,
        Lp.coeFn_smul (B q) (one + ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (gq k)),
        Lp.coeFn_add one (∑ k ∈ Finset.Icc 1 N, β ^ k • I k (gq k)),
        Lp.coeFn_sub (V) (∑ k ∈ Finset.Icc 1 N, β ^ k • I k (gq k)), hone]
        with ω hAω h4 h5 h6 h7 h8 h9
      rw [hAω]
      have hsumeq : ∑ j ∈ Finset.range (N + 1), β ^ j *
          f j ω =
            (∑ j ∈ Finset.range (N + 1), β ^ j • I j (F j) : Lp ℝ 2 P) ω := by
        rw [h5]
        exact Finset.sum_congr rfl fun j _ => by rw [h4 j]
      rw [hsumeq, hhead, h6, Pi.smul_apply, smul_eq_mul, h7, Pi.add_apply, h9]
      dsimp only [R]
      rw [h8, Pi.sub_apply]
      ring
    rw [eLpNorm_congr_ae he, show (fun ω => B q * R ω) = B q • (R : Ω → ℝ) from rfl,
      eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    have hb := (hbound N).2.2
    have hlocal : Real.sqrt c * |β| * (q.1 - s) ^ (1 / 4 : ℝ) ≤ l := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      exact Real.rpow_le_rpow (sub_pos.mpr hqin.1).le (by linarith [hqin.2]) (by norm_num)
    have hlocal0 : 0 ≤ Real.sqrt c * |β| * (q.1 - s) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (Real.rpow_nonneg (sub_pos.mpr hqin.1).le _)
    have htsum : (∑' k : ℕ, Real.sqrt (a (k + N + 1)) *
        (Real.sqrt c * |β| * (q.1 - s) ^ (1 / 4 : ℝ)) ^ (k + N + 1)) ≤ H := by
      exact Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlocal0 hlocal _) (Real.sqrt_nonneg _))
        (hbound N).1 hshift
    calc ENNReal.ofReal |B q| * eLpNorm (R : Ω → ℝ) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal |B q| * ENNReal.ofReal H :=
          mul_le_mul' le_rfl (hb.trans (ENNReal.ofReal_le_ofReal htsum))
      _ = ENNReal.ofReal (|B q| * H) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
  · have hB : B q = 0 := by
      dsimp only [B]
      rw [Set.indicator_of_notMem hqin, zero_mul]
    have hFz : ∀ j, F j = 0 := by
      intro j
      apply Lp.ext
      filter_upwards [hFc j, Lp.coeFn_zero ℝ 2 (volume : Measure (Fin j → ℝ × ℝ))]
        with u h1 h2
      rw [h1, h2, Set.indicator_of_notMem hqin, zero_mul, zero_mul, zero_div, Pi.zero_apply]
    have he : A =ᵐ[P] 0 := by
      filter_upwards [hA, ae_all_iff.2 hFI,
        Lp.coeFn_zero ℝ 2 P] with ω hAω h4 h5
      rw [hAω, hB, zero_mul]
      simp only [hFz, map_zero] at h4
      simp only [h4, h5, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [eLpNorm_congr_ae he, eLpNorm_zero, hB, abs_zero, zero_mul, ENNReal.ofReal_zero]

end GreensCDRP.MomentMildTail

end
