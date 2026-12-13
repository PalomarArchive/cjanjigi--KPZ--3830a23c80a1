module

public import KPZErgodicity.Main.Green.StationaryMeanWalshApproximation
public import GreensCDRP.Walsh.MomentInequality
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.UniformSpace.HeineCantor
import GreensCDRP.MeasureTheory.MomentNorm

@[expose] public section

/-! # Compact meshes for the stationary tested Walsh integrand

Source: `SHE`, `lm:stat`, lane B repair 1. Finite left-time and spatial
meshes approximate the compact continuous L12 sections. The cutoffs are
then removed on the original probability space and initial filtration.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZErgodicity

local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩

private theorem interval_mesh (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    ∃ (n : ℕ) (l r : Fin n → ℝ),
      (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ r i - l i < δ) ∧
      ∀ x, x ∈ Ioc a b ↔ ∃! i, x ∈ Ioc (l i) (r i) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((b - a) / δ))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnδ : (b - a) / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn0).mpr
    have h := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    simpa only [mul_comm] using h
  let p : ℕ → ℝ := fun k => a + (b - a) / n * k
  have hp : StrictMono p := by
    intro i j hij
    have hijr : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hm := mul_lt_mul_of_pos_left hijr (div_pos (sub_pos.mpr hab) hn0)
    dsimp only [p]
    linarith only [hm]
  have hp0 : p 0 = a := by simp only [p, Nat.cast_zero, mul_zero, add_zero]
  have hpn : p n = b := by dsimp only [p]; field_simp; ring
  refine ⟨n, fun i => p i, fun i => p (i + 1), ?_, ?_⟩
  · intro i
    refine ⟨hp0 ▸ hp.monotone (Nat.zero_le i), hp (Nat.lt_succ_self i),
      hpn ▸ hp.monotone (Nat.succ_le_iff.mpr i.2), ?_⟩
    calc
      p (i + 1) - p i = (b - a) / n := by dsimp only [p]; push_cast; ring
      _ < δ := hnδ
  · intro x
    constructor
    · intro hx
      have hx' : x ∈ Ioc (p 0) (p n) := by simpa only [hp0, hpn] using hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n p hx')
      refine ⟨⟨i, Finset.mem_range.mp hi⟩, hxi, ?_⟩
      intro j hj
      apply Fin.ext
      change (j : ℕ) = i
      apply le_antisymm
      · by_contra h
        have hij : i + 1 ≤ j := by omega
        exact (not_lt_of_ge (hp.monotone hij)) (hj.1.trans_le hxi.2)
      · by_contra h
        have hji : (j : ℕ) + 1 ≤ i := by omega
        exact (not_lt_of_ge (hp.monotone hji)) (hxi.1.trans_le hj.2)
    · rintro ⟨i, hi, _⟩
      exact ⟨(hp0 ▸ hp.monotone (Nat.zero_le i)).trans_lt hi.1,
        hi.2.trans (hpn ▸ hp.monotone (Nat.succ_le_iff.mpr i.2))⟩

/-- Every nonempty compact cutoff rectangle can be approximated arbitrarily
well in the mixed L12 norm by the registered adapted elementary span;
`SHE`, `lm:stat`, lane B repair 1. The tolerance accounts for the actual
Lebesgue measure of the rectangle. -/
theorem stationary_brownian_start_tested_compact_mesh
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (a A : ℝ) (ha : 0 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : ℝ) (ht1 : t ≤ 1)
    (l r v w : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hrt : r < t) (hvw : v < w) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    let K := fun z : BrownianStartSample Ω × (ℝ × ℝ) =>
      if hs : z.2.1 ∈ Ioo 0 t then
        (∫ x, φ x * GreensCDRP.heat (t - z.2.1) (x - z.2.2)) *
          brownianStartValue 0 (U z.1) z.2.1 hs.1.le z.2.2 else 0
    (∀ s y : ℝ, s ∈ Ioo 0 t →
      Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
    ∀ Y : Lp ℝ 2 (μ.prod volume),
      (Y : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume]
        (fun z => (Ioc l r ×ˢ Ioc v w).indicator (fun q => K (z.1, q)) z.2) →
      ∀ ε : ℝ, 0 < ε → ∃ B : Lp ℝ 2 (μ.prod volume),
        B ∈ Submodule.span ℝ (GreensCDRP.walshElementaryIntegrands μ 0 G 12) ∧
        GreensCDRP.walshMNormSq μ 12 (B - Y) ≤ ENNReal.ofReal ε := by
  intro μ X₀ G K
  refine ⟨fun s y hs => StationaryMean.integrable_tested_heat_kernel
    φ a A ha hφ (t - s) y (sub_pos.mpr hs.2), ?_⟩
  intro Y hY ε hε
  let D := Icc l r ×ˢ Icc v w
  let Q := Ioc l r ×ˢ Ioc v w
  let M := (r - l) * (w - v)
  have hM : 0 < M := mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hvw)
  let η := Real.sqrt (ε / (1 + M))
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  obtain ⟨H, hH, hHU⟩ := stationary_brownian_start_tested_section_continuous_twelve
    P W hW Z hZ BM hBM U hUm hU φ a A ha hφ t r (max |v| |w|) hrt
  let ρ : D → {z : BrownianFuturePoint 0 | (z.1 : ℝ) ≤ r ∧ |z.2| ≤ max |v| |w|} :=
    fun z => ⟨(⟨z.1.1, hl.trans z.2.1.1⟩, z.1.2),
      z.2.1.2, abs_le_max_abs_abs z.2.2.1 z.2.2.2⟩
  have hρ : Continuous ρ := by dsimp only [ρ]; fun_prop
  let F : D → Lp ℝ 12 μ := H ∘ ρ
  have hF : Continuous F := hH.comp hρ
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) η hη
  -- Time and space partitions both have diameter below the continuity radius.
  obtain ⟨nt, lt, rt, ht, htc⟩ := interval_mesh l r δ hlr hδ
  obtain ⟨nx, lx, rx, hx, hxc⟩ := interval_mesh v w δ hvw hδ
  let I := Fin nt × Fin nx
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let L := fun i => lt (e i).1
  let R := fun i => rt (e i).1
  let y := fun i => lx (e i).2
  let S := fun i => Ioc (lx (e i).2) (rx (e i).2)
  let cell := fun i => Ioc (L i) (R i) ×ˢ S i
  have hL (i) : 0 ≤ L i := hl.trans (ht (e i).1).1
  have hLR (i) : L i < R i := (ht (e i).1).2.1
  have hRt (i) : R i < t := (ht (e i).1).2.2.1.trans_lt hrt
  have hin (i) (q : ℝ × ℝ) (hq : q ∈ cell i) : q ∈ Q :=
    ⟨⟨(ht (e i).1).1.trans_lt hq.1.1, hq.1.2.trans (ht (e i).1).2.2.1⟩,
      ⟨(hx (e i).2).1.trans_lt hq.2.1, hq.2.2.trans (hx (e i).2).2.2.1⟩⟩
  have hcover (q : ℝ × ℝ) (hq : q ∈ Q) : ∃! i, q ∈ cell i := by
    obtain ⟨i, hi, hui⟩ := (htc q.1).mp hq.1
    obtain ⟨j, hj, huj⟩ := (hxc q.2).mp hq.2
    refine ⟨e.symm (i, j), ?_, ?_⟩
    · simpa only [cell, L, R, S, e.apply_symm_apply, Set.mem_prod] using And.intro hi hj
    · intro k hk
      apply e.injective
      simpa only [e.apply_symm_apply] using Prod.ext (hui (e k).1 hk.1) (huj (e k).2 hk.2)
  let σ : Fin (Fintype.card I) → D := fun i => ⟨(L i, y i),
    ⟨(ht (e i).1).1, (hLR i).le.trans (ht (e i).1).2.2.1⟩,
    ⟨(hx (e i).2).1, (hx (e i).2).2.1.le.trans (hx (e i).2).2.2.1⟩⟩
  obtain ⟨V, hVU, hcells⟩ := stationary_brownian_start_tested_elementary_sums
    P W hW Z hZ BM hBM U hUm hU φ a A ha hφ
  let c := fun i p => (∫ x, φ x * GreensCDRP.heat (t - L i) (x - y i)) * V (L i) (y i) p
  obtain ⟨_, _, E, _, _, hEsp, hErep⟩ := hcells t ht1 (Fintype.card I)
    L R y S hL hLR hRt (fun _ => measurableSet_Ioc)
    (fun i => by dsimp only [S]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  let B : Lp ℝ 2 (μ.prod volume) := ∑ i, E i
  have hsum (q : ℝ × ℝ) (i) (hi : q ∈ cell i) (hui : ∀ j, q ∈ cell j → j = i)
      (p : BrownianStartSample Ω) :
      (∑ j, c j p * (cell j).indicator (fun _ => (1 : ℝ)) q) = c i p := by
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hi, mul_one]
    · intro j _ hji
      rw [Set.indicator_of_notMem (fun hj => hji (hui j hj)), mul_zero]
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  have hnorm (q : ℝ × ℝ) (hq : q ∈ Q) (i) (hi : q ∈ cell i) :
      eLpNorm (fun p => c i p - K (p, q)) 12 μ ≤ ENNReal.ofReal η := by
    let z : D := ⟨q, ⟨hq.1.1.le, hq.1.2⟩, ⟨hq.2.1.le, hq.2.2⟩⟩
    have hd : dist (σ i) z < δ := by
      change dist (L i, y i) q < δ
      rw [Prod.dist_eq, max_lt_iff]
      dsimp only
      rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hi.1.1.le), abs_of_nonpos (sub_nonpos.mpr hi.2.1.le)]
      exact ⟨lt_of_le_of_lt (by linarith only [hi.1.2]) (ht (e i).1).2.2.2,
        lt_of_le_of_lt (by linarith only [hi.2.2]) (hx (e i).2).2.2.2⟩
    have he : eLpNorm (fun p => c i p - K (p, q)) 12 μ = edist (F (σ i)) (F z) := by
      rw [Lp.edist_def]
      apply eLpNorm_congr_ae
      filter_upwards [(hHU (ρ (σ i))).2, (hHU (ρ z)).2, hVU] with p hp hq' hVp
      have hs : q.1 ∈ Ioo 0 t := ⟨hl.trans_lt hq.1.1, hq.1.2.trans_lt hrt⟩
      change c i p - K (p, q) = (F (σ i)) p - (F z) p
      have hc : c i p = (F (σ i)) p := by
        change _ * V (L i) (y i) p = _
        rw [hVp (L i) (hL i) (y i)]
        exact hp.symm
      have hk : K (p, q) = (F z) p := by
        change (if hs : q.1 ∈ Ioo 0 t then
          (∫ x, φ x * GreensCDRP.heat (t - q.1) (x - q.2)) *
            brownianStartValue 0 (U p) q.1 hs.1.le q.2 else 0) = _
        rw [dite_eq_left hs]
        exact hq'.symm
      rw [hc, hk]
    rw [he, Lp.edist_dist]
    exact ENNReal.ofReal_le_ofReal (hδF hd).le
  refine ⟨B, hEsp, ?_⟩
  have he : ((B - Y : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[μ.prod volume] fun z =>
        (∑ i, c i z.1 * (cell i).indicator (fun _ => (1 : ℝ)) z.2) -
          Q.indicator (fun q => K (z.1, q)) z.2 :=
    (Lp.coeFn_sub B Y).trans (hErep.sub hY)
  rw [GreensCDRP.walshMNormSq_congr_ae μ 12 (B - Y) _ he]
  have hb : (∫⁻ q : ℝ × ℝ, eLpNorm (fun p =>
      (∑ i, c i p * (cell i).indicator (fun _ => (1 : ℝ)) q) -
        Q.indicator (fun q => K (p, q)) q) 12 μ ^ 2) ≤
      ∫⁻ q, Q.indicator (fun _ => ENNReal.ofReal η ^ 2) q := by
    apply lintegral_mono
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨i, hi, hui⟩ := hcover q hq
      simp only [Set.indicator_of_mem hq, hsum q i hi hui]
      exact pow_le_pow_left' (hnorm q hq i hi) 2
    · have hz (p : BrownianStartSample Ω) :
          (∑ i, c i p * (cell i).indicator (fun _ => (1 : ℝ)) q) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [Set.indicator_of_notMem (fun hi => hq (hin i q hi)), mul_zero]
      simp only [Set.indicator_of_notMem hq, hz, sub_self, eLpNorm_fun_zero,
        zero_pow (by decide : 2 ≠ 0), zero_le]
  refine hb.trans ?_
  have hvol : (volume : Measure (ℝ × ℝ)) Q = ENNReal.ofReal M := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hlr.le)]
  rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), setLIntegral_const,
    hvol, ← ENNReal.ofReal_pow hη.le, ← ENNReal.ofReal_mul (sq_nonneg η)]
  apply ENNReal.ofReal_le_ofReal
  have hηsq : η ^ 2 = ε / (1 + M) := Real.sq_sqrt (by positivity)
  rw [hηsq, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1 + M)).mpr
  nlinarith only [hε.le, hM]

private theorem walsh_two_errors_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (X : Lp ℝ 2 (μ.prod volume)) (B Y : ℕ → Lp ℝ 2 (μ.prod volume))
    (hB : Tendsto (fun n => GreensCDRP.walshMNormSq μ 12 (B n - Y n)) atTop (𝓝 0))
    (hY : Tendsto (fun n => GreensCDRP.walshMNormSq μ 12 (Y n - X)) atTop (𝓝 0)) :
    Tendsto (fun n => GreensCDRP.walshMNormSq μ 12 (B n - X)) atTop (𝓝 0) := by
  rw [← GreensCDRP.tendsto_rpow_half_zero_iff]
  have hsum := (GreensCDRP.tendsto_rpow_half_zero_iff.mpr hB).add
    (GreensCDRP.tendsto_rpow_half_zero_iff.mpr hY)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  have he : B n - X = (B n - Y n) + (Y n - X) := by abel
  rw [he]
  simpa only [ENNReal.ofReal_ofNat] using
    GreensCDRP.walshMNormSq_add_rpow_le μ 12 (by norm_num) (B n - Y n) (Y n - X)

/-- There is one sequence in the exponent-12 elementary span converging
to the exact tested Fubini integrand in the mixed norm; `SHE`, `lm:stat`,
lane B repair 1. Empty cutoff rectangles use the zero span element. -/
theorem stationary_brownian_start_tested_walsh_approximation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartSample Ω → BrownianStartSolution) (hUm : Measurable U)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p))
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let μ := P.prod BM
    let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
    let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
    let K := fun z : BrownianStartSample Ω × (ℝ × ℝ) =>
      if hs : z.2.1 ∈ Ioo 0 t then
        (∫ x, φ x * GreensCDRP.heat (t - z.2.1) (x - z.2.2)) *
          brownianStartValue 0 (U z.1) z.2.1 hs.1.le z.2.2 else 0
    (∀ s y : ℝ, s ∈ Ioo 0 t →
      Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
    ∀ X : GreensCDRP.walshDomain μ 0 G,
      ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[μ.prod volume] K →
      ∃ B : ℕ → Lp ℝ 2 (μ.prod volume),
        (∀ n, B n ∈ Submodule.span ℝ (GreensCDRP.walshElementaryIntegrands μ 0 G 12)) ∧
        Tendsto (fun n => GreensCDRP.walshMNormSq μ 12
          (B n - (X : Lp ℝ 2 (μ.prod volume)))) atTop (𝓝 0) := by
  intro μ X₀ G K
  obtain ⟨hk, hcut⟩ := stationary_brownian_start_tested_walsh_cutoffs
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ t ht ht1
  refine ⟨hk, ?_⟩
  intro X hX
  obtain ⟨Y, hY, hYlim⟩ := hcut X hX
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hY' (n : ℕ) : (Y n : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[μ.prod volume] fun z =>
        (Ioc (d n) (t - d n) ×ˢ Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun q => K (z.1, q)) z.2 := by
    -- Spatial endpoint conventions differ on a Lebesgue-null boundary only.
    have hs : Ioc (d n) (t - d n) ×ˢ Icc (-(n : ℝ)) (n : ℝ)
        =ᵐ[(volume : Measure (ℝ × ℝ))]
          Ioc (d n) (t - d n) ×ˢ Ioc (-(n : ℝ)) (n : ℝ) := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq EventuallyEq.rfl Ioc_ae_eq_Icc.symm
    apply (hY n).trans
    have hp := (Measure.quasiMeasurePreserving_snd
      (μ := μ) (ν := (volume : Measure (ℝ × ℝ)))).ae hs
    filter_upwards [hp] with z hz
    by_cases ho : z.2 ∈ Ioc (d n) (t - d n) ×ˢ Icc (-(n : ℝ)) (n : ℝ)
    · rw [Set.indicator_of_mem ho, Set.indicator_of_mem (hz ▸ ho)]
    · rw [Set.indicator_of_notMem ho, Set.indicator_of_notMem (hz ▸ ho)]
  have hchoose (n : ℕ) : ∃ B : Lp ℝ 2 (μ.prod volume),
      B ∈ Submodule.span ℝ (GreensCDRP.walshElementaryIntegrands μ 0 G 12) ∧
      GreensCDRP.walshMNormSq μ 12 (B - Y n) ≤ ENNReal.ofReal (d n) := by
    by_cases hgood : d n < t - d n ∧ -(n : ℝ) < (n : ℝ)
    · exact (stationary_brownian_start_tested_compact_mesh
        P W hW Z hZ BM hBM U hUm hU φ a A (by linarith only [ha]) hφ t ht1
        (d n) (t - d n) (-(n : ℝ)) (n : ℝ) (hd n).le hgood.1
        (sub_lt_self t (hd n)) hgood.2).2 (Y n) (hY' n) (d n) (hd n)
    · have hQ : Ioc (d n) (t - d n) ×ˢ Ioc (-(n : ℝ)) (n : ℝ) = ∅ := by
        by_cases htr : d n < t - d n
        · have hsp : ¬ -(n : ℝ) < (n : ℝ) := fun h => hgood ⟨htr, h⟩
          rw [Ioc_eq_empty hsp, prod_empty]
        · rw [Ioc_eq_empty htr, empty_prod]
      have hzero : (Y n : BrownianStartSample Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ.prod volume] fun _ => 0 := by
        simpa only [hQ, Set.indicator_empty] using hY' n
      have hY0 : Y n = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hzero
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hY0, sub_self, GreensCDRP.walshMNormSq_congr_ae μ 12 0 _ (Lp.coeFn_zero _ _ _)]
      simp only [Pi.zero_apply, eLpNorm_fun_zero, zero_pow (by decide : 2 ≠ 0), lintegral_zero, zero_le]
  choose B hB hBY using hchoose
  have hdlim : Tendsto (fun n => ENNReal.ofReal (d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto d atTop (𝓝 0))
  have hsmall : Tendsto (fun n => GreensCDRP.walshMNormSq μ 12 (B n - Y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hdlim (fun _ => zero_le) hBY
  -- Select one mesh per cutoff and combine the two errors in the mixed norm.
  exact ⟨B, hB, walsh_two_errors_tendsto μ X B Y hsmall hYlim⟩

/-- The actual tested stochastic term has a uniform L12 bound of order
the square root of time; `SHE`, `lm:stat`, lane B repair 1. This holds for
the same Walsh map and every exact representative from the tested-mass
expansion, without an approximation premise. -/
theorem stationary_brownian_start_tested_walsh_moment_bound
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)),
        let μ := P.prod BM
        let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
        let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
        ∀ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
          GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J →
          ∀ (t : ℝ) (_ht : 0 < t) (_ht1 : t ≤ 1),
            (∀ s y : ℝ, s ∈ Ioo 0 t →
              Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
            ∀ X : GreensCDRP.walshDomain μ 0 G,
              ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
                =ᵐ[μ.prod volume] (fun z =>
                  if hs : z.2.1 ∈ Ioo 0 t then
                    (∫ x, φ x * GreensCDRP.heat (t - z.2.1) (x - z.2.2)) *
                      brownianStartValue 0 (U z.1) z.2.1 hs.1.le z.2.2 else 0) →
              MemLp (J X : BrownianStartSample Ω → ℝ) 12 μ ∧
              eLpNorm (J X : BrownianStartSample Ω → ℝ) 12 μ ≤
                ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt t) := by
  obtain ⟨D, _, _, henv⟩ :=
    stationary_brownian_start_tested_walsh_envelope φ hφpos a A ha hφ
  let k : ℝ≥0∞ := 11 *
    eLpNorm (fun u : ℝ => u) 12 (gaussianReal 0 1) ^ 2
  have hk : k ≠ ∞ := ENNReal.mul_ne_top (by norm_num : (11 : ℝ≥0∞) ≠ ∞)
    (ENNReal.pow_ne_top (memLp_id_gaussianReal' 12 (by norm_num)).eLpNorm_lt_top.ne)
  let F : ℝ≥0∞ := (k * ENNReal.ofReal
    (D ^ 2 * (1 + ∫ y : ℝ, Real.exp (-(2 * (a - 6)) * |y|)))) ^ (1 / 2 : ℝ)
  have hF : F ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top)
  let C := 1 + F.toReal
  have hC : 0 < C := by dsimp only [C]; positivity
  have hFC : F ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hF]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU μ X₀ G J hJ t ht ht1
  have he := henv Ω P W hW Z hZ BM hBM U hUm hU t ht ht1
  refine ⟨he.1, ?_⟩
  intro X hX
  obtain ⟨B, hB, hconv⟩ := (stationary_brownian_start_tested_walsh_approximation
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ t ht ht1).2 X hX
  have hw := GreensCDRP.isWhiteNoise_comp_measurePreserving
    (measurePreserving_fst (μ := P) (ν := BM)) hW
  have hG := (stationary_brownian_start_initial_filtration P W hW BM).2.2
  -- The existing moment inequality applies to the original J and the original X.
  have hm := GreensCDRP.eLpNorm_walshIntegral_sq_le_of_tendsto μ (fun h p => W h p.1)
    hw 0 G hG J hJ 12 (by norm_num) X B
    (by simpa only [ENNReal.ofReal_ofNat] using hB)
    (by simpa only [ENNReal.ofReal_ofNat] using hconv)
  norm_num only [ENNReal.ofReal_ofNat] at hm
  have hb : eLpNorm (J X : BrownianStartSample Ω → ℝ) 12 μ ^ 2 ≤
      (k * ENNReal.ofReal (D ^ 2 *
        (1 + ∫ y : ℝ, Real.exp (-(2 * (a - 6)) * |y|)))) * ENNReal.ofReal t := by
    exact hm.trans ((mul_le_mul' le_rfl (he.2.2.1 X hX)).trans_eq (mul_assoc _ _ _).symm)
  have hroot := ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul] at hroot
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at hroot
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hroot
  have hsqrt : ENNReal.ofReal t ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt t) := by
    rw [ENNReal.ofReal_rpow_of_nonneg ht.le (by norm_num), Real.sqrt_eq_rpow]
  rw [hsqrt] at hroot
  have hnorm : eLpNorm (J X : BrownianStartSample Ω → ℝ) 12 μ ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt t) :=
    hroot.trans (mul_le_mul' hFC le_rfl)
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top), hnorm⟩

/-- The tested-mass expansion retains its original Walsh map, integrand,
and pathwise integrability, with the stochastic term now bounded in L12;
`SHE`, `lm:stat`, lane B repair 1. The constant is uniform for positive
terminal times at most one and for all stochastic models. -/
theorem stationary_brownian_start_tested_mass_moment_expansion
    (φ : C(ℝ, ℝ)) (hφpos : ∀ x, 0 < φ x) (a A : ℝ) (ha : 6 < a)
    (hφ : ∀ x, |φ x| ≤ A * Real.exp (-a * |x|)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω) (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
        (_hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
        (U : BrownianStartSample Ω → BrownianStartSolution) (_hUm : Measurable U)
        (_hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (U p)),
        let μ := P.prod BM
        let X₀ := fun p : BrownianStartSample Ω => KPZInvariance.initialProfile p.2 0
        let G := KPZInvariance.initialFiltration μ (fun h p => W h p.1) X₀ 0
        ∃ J : GreensCDRP.walshDomain μ 0 G →ₗᵢ[ℝ] Lp ℝ 2 μ,
          GreensCDRP.IsWalshIntegral μ (fun h p => W h p.1) 0 G J ∧
          ∀ (t : ℝ) (ht : 0 < t) (_ht1 : t ≤ 1),
            let H := fun (p : BrownianStartSample Ω) x =>
              ∫ y, GreensCDRP.heat t (x - y) * Real.exp (p.2 y)
            (∀ s y : ℝ, s ∈ Ioo 0 t →
              Integrable (fun x => φ x * GreensCDRP.heat (t - s) (x - y))) ∧
            ∃ X : GreensCDRP.walshDomain μ 0 G,
              ((X : Lp ℝ 2 (μ.prod volume)) : BrownianStartSample Ω × (ℝ × ℝ) → ℝ)
                =ᵐ[μ.prod volume] (fun z =>
                  if hs : z.2.1 ∈ Ioo 0 t then
                    (∫ x, φ x * GreensCDRP.heat (t - z.2.1) (x - z.2.2)) *
                      brownianStartValue 0 (U z.1) z.2.1 hs.1.le z.2.2 else 0) ∧
              MemLp (J X : BrownianStartSample Ω → ℝ) 12 μ ∧
              eLpNorm (J X : BrownianStartSample Ω → ℝ) 12 μ ≤
                ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt t) ∧
              (∀ᵐ p ∂μ,
                (∀ x, Integrable (fun y => GreensCDRP.heat t (x - y) * Real.exp (p.2 y))) ∧
                Integrable (fun x => φ x * brownianStartValue 0 (U p) t ht.le x) ∧
                Integrable (fun x => φ x * Real.exp (p.2 x)) ∧
                Integrable (fun x => φ x * (H p x - Real.exp (p.2 x))) ∧
                (∫ x, φ x * brownianStartValue 0 (U p) t ht.le x) -
                    (∫ x, φ x * Real.exp (p.2 x)) =
                  (∫ x, φ x * (H p x - Real.exp (p.2 x))) + (J X) p) := by
  obtain ⟨C, hC, hbound⟩ :=
    stationary_brownian_start_tested_walsh_moment_bound φ hφpos a A ha hφ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ BM _ hBM U hUm hU μ X₀ G
  obtain ⟨J, hJ, hexp⟩ := stationary_brownian_start_tested_mass_expansion
    P W hW Z hZ BM hBM U hUm hU φ hφpos a A ha hφ
  refine ⟨J, hJ, ?_⟩
  intro t ht ht1 H
  -- Apply the bound to the witnesses already supplied by stochastic Fubini.
  obtain ⟨hkernel, X, hX, _, _, _, _, _, hpath⟩ := hexp t ht
  obtain ⟨hmem, hnorm⟩ := (hbound Ω P W hW Z hZ BM hBM U hUm hU J hJ t ht ht1).2 X hX
  refine ⟨hkernel, X, hX, hmem, hnorm, ?_⟩
  filter_upwards [hpath] with p hp
  rcases hp with ⟨hheat, hmass, hinitial, _, hdrift, _, _, _, hfinal⟩
  exact ⟨hheat, hmass, hinitial, hdrift, hfinal⟩

end KPZErgodicity
