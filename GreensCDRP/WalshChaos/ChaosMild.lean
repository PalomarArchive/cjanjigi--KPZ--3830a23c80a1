module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.MeasureTheory.L2Sections
import GreensCDRP.Walsh.Defs
import GreensCDRP.WalshChaos.MultipleIntegralSucc
import GreensCDRP.WalshChaos.RhoKSnoc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The field-free chaos identity

Interface of helper item X6a (Run 035 plan revision 2.1, §4.3, row X6a; re-check finding R4).
Fix `s, y` and `β ≠ 0`, a family `(I_k)` of multiple Wiener–Itô integrals, and for every `r > s`
and `z` the `L²` sum `V(r, z) = ∑_{k ≥ 1} β^k I_k(ρ_k(· | s, y; r, z))` of the unnormalized chaos
series (`HasChaosSeriesSum`). For `t > s` and `x`, the integrand series
`∑_{k ≥ 1} β^{k-1} Φ_{k-1}(ρ_k(· | s, y; t, x))` (X3b) converges in the Walsh domain `𝒫₂` of
every compatible filtration; its sections are
`(r, z) ↦ 1_{(s,t)}(r) ρ(t − r, x − z) (ρ(r − s, z − y) + V(r, z))`, and its Walsh integral is
`V(t, x) / β`. No continuous field is assumed: this is the form used by the moment lemmas of
`thm:rnreg` (block B7) and by X6b.

Proof (calibration): the partial sums lie in `𝒫₂` and are Cauchy, because `J` is an isometry
and the chaos series at `(t, x)` converges; `𝒫₂` is complete. Their sections are
`ρ(t − r, x − z)` times the partial chaos sums at `(r, z)` (X3b and the factorization
`ρ_k(Fin.snoc p (r, z) | s, y; t, x) = ρ(t − r, x − z) ρ_{k-1}(p | s, y; r, z)`, X7), which
converge at every `r > s`; a subsequence of the sections converges for almost every `(r, z)`
(X2a).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- An almost-everywhere identity on `Ω × ℝ²` holds on almost every section `ω ↦ · (ω, q)`. -/
private lemma ae_section_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {f g : Ω × (ℝ × ℝ) → ℝ} (h : f =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] g) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), (fun ω => f (ω, q)) =ᵐ[P] fun ω => g (ω, q) := by
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := P)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with q hq
  exact hq

/-- The representative of a finite linear combination in `L²`. -/
private lemma coeFn_sum_range_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

/-- Reindexing `∑_{k=1}^n f k = ∑_{m<n} f (m + 1)`. -/
private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ m ∈ Finset.range n, f (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- A function that is the `L²` limit along a sequence of representatives of a convergent sequence
of classes is almost everywhere equal to the limit class. -/
private lemma ae_eq_of_tendsto_eLpNorm_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Ω → ℝ) (fs : ℕ → Ω → ℝ) (v : ℕ → Lp ℝ 2 P) (T : Lp ℝ 2 P)
    (hv : Filter.Tendsto v Filter.atTop (nhds T)) (hfv : ∀ n, fs n =ᵐ[P] v n)
    (h : Filter.Tendsto (fun n => eLpNorm (fun ω => fs n ω - f ω) 2 P) Filter.atTop (nhds 0)) :
    f =ᵐ[P] T := by
  have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v T).1 hv
  have hle : ∀ n, eLpNorm (f - (T : Ω → ℝ)) 2 P ≤
      eLpNorm (fun ω => fs n ω - f ω) 2 P + eLpNorm ((v n : Ω → ℝ) - (T : Ω → ℝ)) 2 P := by
    intro n
    have e1 : f - (T : Ω → ℝ) = (fun ω => f ω - fs n ω) + (fs n - (T : Ω → ℝ)) := by
      funext ω
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have e2 : eLpNorm (fun ω => f ω - fs n ω) 2 P = eLpNorm (fun ω => fs n ω - f ω) 2 P :=
      eLpNorm_sub_comm f (fs n) 2 P
    have e3 : eLpNorm (fs n - (T : Ω → ℝ)) 2 P =
        eLpNorm ((v n : Ω → ℝ) - (T : Ω → ℝ)) 2 P :=
      eLpNorm_congr_ae ((hfv n).sub (Filter.EventuallyEq.refl _ _))
    rw [e1, ← e2, ← e3]
    exact eLpNorm_add_le one_le_two
  have h0 : eLpNorm (f - (T : Ω → ℝ)) 2 P ≤ 0 := by
    have hlim := h.add hv'
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hle
  have h00 := (eLpNorm_eq_zero_iff two_ne_zero).1 (le_antisymm h0 zero_le)
  filter_upwards [h00] with ω hω
  exact sub_eq_zero.1 hω

/-- `ρ_k(· | s, y; r, z) = 0` for `r ≤ s`. -/
private lemma rhoK_eq_zero_of_le (k : ℕ) (s y r z : ℝ) (p : Fin k → ℝ × ℝ) (h : r ≤ s) :
    rhoK k s y r z p = 0 :=
  le_antisymm (not_lt.1 fun hpos => absurd ((rhoK_pos_iff k s y r z p).1 hpos).1 (not_lt.2 h))
    (rhoK_nonneg k s y r z p)

/-- `ρ_{k+1}(· | s, y; t, x)` vanishes off the chronological set `{s < t_1 < ⋯ < t_{k+1}}`. -/
private lemma rhoK_succ_eq_zero (k : ℕ) (s y t x : ℝ) (p : Fin (k + 1) → ℝ × ℝ)
    (h : ¬ (s < (p 0).1 ∧ StrictMono fun i => (p i).1)) : rhoK (k + 1) s y t x p = 0 := by
  refine le_antisymm (not_lt.1 fun hpos => h ?_) (rhoK_nonneg _ s y t x p)
  obtain ⟨-, hmono, hmem⟩ := (rhoK_pos_iff _ s y t x p).1 hpos
  exact ⟨(hmem 0).1, hmono⟩

/-- `ρ_0(· | s, y; r, z) = ρ(r − s, z − y)`. -/
private lemma rhoK_zero_apply (s y r z : ℝ) (p : Fin 0 → ℝ × ℝ) :
    rhoK 0 s y r z p = heat (r - s) (z - y) := by
  delta rhoK
  simp [Fin.snoc]

/-- `ρ(t − r, x − z) ρ_k(p | s, y; r, z) = 1_{(s,t)}(r) ρ(t − r, x − z) ρ_k(p | s, y; r, z)`. -/
private lemma heat_mul_rhoK_eq_indicator (k : ℕ) (s y t x r z : ℝ) (p : Fin k → ℝ × ℝ) :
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

/-- X6a (field-free chaos identity). Let `(I_k)` be multiple Wiener–Itô integrals, `J` a Walsh
integral from `s` for a filtration `G` compatible with `W`, `β ≠ 0`, and `V(r, z) ∈ L²(ℙ)` the sum
of the chaos series `∑_{k ≥ 1} β^k I_k(ρ_k(· | s, y; r, z))` for every `r > s` and `z`. Then for
`t > s` and `x` some `X ∈ 𝒫₂` has, for almost every `(r, z)`, the section
`X(·, (r, z)) = 1_{(s,t)}(r) ρ(t − r, x − z) (ρ(r − s, z − y) + V(r, z))` almost surely, and
`J X = β⁻¹ V(t, x)` almost surely (`eq:SHEchaos`). -/
theorem exists_walshDomain_chaos_mild {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SigmaFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (y β : ℝ) (hβ : β ≠ 0)
    (V : ℝ → ℝ → Lp ℝ 2 P)
    (hV : ∀ r z : ℝ, s < r → HasChaosSeriesSum P I β (fun k q => rhoK k s y r z q) (V r z))
    (t x : ℝ) (hst : s < t) :
    ∃ X : walshDomain P s G,
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) (ω, q))
          =ᵐ[P] fun ω => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
            heat (t - q.1) (x - q.2) * (heat (q.1 - s) (q.2 - y) + (V q.1 q.2 : Ω → ℝ) ω)) ∧
      (J X : Ω → ℝ) =ᵐ[P] fun ω => β⁻¹ * (V t x : Ω → ℝ) ω := by
  have hcompl := completeSpace_walshDomain P s G
  -- The chaos series at `(t, x)`.
  obtain ⟨g, hg, hconv⟩ := hV t x hst
  have hgF : ∀ m : ℕ, ∀ᵐ p ∂(volume : Measure (Fin (m + 1) → ℝ × ℝ)),
      ¬ (s < (p 0).1 ∧ StrictMono fun i => (p i).1) → g (m + 1) p = 0 := by
    intro m
    filter_upwards [hg (m + 1) (Nat.le_add_left 1 m)] with p hp hnot
    rw [hp]
    exact rhoK_succ_eq_zero m s y t x p hnot
  -- The `(m + 1)`-th term of the integrand series (X3b).
  have hX : ∀ m : ℕ, ∃ X : walshDomain P s G,
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∃ Fq : Lp ℝ 2 (volume : Measure (Fin m → ℝ × ℝ)),
        ((Fq : (Fin m → ℝ × ℝ) → ℝ) =ᵐ[volume]
          fun u => (g (m + 1) : (Fin (m + 1) → ℝ × ℝ) → ℝ)
            (Fin.snoc (α := fun _ => ℝ × ℝ) u q)) ∧
        ((fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
            Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] (I m Fq : Ω → ℝ))) ∧
      J X = I (m + 1) (g (m + 1)) := fun m =>
    exists_walsh_eq_multipleWienerIntegral_succ P W s G hG J hJ m (I m) (hI m) (I (m + 1))
      (hI (m + 1)) (g (m + 1)) (hgF m)
  choose X hXsec hXJ using hX
  -- The partial sums converge in `𝒫₂`.
  obtain ⟨S, hS⟩ : ∃ S : ℕ → walshDomain P s G,
      S = fun N => ∑ m ∈ Finset.range N, β ^ m • X m := ⟨_, rfl⟩
  have hJS : ∀ N, J (S N) = β⁻¹ • ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k) := by
    intro N
    rw [hS, map_sum, sum_Icc_one_eq_sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hXJ m, smul_smul, pow_succ', inv_mul_cancel_left₀ hβ]
  have hJlim : Filter.Tendsto (fun N => J (S N)) Filter.atTop (nhds (β⁻¹ • V t x)) := by
    rw [show (fun N => J (S N)) = fun N => β⁻¹ • ∑ k ∈ Finset.Icc 1 N, β ^ k • I k (g k) from
      funext hJS]
    exact hconv.const_smul β⁻¹
  have hcS : CauchySeq S := by
    have hcJ := hJlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcJ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcJ ε hε
    exact ⟨N, fun m hm n hn => by rw [← J.dist_map]; exact hN m hm n hn⟩
  obtain ⟨Xlim, hXlim⟩ := cauchySeq_tendsto_of_complete hcS
  have hJlim' : Filter.Tendsto (fun N => J (S N)) Filter.atTop (nhds (J Xlim)) :=
    (J.continuous.tendsto Xlim).comp hXlim
  have hJX : J Xlim = β⁻¹ • V t x := tendsto_nhds_unique hJlim' hJlim
  refine ⟨Xlim, ?_, ?_⟩
  swap
  · rw [hJX]
    filter_upwards [Lp.coeFn_smul β⁻¹ (V t x)] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]
  -- The sections.
  have hcoeS : Filter.Tendsto
      (fun N => ((S N : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
      Filter.atTop (nhds (Xlim : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) :=
    (continuous_subtype_val.tendsto _).comp hXlim
  obtain ⟨φ, hφ, hsub⟩ := exists_subseq_ae_tendsto_eLpNorm_section P (volume : Measure (ℝ × ℝ))
    _ _ hcoeS
  have hsum : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ N,
      (fun ω => ((S N : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        (ω, q)) =ᵐ[P] fun ω => ∑ m ∈ Finset.range N,
          β ^ m * ((X m : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
            (ω, q) := by
    rw [ae_all_iff]
    intro N
    refine ae_section_of_ae_eq P
      (f := fun p => ((S N : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) p)
      (g := fun p => ∑ m ∈ Finset.range N,
        β ^ m * ((X m : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) p) ?_
    rw [hS]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact coeFn_sum_range_smul (fun m => β ^ m)
      (fun m => ((X m : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) N
  have hsnoc : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ m : ℕ,
      (fun u => (g (m + 1) : (Fin (m + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u q))
        =ᵐ[volume] fun u => rhoK (m + 1) s y t x (Fin.snoc (α := fun _ => ℝ × ℝ) u q) :=
    ae_all_iff.2 fun m => ae_snoc_section (hg (m + 1) (Nat.le_add_left 1 m))
  obtain ⟨one, hone, hI0⟩ := exists_multipleWienerIntegral_zero_eq_smul P W (I 0) (hI 0)
  filter_upwards [hsub, ae_all_iff.2 hXsec, hsnoc, hsum] with q hq1 hq2 hq3 hq4
  choose F hFg hFX using hq2
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 * heat (t - q.1) (x - q.2) := ⟨_, rfl⟩
  -- The kernels of the sections.
  have hFc : ∀ m, (F m : (Fin m → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun u => c * rhoK m s y q.1 q.2 u := by
    intro m
    filter_upwards [hFg m, hq3 m] with u h1 h2
    rw [h1, h2, hc]
    have hsn := rhoK_succ_snoc m s y t x q.1 q.2 u
    rw [Prod.mk.eta] at hsn
    rw [hsn]
    exact heat_mul_rhoK_eq_indicator m s y t x q.1 q.2 u
  -- The partial sums of the sections and their limit.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Lp ℝ 2 P,
      u = fun N => ∑ m ∈ Finset.range N, β ^ m • I m (F m) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Lp ℝ 2 P,
      T = c • (heat (q.1 - s) (q.2 - y) • one + V q.1 q.2) := ⟨_, rfl⟩
  have hulim : Filter.Tendsto u Filter.atTop (nhds T) := by
    by_cases hc0 : c = 0
    · have hF0 : ∀ m, F m = 0 := by
        intro m
        refine Lp.ext ((hFc m).trans ?_)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin m → ℝ × ℝ))] with p hp
        rw [hp, hc0, zero_mul, Pi.zero_apply]
      have hu0 : u = fun _ => 0 := by
        rw [hu]
        funext N
        simp only [hF0, map_zero, smul_zero, Finset.sum_const_zero]
      rw [hu0, hT, hc0, zero_smul]
      exact tendsto_const_nhds
    · have hr : s < q.1 := by
        by_contra hrs
        apply hc0
        rw [hc, Set.indicator_of_notMem (fun h => hrs h.1), zero_mul]
      obtain ⟨g', hg', hconv'⟩ := hV q.1 q.2 hr
      have hFm : ∀ m, 1 ≤ m → F m = c • g' m := by
        intro m hm
        refine Lp.ext ?_
        filter_upwards [hFc m, hg' m hm, Lp.coeFn_smul c (g' m)] with p h1 h2 h3
        rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]
      have hF0 : I 0 (F 0) = (c * heat (q.1 - s) (q.2 - y)) • one := by
        refine hI0 (F 0) _ ?_
        filter_upwards [hFc 0] with p hp
        rw [hp, rhoK_zero_apply]
      have hus : ∀ n, u (n + 1) = c • (heat (q.1 - s) (q.2 - y) • one +
          ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g' k)) := by
        intro n
        rw [hu]
        dsimp only
        rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range, pow_zero, one_smul, hF0,
          smul_add, Finset.smul_sum, smul_smul, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hFm (m + 1) (Nat.le_add_left 1 m), map_smul, smul_comm]
      refine (Filter.tendsto_add_atTop_iff_nat 1).1 ?_
      rw [show (fun n => u (n + 1)) = fun n => c • (heat (q.1 - s) (q.2 - y) • one +
          ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g' k)) from funext hus, hT]
      exact (hconv'.const_add _).const_smul c
  -- Identification of the section of the limit.
  have hfv : ∀ n, (fun ω => ((S (φ n) : walshDomain P s G) :
      Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (ω, q)) =ᵐ[P] (u (φ n) : Ω → ℝ) := by
    intro n
    filter_upwards [hq4 (φ n), ae_all_iff.2 hFX, (show (u (φ n) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ m ∈ Finset.range (φ n), β ^ m * (I m (F m) : Ω → ℝ) ω by
        rw [hu]
        exact coeFn_sum_range_smul (fun m => β ^ m) (fun m => I m (F m)) (φ n))]
      with ω h1 h2 h3
    rw [h1, h3]
    exact Finset.sum_congr rfl fun m _ => by rw [h2 m]
  have hXT := ae_eq_of_tendsto_eLpNorm_sub
    (fun ω => ((Xlim : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (ω, q))
    (fun n ω => ((S (φ n) : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
      (ω, q))
    (fun n => u (φ n)) T (hulim.comp hφ.tendsto_atTop) hfv hq1
  rw [hT] at hXT
  filter_upwards [hXT, Lp.coeFn_smul c (heat (q.1 - s) (q.2 - y) • one + V q.1 q.2),
    Lp.coeFn_add (heat (q.1 - s) (q.2 - y) • one) (V q.1 q.2),
    Lp.coeFn_smul (heat (q.1 - s) (q.2 - y)) one, hone] with ω e1 e2 e3 e4 e5
  rw [e1, e2, Pi.smul_apply, e3, Pi.add_apply, e4, Pi.smul_apply, e5, smul_eq_mul, smul_eq_mul,
    mul_one, hc]

end GreensCDRP

end
