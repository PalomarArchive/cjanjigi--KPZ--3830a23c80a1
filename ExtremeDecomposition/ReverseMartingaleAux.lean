module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

/-!
# Decreasing orthogonal projections

Hilbert-space ingredients for the reverse martingale limits used in Dynkin's
Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6).
-/

open Filter MeasureTheory
open scoped NNReal ENNReal Topology MeasureTheory

namespace ExtremeDecomposition

/-- Projections onto decreasing closed subspaces converge strongly to the projection
onto their intersection. This is the Hilbert-space step in the reverse martingale
limit used in Dynkin's Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem tendsto_starProjection_iInf_of_antitone {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (U : ℕ → Submodule 𝕜 E) [∀ n, (U n).HasOrthogonalProjection]
    [(⨅ n, U n).HasOrthogonalProjection] (hU : Antitone U) (x : E) :
    Tendsto (fun n => (U n).starProjection x) atTop
      (𝓝 ((⨅ n, U n).starProjection x)) := by
  -- The orthogonal complements increase.
  have hmono : Monotone (fun n => (U n)ᗮ) :=
    fun _ _ h => Submodule.orthogonal_le (hU h)
  -- Their closed span is the orthogonal complement of the intersection.
  have horth : (⨆ n, (U n)ᗮ)ᗮ = ⨅ n, U n := by
    rw [← Submodule.iInf_orthogonal]
    simp only [Submodule.orthogonal_orthogonal]
  have hclosure : (⨆ n, (U n)ᗮ).topologicalClosure = (⨅ n, U n)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth]
  -- Apply the increasing-subspace theorem and subtract from the identity.
  have hlim := Submodule.starProjection_tendsto_closure_iSup
    (fun n => (U n)ᗮ) hmono x
  simp only [hclosure] at hlim
  have hsub := (tendsto_const_nhds (x := x)).sub hlim
  simpa only [Submodule.starProjection_orthogonal_val, sub_sub_cancel] using hsub

/-- A real function with measurable versions for every member of a decreasing
sequence of σ-algebras has a version measurable for their intersection. This
identifies the intersection in the reverse martingale limits used in Dynkin's
Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem aestronglyMeasurable_iInf_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (hℱ : Antitone ℱ)
    (f : Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable[ℱ n] f P) :
    AEStronglyMeasurable[⨅ n, ℱ n] f P := by
  -- The limsup of versions is unchanged by removing any finite initial segment.
  let g : ℕ → Ω → ℝ := fun n => (hf n).mk f
  have hg (n : ℕ) : Measurable[ℱ n]
      (fun ω => limsup (fun k => g k ω) atTop) := by
    have htail : Measurable[ℱ n]
        (fun ω => limsup (fun k => g (k + n) ω) atTop) :=
      Measurable.limsup fun k =>
        ((hf (k + n)).stronglyMeasurable_mk.mono (hℱ (Nat.le_add_left n k))).measurable
    convert htail using 1
    funext ω
    exact (limsup_nat_add (fun k => g k ω) n).symm
  -- Every tail is measurable in its corresponding field, so the limsup is
  -- measurable in their literal intersection.
  have hmeas : Measurable[⨅ n, ℱ n] (fun ω => limsup (fun k => g k ω) atTop) :=
    measurable_iff_comap_le.mpr (le_iInf fun n => measurable_iff_comap_le.mp (hg n))
  refine ⟨_, hmeas.stronglyMeasurable, ?_⟩
  -- Countably many versions agree simultaneously outside one null set.
  have heq : ∀ᵐ ω ∂P, ∀ n, f ω = g n ω := ae_all_iff.mpr fun n => (hf n).ae_eq_mk
  filter_upwards [heq] with ω hω
  simp only [← hω, limsup_const]

/-- For real L² functions the measurable subspace of a decreasing intersection
is exactly the intersection of the measurable subspaces. This is the subspace
identification used for Dynkin's reverse martingale limits (Corollary to
Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6)). -/
theorem lpMeas_iInf_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (hℱ : Antitone ℱ) :
    lpMeas ℝ ℝ (⨅ n, ℱ n) 2 P = ⨅ n, lpMeas ℝ ℝ (ℱ n) 2 P := by
  ext f
  simp only [Submodule.mem_iInf, mem_lpMeas_iff_aestronglyMeasurable]
  exact ⟨fun hf n => hf.mono (iInf_le ℱ n),
    aestronglyMeasurable_iInf_of_antitone P ℱ hℱ f⟩

/-- Conditional expectation in L² converges strongly along a decreasing sequence
of σ-algebras. This proves the Hilbert-space case of the reverse martingale
limits used in Dynkin's Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem tendsto_condExpL2_of_antitone {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (hℱ : Antitone ℱ)
    (hℱ_le : ∀ n, ℱ n ≤ m0) (f : Lp ℝ 2 P) :
    Tendsto (fun n => (condExpL2 ℝ ℝ (hℱ_le n) f : Lp ℝ 2 P)) atTop
      (𝓝 (condExpL2 ℝ ℝ ((iInf_le ℱ 0).trans (hℱ_le 0)) f : Lp ℝ 2 P)) := by
  -- The measurable subspaces and their intersection are complete.
  have (n : ℕ) : Fact (ℱ n ≤ m0) := ⟨hℱ_le n⟩
  have : Fact ((⨅ n, ℱ n) ≤ m0) := ⟨(iInf_le ℱ 0).trans (hℱ_le 0)⟩
  have hspace := lpMeas_iInf_of_antitone P ℱ hℱ
  have : (⨅ n, lpMeas ℝ ℝ (ℱ n) 2 P).HasOrthogonalProjection := by
    rw [← hspace]
    infer_instance
  -- A version measurable for a smaller field is measurable for a larger one.
  have hanti : Antitone (fun n => lpMeas ℝ ℝ (ℱ n) 2 P) := by
    intro i j hij u hu
    exact (mem_lpMeas_iff_aestronglyMeasurable.mp hu).mono (hℱ hij)
  have hlim := tendsto_starProjection_iInf_of_antitone
    (fun n => lpMeas ℝ ℝ (ℱ n) 2 P) hanti f
  -- Conditional expectation is precisely this orthogonal projection.
  simpa only [← hspace, Submodule.starProjection_apply, condExpL2] using hlim

/-- The L² projection limit also gives L¹ convergence on a probability space.
This is the square-integrable case of the limit used in Dynkin's Corollary to
Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem tendsto_eLpNorm_condExp_of_antitone_of_memLp_two {Ω : Type*}
    [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ : Antitone ℱ) (hℱ_le : ∀ n, ℱ n ≤ m0)
    (f : Ω → ℝ) (hf : MemLp f 2 P) :
    Tendsto (fun n => eLpNorm (P[f|ℱ n] - P[f|⨅ n, ℱ n]) 1 P) atTop (𝓝 0) := by
  -- Pass from Hilbert-space convergence to the seminorm of representatives.
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    (tendsto_condExpL2_of_antitone P ℱ hℱ hℱ_le (hf.toLp f))
  have htwo : Tendsto
      (fun n => eLpNorm (P[f|ℱ n] - P[f|⨅ n, ℱ n]) 2 P) atTop (𝓝 0) := by
    refine hlim.congr fun n => eLpNorm_congr_ae ?_
    exact (hf.condExpL2_ae_eq_condExp (hℱ_le n)).sub
      (hf.condExpL2_ae_eq_condExp ((iInf_le ℱ 0).trans (hℱ_le 0)))
  -- On a probability space the L¹ seminorm is bounded by the L² seminorm.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
    (fun _ => zero_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- Ordered disjoint crossing pairs give a lower bound on the number of
upcrossings. This supplies the finite-reversal step for the reverse martingale
limit used in Dynkin's Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem le_upcrossingsBefore_of_crossing_sequence {Ω : Type*} (f : ℕ → Ω → ℝ)
    (ω : Ω) {a b : ℝ} (hab : a < b) (K N : ℕ) (l u : ℕ → ℕ)
    (hlu : ∀ i < K, l i ≤ u i) (huN : ∀ i < K, u i < N)
    (hlow : ∀ i < K, f (l i) ω < a) (hhigh : ∀ i < K, b < f (u i) ω)
    (hsep : ∀ i j, i < j → j < K → u i < l j) :
    K ≤ upcrossingsBefore a b f N ω := by
  -- Add the crossing pairs successively, using the previous right endpoint
  -- as the next counting horizon.
  induction K generalizing N with
  | zero => exact Nat.zero_le _
  | succ K ih =>
    have hprev : K ≤ upcrossingsBefore a b f (l K) ω :=
      ih (l K) (fun i hi => hlu i (by omega))
        (fun i hi => hsep i K hi (Nat.lt_succ_self K))
        (fun i hi => hlow i (by omega)) (fun i hi => hhigh i (by omega))
        (fun i j hij hj => hsep i j hij (by omega))
    have hstep := upcrossingsBefore_lt_of_exists_upcrossing hab
      (le_refl (l K)) (hlow K (Nat.lt_succ_self K))
      (hlu K (Nat.lt_succ_self K)) (hhigh K (Nat.lt_succ_self K))
    exact Nat.succ_le_of_lt ((hprev.trans_lt hstep).trans_le
      (upcrossingsBefore_mono hab (Nat.succ_le_of_lt (huN K (Nat.lt_succ_self K))) ω))

/-- Reversing a finite path and changing its sign preserves its crossing pairs;
slightly narrower levels make the crossings strict. This is the deterministic
step in the reverse martingale argument for Dynkin's Corollary to Lemma 4.2,
(5.2), Theorem 7.1(c), and (9.6). -/
theorem upcrossingsBefore_le_reverse_neg {Ω : Type*} (f : ℕ → Ω → ℝ)
    (ω : Ω) {a b c d : ℝ} (hab : a < b) (hc : -b < c) (hd : d < -a)
    (hcd : c < d) (N : ℕ) :
    upcrossingsBefore a b f N ω ≤
      upcrossingsBefore c d (fun k ω => -f (N - 1 - k) ω) N ω := by
  by_cases hN : N = 0
  · subst N
    simp only [upcrossingsBefore_zero]
    exact le_rfl
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let K := upcrossingsBefore a b f N ω
  let L := fun i => lowerCrossingTime a b f N (K - 1 - i) ω
  let H := fun i => upperCrossingTime a b f N (K - i) ω
  have hindex (i : ℕ) (hi : i < K) : K - i = (K - 1 - i) + 1 := by omega
  have hH (i : ℕ) (hi : i < K) : H i < N :=
    upperCrossingTime_lt_of_le_upcrossingsBefore hNpos hab (by dsimp only [K]; omega)
  have hL (i : ℕ) (hi : i < K) : L i < N :=
    lowerCrossingTime_lt_of_lt_upcrossingsBefore hNpos hab (by dsimp only [K] at hi ⊢; omega)
  have hLH (i : ℕ) (hi : i < K) : L i ≤ H i := by
    dsimp only [L, H]
    rw [hindex i hi]
    exact lowerCrossingTime_le_upperCrossingTime_succ
  have hlow (i : ℕ) (hi : i < K) : f (L i) ω ≤ a :=
    stoppedValue_lowerCrossingTime (hL i hi).ne
  have hhigh (i : ℕ) (hi : i < K) : b ≤ f (H i) ω := by
    have hne := (hH i hi).ne
    dsimp only [H] at hne ⊢
    rw [hindex i hi] at hne ⊢
    exact stoppedValue_upperCrossingTime hne
  have hsep (i j : ℕ) (hij : i < j) (hj : j < K) : H j < L i := by
    have hi : i < K := hij.trans hj
    have hpos : 0 < K - 1 - i := by omega
    have heq : K - 1 - i = (K - 1 - i - 1) + 1 := by omega
    have hne := (hL i hi).ne
    dsimp only [L] at hne ⊢
    rw [heq] at hne ⊢
    exact (upperCrossingTime_mono (show K - j ≤ (K - 1 - i - 1) + 1 by omega)).trans_lt
      (upperCrossingTime_lt_lowerCrossingTime hab hne)
  -- Read the original crossing pairs in the opposite order.
  apply le_upcrossingsBefore_of_crossing_sequence _ ω hcd K N
    (fun i => N - 1 - H i) (fun i => N - 1 - L i)
  · intro i hi
    have := hLH i hi
    omega
  · intro i hi
    omega
  · intro i hi
    have hiN := hH i hi
    have heq : N - 1 - (N - 1 - H i) = H i := by omega
    rw [heq]
    have := hhigh i hi
    linarith only [this, hc]
  · intro i hi
    have hiN := hL i hi
    have heq : N - 1 - (N - 1 - L i) = L i := by omega
    rw [heq]
    have := hlow i hi
    linarith only [this, hd]
  · intro i j hij hj
    have := hsep i j hij hj
    have := hL i (hij.trans hj)
    omega

/-- Conditional expectations on decreasing fields have finitely many upcrossings
almost surely. This applies Doob's estimate to finite reversed martingales, as
needed for Dynkin's Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem ae_upcrossings_condExp_lt_top_of_antitone {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : Antitone ℱ) (hℱ_le : ∀ n, ℱ n ≤ m0) (f : Ω → ℝ)
    (a b : ℝ) (hab : a < b) :
    ∀ᵐ ω ∂P, upcrossings a b (fun n => P[f|ℱ n]) ω < ∞ := by
  let X : ℕ → Ω → ℝ := fun n => P[f|ℱ n]
  let c : ℝ := -(2 * b + a) / 3
  let d : ℝ := -(b + 2 * a) / 3
  have hc : -b < c := by dsimp only [c]; linarith only [hab]
  have hd : d < -a := by dsimp only [d]; linarith only [hab]
  have hcd : c < d := by dsimp only [c, d]; linarith only [hab]
  have hpos : 0 < d - c := sub_pos.mpr hcd
  -- Use the ambient constant filtration only for measurability of crossings.
  have hX : StronglyAdapted (Filtration.const ℕ m0 le_rfl) X :=
    fun n => stronglyMeasurable_condExp.mono (hℱ_le n)
  have hXI (N : ℕ) : Integrable (fun ω => (upcrossingsBefore a b X N ω : ℝ)) P :=
    hX.integrable_upcrossingsBefore hab
  -- Each finite reversed conditional-expectation process is a martingale.
  have hbound (N : ℕ) : (∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂P) ≤
      (∫ ω, (-X 0 ω - c)⁺ ∂P) / (d - c) := by
    let ℛ : Filtration ℕ m0 :=
      ⟨fun k => ℱ (N - 1 - k), fun _ _ hij => hℱ (Nat.sub_le_sub_left hij _),
        fun k => hℱ_le (N - 1 - k)⟩
    have hrev : Martingale (fun k ω => -X (N - 1 - k) ω) ℛ P :=
      (martingale_condExp f ℛ P).neg
    have hcount : (∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂P) ≤
        ∫ ω, (upcrossingsBefore c d (fun k ω => -X (N - 1 - k) ω) N ω : ℝ) ∂P :=
      integral_mono (hXI N) (hrev.stronglyAdapted.integrable_upcrossingsBefore hcd)
        (fun ω => Nat.cast_le.mpr (upcrossingsBefore_le_reverse_neg X ω hab hc hd hcd N))
    have hdoob := hrev.submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part c d N
    have hterminal : N - 1 - N = 0 := by omega
    simp only [hterminal] at hdoob
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hcount hpos.le).trans hdoob
  -- Monotone convergence turns the uniform finite-horizon bound into an
  -- integrable total number of upcrossings.
  have hfinite : (∫⁻ ω, upcrossings a b X ω ∂P) < ∞ := by
    have hle : (∫⁻ ω, upcrossings a b X ω ∂P) ≤
        ENNReal.ofReal ((∫ ω, (-X 0 ω - c)⁺ ∂P) / (d - c)) := by
      simp only [upcrossings]
      rw [lintegral_iSup']
      · refine iSup_le fun N => ?_
        have hcast := lintegral_coe_eq_integral
          (fun ω => (upcrossingsBefore a b X N ω : ℝ≥0)) (hXI N)
        simp only [ENNReal.coe_natCast, NNReal.coe_natCast] at hcast
        rw [hcast]
        exact ENNReal.ofReal_le_ofReal (hbound N)
      · exact fun n => measurable_from_top.comp_aemeasurable
          (hX.measurable_upcrossingsBefore hab).aemeasurable
      · filter_upwards with ω N M hNM
        exact Nat.cast_le.mpr (upcrossingsBefore_mono hab hNM ω)
    exact hle.trans_lt ENNReal.ofReal_lt_top
  exact ae_lt_top (hX.measurable_upcrossings hab) hfinite.ne

/-- Conditional expectations of an integrable real function on decreasing σ-algebras
converge in L¹ to the conditional expectation on their intersection.
This is the standard L¹ companion to the almost-sure reverse martingale limit used
in Dynkin's Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem tendsto_eLpNorm_condExp_of_antitone_integrable {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : Antitone ℱ) (hℱ_le : ∀ n, ℱ n ≤ m0) (f : Ω → ℝ) (hf : Integrable f P) :
    Tendsto (fun n => eLpNorm (P[f|ℱ n] - P[f|⨅ n, ℱ n]) 1 P) atTop (𝓝 0) := by
  -- Approximate in L¹ by a simple function, which belongs to L².
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let δ : ℝ≥0∞ := ε / 2 / 2
  have hδ : δ ≠ 0 := by
    dsimp only [δ]
    simp only [ne_eq, ENNReal.div_eq_zero_iff, ENNReal.ofNat_ne_top, or_false]
    exact hε.ne'
  obtain ⟨g, hfg, hg⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top hδ
  have hg2 : MemLp (g : Ω → ℝ) 2 P := g.memLp_of_isFiniteMeasure 2 P
  have hlim := tendsto_eLpNorm_condExp_of_antitone_of_memLp_two P ℱ hℱ hℱ_le g hg2
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hlim δ (pos_iff_ne_zero.mpr hδ)
  -- Conditional expectation contracts both approximation errors uniformly.
  have hcontract (m : MeasurableSpace Ω) :
      eLpNorm (P[f|m] - P[g|m]) 1 P ≤ eLpNorm (f - ⇑g) 1 P := by
    rw [← eLpNorm_congr_ae (condExp_sub hf (hg.integrable le_rfl) m)]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  refine ⟨N, fun n hn => ?_⟩
  have hsplit : P[f|ℱ n] - P[f|⨅ n, ℱ n] =
      (P[f|ℱ n] - P[g|ℱ n]) + (P[g|ℱ n] - P[g|⨅ n, ℱ n]) +
      (P[g|⨅ n, ℱ n] - P[f|⨅ n, ℱ n]) := by abel
  have hlast : eLpNorm (P[g|⨅ n, ℱ n] - P[f|⨅ n, ℱ n]) 1 P ≤ δ := by
    rw [eLpNorm_sub_comm]
    exact (hcontract _).trans hfg.le
  -- Sum the two contraction bounds and the square-integrable convergence bound.
  calc
    eLpNorm (P[f|ℱ n] - P[f|⨅ n, ℱ n]) 1 P
        ≤ (eLpNorm (P[f|ℱ n] - P[g|ℱ n]) 1 P +
          eLpNorm (P[g|ℱ n] - P[g|⨅ n, ℱ n]) 1 P) +
          eLpNorm (P[g|⨅ n, ℱ n] - P[f|⨅ n, ℱ n]) 1 P := by
      rw [hsplit]
      exact (eLpNorm_add_le le_rfl).trans
        (add_le_add (eLpNorm_add_le le_rfl) le_rfl)
    _ ≤ δ + δ + δ := add_le_add (add_le_add ((hcontract _).trans hfg.le) (hN n hn)) hlast
    _ ≤ (δ + δ) + (δ + δ) := add_le_add le_rfl le_self_add
    _ = ε := by dsimp only [δ]; rw [ENNReal.add_halves, ENNReal.add_halves]

end ExtremeDecomposition
