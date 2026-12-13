module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Walsh.Defs
import GreensCDRP.Walsh.IntegralUnique
import GreensCDRP.Walsh.ElementaryCovariance
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Existence and uniqueness of the Walsh integral

The integral is built as in Walsh 1986, Theorem 2.5: on finite sums of elementary integrands
`Y 1_{(a,b] × B}` it is `Σ Y W(1_{(a,b] × B})`, which preserves inner products by the covariance
identity; it extends to the closure `𝒫₂` as a linear isometry. The shared uniqueness theorem
`walshIntegral_unique` identifies any two integrals agreeing on the elementary integrands.

Formal linear combinations `c : S →₀ ℝ` of the elementary set `S` are sent to
`𝒫₂` by `e = Finsupp.linearCombination ℝ (inclusion)` (dense range, by
`denseRange_inclusion_walshDomain`) and to `L²(ℙ)` by `f = Finsupp.linearCombination ℝ j`, with
`j x = Y_x W(1_{R_x})` for chosen data of `x`. Covariance gives `‖f c‖ = ‖e c‖`, so
`J = f.extendOfIsometry` exists; the defining property holds for any data of an elementary
integrand, because two data of the same class give noise values at distance zero; uniqueness is
`DenseRange.equalizer`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

/-- Two families with the same Gram matrix give linear combinations of the same norm. -/
private lemma norm_linearCombination_eq_of_inner_eq {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u : ι → E)
    (v : ι → F) (h : ∀ i j, inner ℝ (u i) (u j) = inner ℝ (v i) (v j)) (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ u c‖ = ‖Finsupp.linearCombination ℝ v c‖ := by
  have key : inner ℝ (Finsupp.linearCombination ℝ u c) (Finsupp.linearCombination ℝ u c) =
      inner ℝ (Finsupp.linearCombination ℝ v c) (Finsupp.linearCombination ℝ v c) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at key
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

/-- The noise values of two elementary integrands have the inner product of the integrands. -/
private lemma inner_toLp_noise_eq_inner_toLp_indicator {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (Y Y' : Ω → ℝ) (a b a' b' : ℝ) (B B' : Set ℝ)
    (hR : MeasurableSet (Set.Ioc a b ×ˢ B)) (hR' : MeasurableSet (Set.Ioc a' b' ×ˢ B'))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ⊤)
    (hRf' : (volume : Measure (ℝ × ℝ)) (Set.Ioc a' b' ×ˢ B') ≠ ⊤)
    (ha : s ≤ a) (ha' : s ≤ a') (hY : Measurable[G a ha] Y) (hY' : Measurable[G a' ha'] Y')
    (hY2 : MemLp Y 2 P) (hY2' : MemLp Y' 2 P) :
    inner ℝ ((memLp_two_mul_noise_indicator P W hW s G hG Y a b B hR hRf ha hY hY2).toLp _)
        ((memLp_two_mul_noise_indicator P W hW s G hG Y' a' b' B' hR' hRf' ha' hY'
          hY2').toLp _) =
      inner ℝ ((memLp_two_mul_indicator P Y hY2 _ hR hRf).toLp _)
        ((memLp_two_mul_indicator P Y' hY2' _ hR' hRf').toLp _) := by
  rw [L2.inner_def, L2.inner_def]
  have e1 : ∫ ω, inner ℝ
      (((memLp_two_mul_noise_indicator P W hW s G hG Y a b B hR hRf ha hY hY2).toLp _ :
        Lp ℝ 2 P) ω)
      (((memLp_two_mul_noise_indicator P W hW s G hG Y' a' b' B' hR' hRf' ha' hY'
        hY2').toLp _ : Lp ℝ 2 P) ω) ∂P =
      ∫ ω, (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω) *
        (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp
        (memLp_two_mul_noise_indicator P W hW s G hG Y a b B hR hRf ha hY hY2),
      MemLp.coeFn_toLp
        (memLp_two_mul_noise_indicator P W hW s G hG Y' a' b' B' hR' hRf' ha' hY' hY2')]
      with ω h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
  have e2 : ∫ q, inner ℝ
      (((memLp_two_mul_indicator P Y hY2 _ hR hRf).toLp _ :
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) q)
      (((memLp_two_mul_indicator P Y' hY2' _ hR' hRf').toLp _ :
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) q) ∂(P.prod (volume : Measure (ℝ × ℝ))) =
      ∫ q, (Y' q.1 * (Set.Ioc a' b' ×ˢ B').indicator (fun _ => (1 : ℝ)) q.2) *
        (Y q.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) q.2)
        ∂(P.prod (volume : Measure (ℝ × ℝ))) := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_mul_indicator P Y hY2 _ hR hRf),
      MemLp.coeFn_toLp (memLp_two_mul_indicator P Y' hY2' _ hR' hRf')] with q h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
  rw [e1, e2, (integrable_and_integral_elementary_mul_elementary P W hW s G hG Y' Y a' b' a b
      B' B hR' hR hRf' hRf ha' ha hY' hY hY2' hY2).2.2,
    (integrable_and_integral_prod_elementary_mul_elementary P Y' Y a' b' a b B' B hR' hR hRf'
      hY2' hY2).2.2]

/-- For a white noise `W` on a probability space, every `s ∈ ℝ` and every filtration `G`
compatible with `W` from `s`, exactly one linear isometry `J : 𝒫₂ → L²(Ω)` is the Walsh integral:
it sends every elementary integrand `Y 1_{(a,b] × B}` to `Y · W(1_{(a,b] × B})` almost surely
(Walsh 1986, Theorem 2.5). -/
theorem existsUnique_isWalshIntegral_of_isNoiseCompatible :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
      ∃! J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P, IsWalshIntegral P W s G J := by
  intro Ω _ P _ W hW s G hG
  -- Data of each elementary integrand.
  have hdata : ∀ x : walshElementaryIntegrands P s G 2, ∃ (a b : ℝ) (has : s ≤ a) (B : Set ℝ)
      (Y : Ω → ℝ), a < b ∧ MeasurableSet B ∧ volume B ≠ ⊤ ∧ Measurable[G a has] Y ∧
        MemLp Y 2 P ∧
        ((x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
            fun z => Y z.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2 :=
    fun x => mem_walshElementarySet_iff.1 x.2
  choose a b has B Y hab hB hBf hYG hY hX using hdata
  have hR : ∀ x, MeasurableSet (Set.Ioc (a x) (b x) ×ˢ B x) :=
    fun x => measurableSet_Ioc.prod (hB x)
  have hRf : ∀ x, (volume : Measure (ℝ × ℝ)) (Set.Ioc (a x) (b x) ×ˢ B x) ≠ ⊤ :=
    fun x => volume_Ioc_prod_ne_top (a x) (b x) (hBf x)
  have hXeq : ∀ x : walshElementaryIntegrands P s G 2,
      (x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
        (memLp_two_mul_indicator P (Y x) (hY x) _ (hR x) (hRf x)).toLp _ :=
    fun x => Lp.ext ((hX x).trans (MemLp.coeFn_toLp _).symm)
  -- The integral on generators.
  obtain ⟨j, hj⟩ : ∃ j : walshElementaryIntegrands P s G 2 → Lp ℝ 2 P, ∀ x, j x =
      (memLp_two_mul_noise_indicator P W hW s G hG (Y x) (a x) (b x) (B x) (hR x) (hRf x)
        (has x) (hYG x) (hY x)).toLp _ := ⟨_, fun _ => rfl⟩
  have hinner : ∀ x y, inner ℝ (j x) (j y) =
      inner ℝ (x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        (y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
    intro x y
    rw [hj x, hj y, inner_toLp_noise_eq_inner_toLp_indicator P W hW s G hG (Y x) (Y y) (a x)
      (b x) (a y) (b y) (B x) (B y) (hR x) (hR y) (hRf x) (hRf y) (has x) (has y) (hYG x)
      (hYG y) (hY x) (hY y), ← hXeq x, ← hXeq y]
  -- The inclusion of generators into the domain, and its linear extension.
  obtain ⟨v, hv⟩ : ∃ v : walshElementaryIntegrands P s G 2 → walshDomain P s G,
      ∀ x, (v x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = x :=
    ⟨fun x => ⟨x.1, walshElementarySet_subset_walshDomain P s G x.2⟩, fun _ => rfl⟩
  have hvcoe : ∀ c : walshElementaryIntegrands P s G 2 →₀ ℝ,
      ((Finsupp.linearCombination ℝ v c : walshDomain P s G) :
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
      Finsupp.linearCombination ℝ
        (fun x : walshElementaryIntegrands P s G 2 => (x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
        c := by
    intro c
    have hsv : ⇑(walshDomain P s G).subtype ∘ v =
        fun x : walshElementaryIntegrands P s G 2 => (x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :=
      funext fun x => hv x
    rw [← Submodule.subtype_apply, Finsupp.apply_linearCombination, hsv]
  have hnorm : ∀ c, ‖Finsupp.linearCombination ℝ j c‖ = ‖Finsupp.linearCombination ℝ v c‖ := by
    intro c
    rw [← Submodule.norm_coe (Finsupp.linearCombination ℝ v c), hvcoe c]
    exact norm_linearCombination_eq_of_inner_eq _ _ hinner c
  have hdense : DenseRange (Finsupp.linearCombination ℝ v) := by
    refine Dense.mono ?_ (denseRange_inclusion_walshDomain P s G)
    rintro _ ⟨y, rfl⟩
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 y.2
    refine ⟨l, Subtype.ext ?_⟩
    rw [hvcoe l]
    exact hl
  -- Existence: the isometric extension satisfies the defining property.
  have hJ : IsWalshIntegral P W s G
      ((Finsupp.linearCombination ℝ j).extendOfIsometry hdense hnorm) := by
    intro X a' b' has' B' Y' hR' hRf' hab' hYG' hY' hX'
    obtain ⟨x, hx⟩ : ∃ x : walshElementaryIntegrands P s G 2,
        (x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = X :=
      ⟨⟨X, mem_walshElementarySet_of_ae_eq P s G 2 X a' b' has' B' Y' hR' hRf' hab' hYG' hY'
        hX'⟩, rfl⟩
    have hXv : X = Finsupp.linearCombination ℝ v (Finsupp.single x 1) := by
      rw [Finsupp.linearCombination_single, one_smul]
      exact Subtype.ext ((hv x).trans hx).symm
    have hX'eq : (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
        (memLp_two_mul_indicator P Y' hY' _ hR' hRf').toLp _ :=
      Lp.ext (hX'.trans (MemLp.coeFn_toLp _).symm)
    have i1 : inner ℝ (j x) (j x) = inner ℝ (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
      rw [hinner, hx]
    obtain ⟨w, hw⟩ : ∃ w : Lp ℝ 2 P, w = (memLp_two_mul_noise_indicator P W hW s G hG Y' a' b'
        B' hR' hRf' has' hYG' hY').toLp _ := ⟨_, rfl⟩
    have i2 : inner ℝ (j x) w = inner ℝ (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
      rw [hj x, hw, inner_toLp_noise_eq_inner_toLp_indicator P W hW s G hG (Y x) Y' (a x) (b x)
        a' b' (B x) B' (hR x) hR' (hRf x) hRf' (has x) has' (hYG x) hYG' (hY x) hY', ← hXeq x,
        hx, ← hX'eq]
    have i3 : inner ℝ w w = inner ℝ (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) := by
      rw [hw, inner_toLp_noise_eq_inner_toLp_indicator P W hW s G hG Y' Y' a' b' a' b' B' B' hR'
        hR' hRf' hRf' has' has' hYG' hYG' hY' hY', ← hX'eq]
    have hsq := norm_sub_sq_real (j x) w
    rw [← real_inner_self_eq_norm_sq (j x), ← real_inner_self_eq_norm_sq w, i1, i2, i3] at hsq
    have h0 : ‖j x - w‖ ^ 2 = 0 := by
      rw [hsq]
      ring
    have hjX := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
    rw [hXv, LinearMap.extendOfIsometry_eq, Finsupp.linearCombination_single, one_smul, hjX, hw]
    exact MemLp.coeFn_toLp _
  -- Uniqueness follows from agreement on the dense elementary span.
  exact ⟨_, hJ, fun J hJ' => walshIntegral_unique P W s G J _ hJ' hJ⟩

end GreensCDRP

end
