module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.MeasureTheory.BoxDensity
import GreensCDRP.Noise.Isonormal
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

/-!
# The Walsh integral has mean zero and extends the white noise

Interface of helper item W7 (Run 035 plan revision 2.1, §4.2, row W7). Let `W` be a white noise
and `J` a Walsh integral from time `s` (`IsWalshIntegral`).
* For a filtration `G` compatible with `W` from `s`, `𝔼[J X] = 0` for every `X ∈ 𝒫₂`: each
  elementary integral `Y W(1_{(a,b] × B})` has mean `𝔼[Y] 𝔼[W(1_{(a,b] × B})] = 0`, since `Y` is
  `G_a`-measurable and `G_a` is independent of the noise after `a`; then by linearity and
  continuity of `X ↦ 𝔼[J X]`.
* A deterministic `h ∈ L²(ℝ²)` vanishing on `(-∞, s] × ℝ` lies in `𝒫₂` (as the class of
  `(ω, (r, z)) ↦ h(r, z)`) and `J h = W(h)` almost surely: on rectangles inside `(s, ∞) × ℝ` this
  is the defining property with `Y = 1`; the rectangles span a dense subspace of the `L²`
  functions vanishing off `(s, ∞) × ℝ` (X1b), and both sides are continuous in `h`, the right side
  through the isonormal isometry of the noise (H1a).
The adaptedness clause of the plan row is omitted (plan §4.0, fixed optional clauses).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `𝔼[Y W(1_{(a,b] × B})] = 0` for `Y` measurable for `G_a`. -/
private lemma integral_mul_noise_indicator_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ) (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞) (hY : Measurable[G a has] Y) :
    ∫ ω, Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω ∂P = 0 := by
  have hg : indicatorConstLp 2 hR hRf (1 : ℝ) ∈
      timeBandL2 (a : EReal) ⊤ (EReal.coe_lt_top a) :=
    Noise.indicatorConstLp_mem_timeBandL2 _ hR hRf fun p hp =>
      ⟨EReal.coe_le_coe_iff.2 (Set.mem_prod.1 hp).1.1.le, le_top⟩
  have hind : IndepFun Y (W (indicatorConstLp 2 hR hRf (1 : ℝ))) P :=
    (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le (hG.2.2.2 a has) hY.comap_le
        (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ _ hg).comap_le)
  rw [hind.integral_fun_mul_eq_mul_integral (hY.mono (hG.1 a has) le_rfl).aestronglyMeasurable
    (hW.1 _).aestronglyMeasurable, (hW.2.2.1 _).2, mul_zero]

/-- W7 (i): the Walsh integral has mean zero. For a white noise `W`, a filtration `G` compatible
with `W` from `s` and a Walsh integral `J`, every `J X` with `X ∈ 𝒫₂` is integrable and
`𝔼[J X] = 0` (`sec:setting`). -/
theorem integrable_and_integral_walsh_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J)
    (X : walshDomain P s G) :
    Integrable (J X : Ω → ℝ) P ∧ ∫ ω, (J X : Ω → ℝ) ω ∂P = 0 := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  refine ⟨(Lp.memLp (J X)).integrable one_le_two, ?_⟩
  have hint : ∀ f : Lp ℝ 2 P, ∫ ω, (f : Ω → ℝ) ω ∂P =
      inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)) f := by
    intro f
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  have hspan : ∀ (Z : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
      (hZ : Z ∈ Submodule.span ℝ (walshElementaryIntegrands P s G 2)),
      inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ))
        (J ⟨Z, span_walshElementarySet_le_walshDomain P s G hZ⟩) = 0 := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, has, B, Y, hab, hB, hBf, hYG, hY, hx'⟩ := hx
      have hR : MeasurableSet (Set.Ioc a b ×ˢ B) := measurableSet_Ioc.prod hB
      have hRf := volume_Ioc_prod_ne_top a b hBf
      rw [← hint, integral_congr_ae (hJ _ a b has B Y hR hRf hab hYG hY hx')]
      exact integral_mul_noise_indicator_eq_zero P W hW s G hG a b has B Y hR hRf hYG
    | zero =>
      have h0 : (⟨0, span_walshElementarySet_le_walshDomain P s G (Submodule.zero_mem _)⟩ :
          walshDomain P s G) = 0 := rfl
      rw [h0, map_zero, inner_zero_right]
    | add x y hx hy ihx ihy =>
      have hxy : (⟨x + y, span_walshElementarySet_le_walshDomain P s G
          (Submodule.add_mem _ hx hy)⟩ : walshDomain P s G) =
          ⟨x, span_walshElementarySet_le_walshDomain P s G hx⟩ +
            ⟨y, span_walshElementarySet_le_walshDomain P s G hy⟩ := rfl
      rw [hxy, map_add, inner_add_right, ihx, ihy, add_zero]
    | smul c x hx ih =>
      have hcx : (⟨c • x, span_walshElementarySet_le_walshDomain P s G
          (Submodule.smul_mem _ c hx)⟩ : walshDomain P s G) =
          c • (⟨x, span_walshElementarySet_le_walshDomain P s G hx⟩ : walshDomain P s G) := rfl
      rw [hcx, map_smul, real_inner_smul_right, ih, mul_zero]
  have hφ : (fun Z : walshDomain P s G =>
      inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ))
        (J Z)) = fun _ => (0 : ℝ) :=
    (denseRange_inclusion_walshDomain P s G).equalizer
      (continuous_const.inner J.continuous) continuous_const
      (funext fun z => hspan z.1 z.2)
  rw [hint]
  exact congrFun hφ X

/-- W7 (ii): deterministic integrands. For a white noise `W` and a Walsh integral `J` from `s`,
every `h ∈ L²(ℝ²)` vanishing almost everywhere on `{(r, z) : r ≤ s}` gives an element `X ∈ 𝒫₂`
equal to `(ω, (r, z)) ↦ h(r, z)`, with `J X = W(h)` almost surely (`sec:setting`). -/
theorem exists_walshDomain_ae_eq_and_walsh_ae_eq_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W s G J) (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hh : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.1 ≤ s → h q = 0) :
    ∃ X : walshDomain P s G,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] (fun p => (h : ℝ × ℝ → ℝ) p.2) ∧
        (J X : Ω → ℝ) =ᵐ[P] W h := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  obtain ⟨Φ, -, -, hΦ⟩ := exists_isonormal_linearIsometry P W hW
  have hsnd : MeasurePreserving (Prod.snd : Ω × (ℝ × ℝ) → ℝ × ℝ)
      (P.prod (volume : Measure (ℝ × ℝ))) volume := measurePreserving_snd
  obtain ⟨L, hL⟩ : ∃ L : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ]
      Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      L = Lp.compMeasurePreservingₗᵢ ℝ Prod.snd hsnd := ⟨_, rfl⟩
  have hLcoe : ∀ g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      ((L g : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun p => (g : ℝ × ℝ → ℝ) p.2 := by
    intro g
    rw [hL]
    exact Lp.coeFn_compMeasurePreserving g hsnd
  -- The good `h`: a closed submodule.
  let S : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :=
    { carrier := {g | ∃ X : walshDomain P s G,
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = L g ∧ J X = Φ g}
      add_mem' := by
        rintro g g' ⟨X, hX, hXJ⟩ ⟨X', hX', hXJ'⟩
        exact ⟨X + X', by rw [Submodule.coe_add, hX, hX', map_add], by
          rw [map_add, hXJ, hXJ', map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero]; rfl, by rw [map_zero, map_zero]⟩
      smul_mem' := by
        rintro c g ⟨X, hX, hXJ⟩
        exact ⟨c • X, by rw [Submodule.coe_smul, hX, map_smul], by
          rw [map_smul, hXJ, map_smul]⟩ }
  have hS_closed : IsClosed (S : Set (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) := by
    refine isClosed_of_closure_subset fun g hg => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hg
    choose X hXL hXJ using hu
    have hLlim : Filter.Tendsto (fun n => L (u n)) Filter.atTop (nhds (L g)) :=
      (L.continuous.tendsto g).comp hlim
    have hmem : L g ∈ walshDomain P s G :=
      (isClosed_walshDomain P s G).mem_of_tendsto hLlim
        (Filter.Eventually.of_forall fun n => by rw [← hXL n]; exact (X n).2)
    refine ⟨⟨L g, hmem⟩, rfl, ?_⟩
    have hXlim : Filter.Tendsto X Filter.atTop (nhds ⟨L g, hmem⟩) := by
      rw [tendsto_subtype_rng]
      simpa only [hXL] using hLlim
    have h1 : Filter.Tendsto (fun n => J (X n)) Filter.atTop (nhds (J ⟨L g, hmem⟩)) :=
      (J.continuous.tendsto _).comp hXlim
    have h2 : Filter.Tendsto (fun n => Φ (u n)) Filter.atTop (nhds (Φ g)) :=
      (Φ.continuous.tendsto g).comp hlim
    exact tendsto_nhds_unique (h1.congr hXJ) h2
  -- The rectangles inside `(s, ∞) × ℝ` are good.
  have hgen : {g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) |
      ∃ a b : ℝ × ℝ, Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2 ⊆ Set.Ioi s ×ˢ Set.univ ∧
        (g : ℝ × ℝ → ℝ) =ᵐ[volume]
          (Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2).indicator (fun _ => (1 : ℝ))} ⊆ S := by
    rintro g ⟨a, b, hsub, hg⟩
    by_cases hne : a.1 < b.1 ∧ a.2 < b.2
    · have has : s ≤ a.1 := by
        by_contra hlt
        push Not at hlt
        have hm : (min s b.1, b.2) ∈ Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2 :=
          ⟨⟨lt_min hlt hne.1, min_le_right _ _⟩, ⟨hne.2, le_rfl⟩⟩
        exact (lt_irrefl s) ((hsub hm).1.trans_le (min_le_left _ _))
      have hR : MeasurableSet (Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2) :=
        measurableSet_Ioc.prod measurableSet_Ioc
      have hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2) ≠ ∞ :=
        volume_Ioc_prod_ne_top a.1 b.1 measure_Ioc_lt_top.ne
      have hgind : g = indicatorConstLp 2 hR hRf (1 : ℝ) :=
        Lp.ext (hg.trans indicatorConstLp_coeFn.symm)
      have hY : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const 1
      obtain ⟨X, hX⟩ : ∃ X : walshDomain P s G,
          (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
            (memLp_two_mul_indicator P (fun _ : Ω => (1 : ℝ)) hY _ hR hRf).toLp _ :=
        ⟨⟨_, toLp_mem_walshDomain P s G a.1 b.1 has (Set.Ioc a.2 b.2) (fun _ => (1 : ℝ))
          hR hRf hne.1 measurable_const hY⟩, rfl⟩
      have hXcoe : ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] fun p => (fun _ : Ω => (1 : ℝ)) p.1 *
            (Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2).indicator (fun _ => (1 : ℝ)) p.2 := by
        rw [hX]
        exact MemLp.coeFn_toLp _
      refine ⟨X, ?_, ?_⟩
      · refine Lp.ext ?_
        filter_upwards [hXcoe, hLcoe g, hsnd.quasiMeasurePreserving.ae_eq_comp hg]
          with p h1 h2 h3
        rw [h1, h2, one_mul]
        exact h3.symm
      · refine Lp.ext ?_
        filter_upwards [hJ X a.1 b.1 has (Set.Ioc a.2 b.2) (fun _ => (1 : ℝ)) hR hRf hne.1
            measurable_const hY hXcoe, hΦ g] with ω h1 h2
        rw [h1, h2, one_mul, hgind]
    · have hempty : Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2 = ∅ := by
        rw [Set.prod_eq_empty_iff, Set.Ioc_eq_empty_iff, Set.Ioc_eq_empty_iff]
        by_contra hc
        push Not at hc
        exact hne hc
      have hg0 : g = 0 := by
        refine Lp.ext (hg.trans ?_)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with q hq
        rw [hq, hempty, Set.indicator_empty, Pi.zero_apply]
      rw [hg0]
      exact S.zero_mem
  have hmem : h ∈ S := by
    have hcl := mem_topologicalClosure_span_rect_indicator (Set.Ioi s ×ˢ Set.univ)
      (isOpen_Ioi.prod isOpen_univ) h (by
        filter_upwards [hh] with q hq hqO
        exact hq (not_lt.1 fun hlt => hqO ⟨hlt, Set.mem_univ _⟩))
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hgen) hS_closed hcl
  obtain ⟨X, hXL, hXJ⟩ := hmem
  refine ⟨X, ?_, ?_⟩
  · rw [hXL]
    exact hLcoe h
  · rw [hXJ]
    exact hΦ h

end GreensCDRP

end
