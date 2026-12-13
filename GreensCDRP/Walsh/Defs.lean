module

public import GreensCDRP.Frozen.Assumptions.WalshDomain
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Walsh integrands and their moment seminorms

The stochastic-integration objects of CDRP `eq:genmild` and Walsh 1986, Theorem 2.5:
elementary integrands, their closed linear span `𝒫₂`, and the dense inclusion used to
extend the integral. The definitions of `walshElementaryIntegrands` and `walshDomain` are frozen;
the lemmas here expose their membership and closure properties.

The square of Chen–Dalang's `M, p` seminorm (2015, (3.1)) integrates the squared section
`Lᵖ` seminorms over time and space. It depends only on the `L²(ℙ ⊗ dr dz)` class and takes
values in `ℝ≥0∞`, so the formulas also cover infinite seminorms.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-! ### The `M, p` norm -/

/-- The square of the `M, p` norm (Chen–Dalang 2015, (3.1)): `‖X‖²_{M,p} = ∫∫ ‖X(·, r, z)‖²_{L^p(ℙ)}
dr dz`, in
`ℝ≥0∞`, for `X ∈ L²(ℙ ⊗ dr dz)`, with the section `ω ↦ X(ω, (r, z))` taken of the
representative `⇑X`. It is `∞` unless almost every section lies in `L^p(ℙ)` and the integral
is finite; for `p = 0` it is `0` (Mathlib's `eLpNorm` convention). -/
noncomputable def walshMNormSq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : ℝ≥0∞ :=
  ∫⁻ q, eLpNorm (fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q)) p P ^ 2 ∂(volume : Measure (ℝ × ℝ))

/-- Unfolding of `walshMNormSq` (Chen–Dalang 2015, (3.1)). -/
theorem walshMNormSq_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p X =
      ∫⁻ q, eLpNorm (fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q)) p P ^ 2
        ∂(volume : Measure (ℝ × ℝ)) := rfl

/-- Every section `ω ↦ X(ω, q)` of the representative `⇑X` is strongly measurable, so the
`eLpNorm` in `walshMNormSq` never takes its value `∞` for non-measurable functions (Chen–Dalang
2015, (3.1)). -/
theorem stronglyMeasurable_walshSection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (q : ℝ × ℝ) :
    StronglyMeasurable fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q) :=
  (Lp.stronglyMeasurable X).comp_measurable measurable_prodMk_right

/-- For finite `p`, the integrand `q ↦ ‖X(·, q)‖_p` of `walshMNormSq` is measurable, so the
lower integral is an honest Lebesgue integral (Chen–Dalang 2015, (3.1)). -/
theorem measurable_eLpNorm_walshSection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] {p : ℝ≥0∞} (hp : p ≠ ∞) (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    Measurable fun q : ℝ × ℝ => eLpNorm (fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q)) p P := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [eLpNorm_exponent_zero (stronglyMeasurable_walshSection P X _).aestronglyMeasurable]
    exact measurable_const
  · have h : (fun q : ℝ × ℝ => eLpNorm (fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q)) p P) =
        fun q => (∫⁻ ω, ‖(X : Ω × (ℝ × ℝ) → ℝ) (ω, q)‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) :=
      funext fun q => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
        (stronglyMeasurable_walshSection P X q).aestronglyMeasurable
    rw [h]
    exact (Measurable.lintegral_prod_left'
      ((Lp.stronglyMeasurable X).measurable.enorm.pow_const _)).pow_const _

/-- `walshMNormSq` depends only on the class of `X`: it can be computed from any function `f`
equal to `⇑X` almost everywhere on `Ω × ℝ²` (Chen–Dalang 2015, (3.1)). -/
theorem walshMNormSq_congr_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (p : ℝ≥0∞) (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (f : Ω × (ℝ × ℝ) → ℝ)
    (hf : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] f) :
    walshMNormSq P p X =
      ∫⁻ q, eLpNorm (fun ω => f (ω, q)) p P ^ 2 ∂(volume : Measure (ℝ × ℝ)) := by
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := P)).quasiMeasurePreserving.ae hf
  have h := Measure.ae_ae_of_ae_prod hswap
  refine lintegral_congr_ae ?_
  filter_upwards [h] with q hq
  have hq' : (fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω => f (ω, q) := hq
  rw [eLpNorm_congr_ae hq']

/-- Negating an integrand preserves its `M, p` seminorm square
(Chen–Dalang 2015, (3.1); CDRP `lem:xymoment`, `lem:thmoment`). -/
theorem walshMNormSq_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (p : ℝ≥0∞) (Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p (-Y) = walshMNormSq P p Y := by
  -- Compute from the negative representative before taking section seminorms.
  rw [walshMNormSq_congr_ae P p (-Y) (fun z => -(Y : Ω × (ℝ × ℝ) → ℝ) z) (Lp.coeFn_neg Y),
    walshMNormSq_eq]
  refine lintegral_congr fun q => ?_
  rw [show (fun ω => -(Y : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =
      -fun ω => (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q) from rfl, eLpNorm_neg]

/-- On a probability space `walshMNormSq P p X` increases with `p`
(Chen–Dalang 2015, (3.1): `𝒫₂ ⊇ 𝒫_p ⊇ 𝒫_q` for `2 ≤ p ≤ q`). -/
theorem walshMNormSq_mono_exponent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p p' : ℝ≥0∞} (hpp' : p ≤ p')
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p X ≤ walshMNormSq P p' X := by
  refine lintegral_mono fun q => ?_
  gcongr
  exact eLpNorm_le_eLpNorm_of_exponent_le hpp'

/-- `‖Y 1_R‖²_{M,p} = ‖Y‖²_p |R|`: the `M, p` norm of a class equal to
`(ω, q) ↦ Y(ω) 1_R(q)`, for a Borel set `R ⊆ ℝ²` (Chen–Dalang 2015, (3.1)). -/
theorem walshMNormSq_of_ae_eq_mul_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ℝ≥0∞) (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (Y : Ω → ℝ)
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R)
    (hX : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun z => Y z.1 * R.indicator (fun _ => (1 : ℝ)) z.2) :
    walshMNormSq P p X = eLpNorm Y p P ^ 2 * (volume : Measure (ℝ × ℝ)) R := by
  rw [walshMNormSq_congr_ae P p X _ hX]
  have h : ∀ q : ℝ × ℝ,
      eLpNorm (fun ω => Y ω * R.indicator (fun _ => (1 : ℝ)) q) p P ^ 2 =
        R.indicator (fun _ => eLpNorm Y p P ^ 2) q := by
    intro q
    by_cases hq : q ∈ R
    · simp [Set.indicator_of_mem hq]
    · simp [Set.indicator_of_notMem hq]
  simp_rw [h]
  exact lintegral_indicator_const hR _

/-! ### Elementary integrands -/

/-- A cell `(a, b] × B` with `volume B < ∞` has finite Lebesgue measure: the hypothesis `hRf`
of `IsWalshIntegral` from the data of `walshElementaryIntegrands` (Walsh 1986, Theorem 2.5). -/
theorem volume_Ioc_prod_ne_top (a b : ℝ) {B : Set ℝ} (hBf : volume B ≠ ∞) :
    (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) hBf

/-- `(ω, q) ↦ Y(ω) 1_R(q)` is in `L²(ℙ ⊗ dr dz)` when `Y ∈ L²(ℙ)` and `R` is a Borel set of
finite measure (Walsh 1986, Theorem 2.5). -/
theorem memLp_two_mul_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (hY : MemLp Y 2 P) (R : Set (ℝ × ℝ)) (hR : MeasurableSet R)
    (hRf : (volume : Measure (ℝ × ℝ)) R ≠ ∞) :
    MemLp (fun z : Ω × (ℝ × ℝ) => Y z.1 * R.indicator (fun _ => (1 : ℝ)) z.2) 2
      (P.prod (volume : Measure (ℝ × ℝ))) := by
  have hm : AEStronglyMeasurable
      (fun z : Ω × (ℝ × ℝ) => Y z.1 * R.indicator (fun _ => (1 : ℝ)) z.2)
      (P.prod (volume : Measure (ℝ × ℝ))) :=
    (hY.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((measurable_const.indicator hR).comp measurable_snd).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have h : (fun z : Ω × (ℝ × ℝ) => (Y z.1 * R.indicator (fun _ => (1 : ℝ)) z.2) ^ 2) =
      fun z => Y z.1 ^ 2 * R.indicator (fun _ => (1 : ℝ)) z.2 := by
    funext z
    by_cases hz : z.2 ∈ R
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  rw [h]
  exact hY.integrable_sq.mul_prod ((integrableOn_const hRf).integrable_indicator hR)

/-- Unfolding of membership in the frozen `walshElementaryIntegrands` (Walsh 1986, (2.6)). -/
theorem mem_walshElementarySet_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℝ}
    {G : (t : ℝ) → s ≤ t → MeasurableSpace Ω} {q : ℝ≥0∞}
    {X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))} :
    X ∈ walshElementaryIntegrands P s G q ↔
      ∃ (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ), a < b ∧ MeasurableSet B ∧
        volume B ≠ ∞ ∧ Measurable[G a has] Y ∧ MemLp Y q P ∧
        (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
          fun z => Y z.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2 :=
  Iff.rfl

/-- A class equal to `Y 1_{(a,b] × B}` lies in `walshElementaryIntegrands P s G q`, from hypotheses in
the form of the clause of `IsWalshIntegral` (cell proofs `hR`, `hRf` and `a < b`) (Walsh 1986,
Theorem 2.5). -/
theorem mem_walshElementarySet_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (q : ℝ≥0∞)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (a b : ℝ) (has : s ≤ a) (B : Set ℝ)
    (Y : Ω → ℝ) (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞) (hab : a < b)
    (hYG : Measurable[G a has] Y) (hYq : MemLp Y q P)
    (hX : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun z => Y z.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2) :
    X ∈ walshElementaryIntegrands P s G q := by
  have hI : (Set.Ioc a b).Nonempty := Set.nonempty_Ioc.2 hab
  have hB : MeasurableSet B := by
    rcases measurableSet_prod.1 hR with h | h | h
    · exact h.2
    · exact absurd h hI.ne_empty
    · rw [h]
      exact MeasurableSet.empty
  have hBf : volume B ≠ ∞ := by
    intro h
    apply hRf
    rw [Measure.volume_eq_prod, Measure.prod_prod, h]
    exact ENNReal.mul_top (by simpa [Real.volume_Ioc] using hab)
  exact ⟨a, b, has, B, Y, hab, hB, hBf, hYG, hYq, hX⟩

/-- The class of `Y 1_{(a,b] × B}` (built by `memLp_two_mul_indicator`) lies in
`walshElementaryIntegrands P s G q` (Walsh 1986, Theorem 2.5). -/
theorem toLp_mem_walshElementarySet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (q : ℝ≥0∞) (a b : ℝ) (has : s ≤ a)
    (B : Set ℝ) (Y : Ω → ℝ) (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞) (hab : a < b)
    (hYG : Measurable[G a has] Y) (hYq : MemLp Y q P) (hY : MemLp Y 2 P) :
    (memLp_two_mul_indicator P Y hY _ hR hRf).toLp _ ∈ walshElementaryIntegrands P s G q :=
  mem_walshElementarySet_of_ae_eq P s G q _ a b has B Y hR hRf hab hYG hYq
    (MemLp.coeFn_toLp _)

/-- On a finite measure space the elementary integrands with coefficients in `L^{q'}` are
among those with coefficients in `L^q`, for `q ≤ q'` (Walsh 1986, Theorem 2.5). -/
theorem walshElementarySet_subset_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) {q q' : ℝ≥0∞}
    (hqq' : q ≤ q') : walshElementaryIntegrands P s G q' ⊆ walshElementaryIntegrands P s G q := by
  rintro X ⟨a, b, has, B, Y, hab, hB, hBf, hYG, hYq', hX⟩
  exact ⟨a, b, has, B, Y, hab, hB, hBf, hYG, hYq'.mono_exponent hqq', hX⟩

/-! ### The Walsh domain -/

/-- The Walsh domain `𝒫₂` is the closure of the span of the elementary integrands
(Walsh 1986, Theorem 2.5). -/
theorem coe_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    (walshDomain P s G : Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) =
      closure (Submodule.span ℝ (walshElementaryIntegrands P s G 2) :
        Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) :=
  Submodule.topologicalClosure_coe _

/-- The Walsh domain is closed in `L²(ℙ ⊗ dr dz)` (Walsh 1986, Theorem 2.5). -/
theorem isClosed_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    IsClosed (walshDomain P s G : Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) :=
  Submodule.isClosed_topologicalClosure _

/-- The Walsh domain is complete. Instance search does not unfold `walshDomain`, so a consumer
adds this with `have := completeSpace_walshDomain P s G` (Walsh 1986, Theorem 2.5). -/
theorem completeSpace_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) : CompleteSpace (walshDomain P s G) :=
  (isClosed_walshDomain P s G).completeSpace_coe

/-- Finite sums of elementary integrands lie in the Walsh domain (Walsh 1986, Theorem 2.5). -/
theorem span_walshElementarySet_le_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    Submodule.span ℝ (walshElementaryIntegrands P s G 2) ≤ walshDomain P s G :=
  Submodule.le_topologicalClosure _

/-- Elementary integrands lie in the Walsh domain (Walsh 1986, Theorem 2.5). -/
theorem walshElementarySet_subset_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    walshElementaryIntegrands P s G 2 ⊆ walshDomain P s G :=
  Submodule.subset_span.trans (span_walshElementarySet_le_walshDomain P s G)

/-- On a finite measure space, finite sums of elementary integrands with coefficients in `L^q`,
`q ≥ 2`, lie in the Walsh domain (Chen–Dalang 2015, (3.1): `𝒫₂ ⊇ 𝒫_q`). -/
theorem span_walshElementarySet_le_walshDomain_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    {q : ℝ≥0∞} (hq : 2 ≤ q) :
    Submodule.span ℝ (walshElementaryIntegrands P s G q) ≤ walshDomain P s G :=
  (Submodule.span_mono (walshElementarySet_subset_of_le P s G hq)).trans
    (span_walshElementarySet_le_walshDomain P s G)

/-- The Walsh domain is the smallest closed submodule containing the elementary integrands (Walsh
1986, Theorem 2.5). -/
theorem walshDomain_le_of_isClosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (D : Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
    (hD : IsClosed (D : Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
    (hE : walshElementaryIntegrands P s G 2 ⊆ D) : walshDomain P s G ≤ D :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hE) hD

/-- The span of the elementary integrands is dense in the Walsh domain: the density input of
the extension of the integral from elementary sums (Run 035 plan r2.1, W6) (Walsh 1986, Theorem
2.5). -/
theorem denseRange_inclusion_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) :
    DenseRange (Submodule.inclusion (span_walshElementarySet_le_walshDomain P s G)) :=
  (denseRange_inclusion_iff (span_walshElementarySet_le_walshDomain P s G)).2
    (coe_walshDomain P s G).ge

/-- A class equal to `Y 1_{(a,b] × B}` lies in the Walsh domain, from hypotheses in the form of
the clause of `IsWalshIntegral` (Walsh 1986, Theorem 2.5). -/
theorem mem_walshDomain_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (a b : ℝ) (has : s ≤ a) (B : Set ℝ) (Y : Ω → ℝ) (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞) (hab : a < b)
    (hYG : Measurable[G a has] Y) (hY : MemLp Y 2 P)
    (hX : (X : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
      fun z => Y z.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) z.2) :
    X ∈ walshDomain P s G :=
  walshElementarySet_subset_walshDomain P s G
    (mem_walshElementarySet_of_ae_eq P s G 2 X a b has B Y hR hRf hab hYG hY hX)

/-- The class of `Y 1_{(a,b] × B}` (built by `memLp_two_mul_indicator`) lies in the Walsh
domain (Walsh 1986, Theorem 2.5). -/
theorem toLp_mem_walshDomain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (a b : ℝ) (has : s ≤ a) (B : Set ℝ)
    (Y : Ω → ℝ) (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞) (hab : a < b)
    (hYG : Measurable[G a has] Y) (hY : MemLp Y 2 P) :
    (memLp_two_mul_indicator P Y hY _ hR hRf).toLp _ ∈ walshDomain P s G :=
  walshElementarySet_subset_walshDomain P s G
    (toLp_mem_walshElementarySet P s G 2 a b has B Y hR hRf hab hYG hY hY)

end GreensCDRP

end
