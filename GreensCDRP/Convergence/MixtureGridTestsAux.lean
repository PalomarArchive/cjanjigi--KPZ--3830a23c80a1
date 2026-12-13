module

public import GreensCDRP.MeasureTheory.VagueProduct
public import GreensCDRP.MeasureTheory.WeightedVagueConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic

/-!
# Compactly supported numerator tests for CDRP mixtures

The compact-test step of `prop:conv:weak`, with the endpoint orientation of L22.
The signed version below uses the accepted locally uniform weighted convergence
result separately on the positive and negative parts.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped CompactlySupported ENNReal

/-- In `prop:conv:weak`, a continuous temperature-dependent test supported in one
compact endpoint set can be integrated along vaguely converging endpoint measures. -/
theorem tendsto_integral_prod_compact_parameter
    {μn ζn : ℕ → Measure ℝ} {μ ζ : Measure ℝ}
    (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ)
    {βn : ℕ → ℝ} {β : ℝ} (hβ : Tendsto βn atTop (𝓝 β))
    (F : ℝ → ℝ × ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hzero : ∀ b q, q ∉ K → F b q = 0) :
    (∀ n, Integrable (F (βn n)) ((μn n).prod (ζn n))) ∧
      Integrable (F β) (μ.prod ζ) ∧
      Tendsto (fun n => ∫ q, F (βn n) q ∂((μn n).prod (ζn n))) atTop
        (𝓝 (∫ q, F β q ∂(μ.prod ζ))) := by
  let : IsLocallyFiniteMeasure μ := hμ.1
  let : IsLocallyFiniteMeasure ζ := hζ.1
  let : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  let : ∀ n, IsLocallyFiniteMeasure (ζn n) := hζ.2.1
  have hcont (b : ℝ) : Continuous (F b) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hsupp (b : ℝ) : HasCompactSupport (F b) :=
    HasCompactSupport.intro hK (hzero b)
  refine ⟨fun n => (hcont _).integrable_of_hasCompactSupport (hsupp _),
    (hcont _).integrable_of_hasCompactSupport (hsupp _), ?_⟩
  -- Joint continuity gives uniform convergence on every compact endpoint set.
  have hunif (L : Set (ℝ × ℝ)) (hL : IsCompact L) :
      TendstoUniformlyOn (fun n => F (βn n)) (F β) atTop L := by
    let : CompactSpace L := isCompact_iff_compactSpace.mp hL
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have h := Continuous.tendstoUniformly (fun b (q : L) => F b q)
      (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) β
    exact fun U hU => hβ.eventually (h U hU)
  -- A fixed cutoff lets the accepted nonnegative-weight result handle signed tests.
  obtain ⟨a, ha, hac, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_univ (subset_univ K)
  let φ : C_c(ℝ × ℝ, ℝ) := ⟨a, hac⟩
  have hv (f : C_c(ℝ × ℝ, ℝ)) :=
    (tendsto_integral_prod_of_tendstoVaguely hμ hζ f).2.2
  have hpos := tendsto_integral_withDensity_of_locally_uniform hv
    (fun n => hcont (βn n)) (hcont β) hunif φ
  have hneg := tendsto_integral_withDensity_of_locally_uniform hv
    (fun n => (hcont (βn n)).neg) (hcont β).neg (fun L hL => (hunif L hL).neg) φ
  have hdensity (m : Measure (ℝ × ℝ)) (A : ℝ × ℝ → ℝ) (hA : Continuous A) :
      (∫ q, φ q ∂m.withDensity (fun q => ENNReal.ofReal (A q))) =
        ∫ q, max (A q) 0 * φ q ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul
      hA.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  have hrecombine (m : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure m] (b : ℝ) :
      (∫ q, φ q ∂m.withDensity (fun q => ENNReal.ofReal (F b q))) -
        (∫ q, φ q ∂m.withDensity (fun q => ENNReal.ofReal (-F b q))) =
      ∫ q, F b q ∂m := by
    rw [hdensity m (F b) (hcont b), hdensity m (fun q => -F b q) (hcont b).neg]
    have hposint : Integrable (fun q => max (F b q) 0 * φ q) m :=
      (((hcont b).max continuous_const).mul φ.continuous
        |>.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    have hnegint : Integrable (fun q => max (-F b q) 0 * φ q) m :=
      (((hcont b).neg.max continuous_const).mul φ.continuous
        |>.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    rw [← integral_sub hposint hnegint]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
      by_cases hq : q ∈ K
      · rw [show φ q = 1 from ha hq, mul_one]
      · rw [hzero b q hq, zero_mul]
  simpa only [Pi.neg_apply, hrecombine] using hpos.sub hneg

end GreensCDRP
