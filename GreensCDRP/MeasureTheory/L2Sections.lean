module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# X2a: sections of `L²(μ ⊗ ν)` functions

Interface of helper item X2a (Run 035 plan, revision 2.1, §4.3). For `F ∈ L²(μ ⊗ ν)` (s-finite
`μ`, `ν`) and its sections `F_y = F(·, y)` along the second factor:
- almost every section lies in `L²(μ)`;
- `‖F‖² = ∫ ‖F_y‖² ν(dy)`, in `ENNReal`;
- convergence in `L²(μ ⊗ ν)` gives, along a subsequence, convergence of the sections in `L²(μ)`
  for `ν`-almost every `y`.

The statements are about the representative `⇑F`, which is measurable on `α × β`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

private theorem section_identity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (hf : StronglyMeasurable f) :
    ∫⁻ y, eLpNorm (fun u => f (u, y)) 2 μ ^ 2 ∂ν = eLpNorm f 2 (μ.prod ν) ^ 2 := by
  have he (y : β) : eLpNorm (fun u => f (u, y)) 2 μ ^ 2 = ∫⁻ u, ‖f (u, y)‖ₑ ^ 2 ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat, Function.comp_def] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  simp_rw [he]
  have heprod : eLpNorm f 2 (μ.prod ν) ^ 2 = ∫⁻ q, ‖f q‖ₑ ^ 2 ∂(μ.prod ν) := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable
  rw [heprod]
  exact (lintegral_prod_symm' _ (hf.measurable.enorm.pow_const 2)).symm

private theorem section_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ) (hf : StronglyMeasurable f) :
    Measurable (fun y => eLpNorm (fun u => f (u, y)) 2 μ ^ 2) := by
  have he (y : β) : eLpNorm (fun u => f (u, y)) 2 μ ^ 2 = ∫⁻ u, ‖f (u, y)‖ₑ ^ 2 ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat, Function.comp_def] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  simp_rw [he]
  exact (hf.measurable.enorm.pow_const 2).lintegral_prod_left'

/-- X2a (i). Almost every section of `F ∈ L²(μ ⊗ ν)` lies in `L²(μ)`. -/
theorem ae_memLp_two_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (F : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun u => (F : α × β → ℝ) (u, y)) 2 μ := by
  have hi := section_identity μ ν (F : α × β → ℝ) (Lp.stronglyMeasurable F)
  have hfin : (∫⁻ y, eLpNorm (fun u => (F : α × β → ℝ) (u, y)) 2 μ ^ 2 ∂ν) ≠ ⊤ := by
    rw [hi]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top F)
  filter_upwards [ae_lt_top (section_measurable μ _ (Lp.stronglyMeasurable F)) hfin] with y hy
  change eLpNorm (fun u => (F : α × β → ℝ) (u, y)) 2 μ < ⊤
  by_contra hn
  have ht : eLpNorm (fun u => (F : α × β → ℝ) (u, y)) 2 μ = ⊤ := top_unique (not_lt.mp hn)
  simp [ht] at hy

/-- X2a (ii). `‖F‖² = ∫ ‖F(·, y)‖² ν(dy)`, in `ENNReal`. -/
theorem lintegral_eLpNorm_section_sq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (F : Lp ℝ 2 (μ.prod ν)) :
    ∫⁻ y, eLpNorm (fun u => (F : α × β → ℝ) (u, y)) 2 μ ^ 2 ∂ν =
      eLpNorm (F : α × β → ℝ) 2 (μ.prod ν) ^ 2 := by
  exact section_identity μ ν (F : α × β → ℝ) (Lp.stronglyMeasurable F)

/-- X2a (iii). If `G_n → F` in `L²(μ ⊗ ν)`, then along a subsequence the sections converge in
`L²(μ)` for `ν`-almost every `y`. -/
theorem exists_subseq_ae_tendsto_eLpNorm_section {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (G : ℕ → Lp ℝ 2 (μ.prod ν)) (F : Lp ℝ 2 (μ.prod ν)) (hG : Tendsto G atTop (𝓝 F)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂ν,
      Tendsto (fun n => eLpNorm (fun u => (G (φ n) : α × β → ℝ) (u, y) -
        (F : α × β → ℝ) (u, y)) 2 μ) atTop (𝓝 0) := by
  let f : ℕ → α × β → ℝ := fun n q => (G n : α × β → ℝ) q - (F : α × β → ℝ) q
  have hf (n : ℕ) : StronglyMeasurable (f n) := (Lp.stronglyMeasurable (G n)).sub (Lp.stronglyMeasurable F)
  let g : ℕ → β → ENNReal := fun n y => eLpNorm (fun u => f n (u, y)) 2 μ ^ 2
  have hg (n : ℕ) : Measurable (g n) := section_measurable μ (f n) (hf n)
  have hi (n : ℕ) : ∫⁻ y, g n y ∂ν = eLpNorm (f n) 2 (μ.prod ν) ^ 2 :=
    section_identity μ ν (f n) (hf n)
  have ht : Tendsto (fun n => ∫⁻ y, g n y ∂ν) atTop (𝓝 0) := by
    simp_rw [hi]
    have h := ENNReal.Tendsto.pow (n := 2) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' G F).mp hG)
    have he (n : ℕ) : (G n : α × β → ℝ) - (F : α × β → ℝ) = f n := by
      funext q
      exact Pi.sub_apply (G n : α × β → ℝ) (F : α × β → ℝ) q
    simp_rw [he] at h
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  obtain ⟨φ, hφ, hb⟩ := ht.subseq_mem
    (V := fun n => Set.Iio ((2⁻¹ : ENNReal) ^ n))
    (fun n => Iio_mem_nhds (bot_lt_iff_ne_bot.mpr (pow_ne_zero n (by norm_num))))
  have hs : (∫⁻ y, ∑' n, g (φ n) y ∂ν) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hg (φ n)).aemeasurable)]
    apply ne_of_lt
    calc
      ∑' n, ∫⁻ y, g (φ n) y ∂ν ≤ ∑' n, (2⁻¹ : ENNReal) ^ n :=
        ENNReal.tsum_le_tsum (fun n => (hb n).le)
      _ < ⊤ := by rw [ENNReal.tsum_geometric_two]; norm_num
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_lt_top (Measurable.tsum (fun n => hg (φ n))) hs] with y hy
  have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hr := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hz
  change Tendsto (fun n => (g (φ n) y) ^ ((2 : ℝ)⁻¹)) atTop
    (𝓝 ((0 : ENNReal) ^ ((2 : ℝ)⁻¹))) at hr
  have hroot (x : ENNReal) : (x ^ 2) ^ ((2 : ℝ)⁻¹) = x := by
    simpa only [Nat.cast_ofNat] using ENNReal.pow_rpow_inv_natCast (by decide : (2 : ℕ) ≠ 0) x
  simpa only [g, hroot,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), f] using hr

end GreensCDRP

end
