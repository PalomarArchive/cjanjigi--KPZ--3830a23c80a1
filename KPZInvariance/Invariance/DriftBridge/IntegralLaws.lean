module

public import KPZInvariance.Invariance.DriftBridge.FiniteLawLimits
public import PathLaws.Measure.RationalRiemannSums
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Spatial integration of finite-dimensional laws, [BI-7.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZInvariance

private theorem bounded_integral_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (f g : Ω → ℝ → Fin n → ℝ)
    (hfc : ∀ ω i, Continuous (fun y => f ω y i))
    (hgc : ∀ ω i, Continuous (fun y => g ω y i))
    (hfm : ∀ y i, Measurable (fun ω => f ω y i))
    (hgm : ∀ y i, Measurable (fun ω => g ω y i))
    (hfinite : ∀ (k : ℕ) (y : Fin k → ℝ),
      IdentDistrib (fun ω j i => f ω (y j) i)
        (fun ω j i => g ω (y j) i) P P)
    (a b : ℝ) (hab : a < b) :
    Measurable (fun ω i => ∫ y in a..b, f ω y i) ∧
    Measurable (fun ω i => ∫ y in a..b, g ω y i) ∧
    IdentDistrib (fun ω i => ∫ y in a..b, f ω y i)
      (fun ω i => ∫ y in a..b, g ω y i) P P := by
  let y (k : ℕ) (j : Fin (k + 1)) : ℝ := a + (b - a) / (k + 1 : ℕ) * j
  let R (h : Ω → ℝ → Fin n → ℝ) (k : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
    (b - a) / (k + 1 : ℕ) * ∑ j : Fin (k + 1), h ω (y k j) i
  have hRm (h : Ω → ℝ → Fin n → ℝ)
      (hm : ∀ y i, Measurable (fun ω => h ω y i)) (k : ℕ) : Measurable (R h k) := by
    exact measurable_pi_iff.mpr fun i => measurable_const.mul
      (Finset.measurable_sum _ fun j _ => hm (y k j) i)
  have hRt (h : Ω → ℝ → Fin n → ℝ)
      (hc : ∀ ω i, Continuous (fun y => h ω y i)) (ω : Ω) :
      Tendsto (fun k => R h k ω) atTop (𝓝 (fun i => ∫ y in a..b, h ω y i)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he (k : ℕ) : R h k ω i = (b - a) / (k + 1 : ℕ) *
        ∑ j ∈ Finset.range (k + 1), h ω (a + (b - a) / (k + 1 : ℕ) * j) i :=
      congrArg (fun z : ℝ => (b - a) / (k + 1 : ℕ) * z)
        (Fin.sum_univ_eq_sum_range
          (fun j : ℕ => h ω (a + (b - a) / (k + 1 : ℕ) * j) i) (k + 1))
    exact (PathLaws.uniform_left_sums_tendsto (fun y => h ω y i) (hc ω i) a b hab).2.congr
      (fun k => (he k).symm)
  -- The mesh limit also supplies measurability of every bounded integral.
  have hIf : Measurable (fun ω i => ∫ y in a..b, f ω y i) :=
    measurable_of_tendsto_metrizable (hRm f hfm) (tendsto_pi_nhds.mpr (hRt f hfc))
  have hIg : Measurable (fun ω i => ∫ y in a..b, g ω y i) :=
    measurable_of_tendsto_metrizable (hRm g hgm) (tendsto_pi_nhds.mpr (hRt g hgc))
  have hRlaw (k : ℕ) : IdentDistrib (R f k) (R g k) P P := by
    exact (hfinite (k + 1) (y k)).comp (measurable_pi_iff.mpr fun i =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply i).comp (measurable_pi_apply j)))
  -- Refine the mesh on this fixed bounded interval before exhausting the line.
  exact ⟨hIf, hIg, identDistrib_of_ae_tendsto_fin P n (R f) (R g) _ _
    (hRm f hfm) (hRm g hgm) hIf hIg hRlaw
    (Filter.Eventually.of_forall (hRt f hfc)) (Filter.Eventually.of_forall (hRt g hgc))⟩

/-- Equal finite evaluation laws of continuous spatial integrands imply equal
laws of their integrable finite families of whole-line integrals. The proof
first refines bounded-interval meshes, then exhausts the line, as in [BI-7.2]. -/
theorem integral_fin_family_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (f g : Ω → ℝ → Fin n → ℝ) (X Y : Ω → Fin n → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hfc : ∀ ω i, Continuous (fun y => f ω y i))
    (hgc : ∀ ω i, Continuous (fun y => g ω y i))
    (hfm : ∀ y i, Measurable (fun ω => f ω y i))
    (hgm : ∀ y i, Measurable (fun ω => g ω y i))
    (hfinite : ∀ (k : ℕ) (y : Fin k → ℝ),
      IdentDistrib (fun ω j i => f ω (y j) i)
        (fun ω j i => g ω (y j) i) P P)
    (hx : ∀ᵐ ω ∂P, ∀ i,
      Integrable (fun y => f ω y i) (volume : Measure ℝ) ∧ X ω i = ∫ y, f ω y i)
    (hy : ∀ᵐ ω ∂P, ∀ i,
      Integrable (fun y => g ω y i) (volume : Measure ℝ) ∧ Y ω i = ∫ y, g ω y i) :
    IdentDistrib X Y P P := by
  let a (m : ℕ) : ℝ := -((m : ℝ) + 1)
  let b (m : ℕ) : ℝ := (m : ℝ) + 1
  have hab (m : ℕ) : a m < b m := by
    dsimp only [a, b]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hbounded (m : ℕ) := bounded_integral_law P n f g hfc hgc hfm hgm hfinite
    (a m) (b m) (hab m)
  have hb : Tendsto b atTop atTop := tendsto_atTop_add_const_right atTop 1
    tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop atBot := tendsto_neg_atTop_atBot.comp hb
  -- Pathwise integrability gives the second limit without probability moments.
  have hxf : ∀ᵐ ω ∂P, Tendsto (fun m i => ∫ y in a m..b m, f ω y i) atTop (𝓝 (X ω)) := by
    filter_upwards [hx] with ω hω
    apply tendsto_pi_nhds.mpr
    intro i
    rw [(hω i).2]
    exact intervalIntegral_tendsto_integral (hω i).1 ha hb
  have hyg : ∀ᵐ ω ∂P, Tendsto (fun m i => ∫ y in a m..b m, g ω y i) atTop (𝓝 (Y ω)) := by
    filter_upwards [hy] with ω hω
    apply tendsto_pi_nhds.mpr
    intro i
    rw [(hω i).2]
    exact intervalIntegral_tendsto_integral (hω i).1 ha hb
  exact identDistrib_of_ae_tendsto_fin P n _ _ X Y
    (fun m => (hbounded m).1) (fun m => (hbounded m).2.1) hX hY
    (fun m => (hbounded m).2.2) hxf hyg

end KPZInvariance
