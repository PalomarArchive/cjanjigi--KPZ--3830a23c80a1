module

public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
import GreensCDRP.Convergence.PartitionKernel
import GreensCDRP.MeasureTheory.VagueProduct
import GreensCDRP.MeasureTheory.WeightedVagueConvergence
import GreensCDRP.MeasureTheory.TightFiniteMeasureConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# Weighted product measures of the Green kernel

On a tail with bounded times and temperatures and a uniform positive time gap, Gaussian domination
gives tight weighted product measures. Compactly supported tests identify their limit, including
zero limit measures (L23), and total masses converge (`prop:conv:part`).
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped CompactlySupported ENNReal NNReal

/-- On a tail with bounded times and temperatures and a uniform positive time gap, Gaussian
domination gives tight weighted product measures. Compactly supported tests identify their limit,
including zero limit measures (L23), and total masses converge (`prop:conv:part`). -/
theorem measurePartition_tendsto_of_uniform_gap (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (s t β : ℝ) (h : s < t) (sn tn βn : ℕ → ℝ) (hn : ∀ n, sn n < tn n)
    (hs : Tendsto sn atTop (𝓝 s)) (ht : Tendsto tn atTop (𝓝 t))
    (hβ : Tendsto βn atTop (𝓝 β)) (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ)
    (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ) (T B d a : ℝ) (hd : 0 < d)
    (hbox : ∀ n, sn n ∈ Icc (-T) T ∧ tn n ∈ Icc (-T) T ∧ βn n ∈ Icc (-B) B)
    (hgap : ∀ n, d ≤ tn n - sn n ∧ a ≤ 1 / (2 * (tn n - sn n)))
    (hg : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
      (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)|)) atTop (𝓝 0))
    (C : ℝ) (hC : 0 < C)
    (hpoly : ∀ n x y, z (⟨(sn n, y, tn n, x), (hn n).le⟩, βn n) ≤
      C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (D : ℝ≥0∞) (hD : D < ∞)
    (hw : ∀ n, (∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) ≤ D) :
    measureToMeasurePartitionFunction z β s t h μ ζ < ∞ ∧
    Tendsto (fun n => (measureToMeasurePartitionFunction z (βn n) (sn n) (tn n) (hn n)
      (μn n) (ζn n)).toReal) atTop (𝓝 (measureToMeasurePartitionFunction z β s t h μ ζ).toReal) := by
  have := hμ.1
  have := hζ.1
  have : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  have : ∀ n, IsLocallyFiniteMeasure (ζn n) := hζ.2.1
  -- Form product measures and their Green-kernel weights.
  let m (n : ℕ) := (ζn n).prod (μn n)
  let m₀ := ζ.prod μ
  let w (n : ℕ) (p : ℝ × ℝ) :=
    heat (tn n - sn n) (p.1 - p.2) * z (⟨(sn n, p.2, tn n, p.1), (hn n).le⟩, βn n)
  let w₀ (p : ℝ × ℝ) := heat (t - s) (p.1 - p.2) * z (⟨(s, p.2, t, p.1), h.le⟩, β)
  let g (p : ℝ × ℝ) := (1 + |p.1| ^ (4 : ℝ) + |p.2| ^ (4 : ℝ)) *
    Real.exp (-(a * (p.1 - p.2) ^ 2))
  let H : ℝ := (Real.sqrt (2 * Real.pi * d))⁻¹
  have hH : 0 < H := by dsimp only [H]; positivity
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop (disch := positivity)
  have hw_cont (n : ℕ) : Continuous (w n) :=
    continuous_heat_mul_rnField_space z _ _ _ (hn n)
  have hw₀_cont : Continuous w₀ := continuous_heat_mul_rnField_space z s t β h
  have hgD (n : ℕ) : (∫⁻ p, ENNReal.ofReal (g p) ∂m n) ≤ D := by
    rw [lintegral_prod _ hg_cont.measurable.ennreal_ofReal.aemeasurable]
    exact hw n
  have hmono (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ)
      (hzc : z (⟨(sn n, p.2, tn n, p.1), (hn n).le⟩, βn n) ≤
        c * (1 + |p.1| ^ (4 : ℝ) + |p.2| ^ (4 : ℝ))) :
      ENNReal.ofReal (w n p) ≤ ENNReal.ofReal (H * c) * ENNReal.ofReal (g p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hheat := heat_le_gaussian_weight_of_gap hd (hgap n).1 (hgap n).2 (p.1 - p.2)
    have hheat0 : 0 ≤ heat (tn n - sn n) (p.1 - p.2) := by
      rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr (hn n))), mul_one]
      positivity
    calc
      _ ≤ heat (tn n - sn n) (p.1 - p.2) *
        (c * (1 + |p.1| ^ (4 : ℝ) + |p.2| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hzc hheat0
      _ ≤ (H * Real.exp (-(a * (p.1 - p.2) ^ 2))) *
        (c * (1 + |p.1| ^ (4 : ℝ) + |p.2| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hheat (by positivity)
      _ = _ := by dsimp only [g]; ring
  -- Gaussian domination bounds the total masses uniformly.
  let cap : ℝ≥0∞ := ENNReal.ofReal (H * C) * D
  have hcap : cap < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  have htot (n : ℕ) : (∫⁻ p, ENNReal.ofReal (w n p) ∂m n) ≤ cap := by
    apply (lintegral_mono fun p => hmono n C hC.le p (hpoly n p.1 p.2)).trans
    rw [lintegral_const_mul _ hg_cont.measurable.ennreal_ofReal]
    exact mul_le_mul_right (hgD n) _
  let νn (n : ℕ) : FiniteMeasure (ℝ × ℝ) :=
    ⟨(m n).withDensity (fun p => ENNReal.ofReal (w n p)),
      isFiniteMeasure_withDensity ((htot n).trans_lt hcap).ne⟩
  let ν := m₀.withDensity (fun p => ENNReal.ofReal (w₀ p))
  have hnν (n : ℕ) : (νn n : Measure (ℝ × ℝ)) =
      (m n).withDensity (fun p => ENNReal.ofReal (w n p)) := rfl
  have hmass (n : ℕ) : (νn n).mass ≤ cap.toNNReal := by
    simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_def, hnν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.toNNReal_mono hcap.ne (htot n)
  -- Subquartic field growth makes the weighted mass outside compact boxes small.
  have htight (ε : ℝ≥0) (hε : 0 < ε) :
      ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n, νn n Kᶜ ≤ ε := by
    let η : ℝ := (ε : ℝ) / (H * D.toReal + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨M, _, hM⟩ := rnField_abs_le_small_poly_outside_box z T B hg η hη
    let K := Icc (-M) M ×ˢ Icc (-M) M
    refine ⟨K, isCompact_Icc.prod isCompact_Icc, fun n => ?_⟩
    have hK : MeasurableSet Kᶜ := (measurableSet_Icc.prod measurableSet_Icc).compl
    have hM' (p : ℝ × ℝ) (hp : p ∈ Kᶜ) : M ≤ max |p.1| |p.2| := by
      by_contra hle
      have hlt := lt_of_not_ge hle
      exact hp ⟨abs_le.mp ((le_max_left _ _).trans hlt.le),
        abs_le.mp ((le_max_right _ _).trans hlt.le)⟩
    have htail : (νn n : Measure (ℝ × ℝ)) Kᶜ ≤ ENNReal.ofReal (H * η) * D := by
      rw [hnν, withDensity_apply _ hK]
      calc
        _ ≤ ∫⁻ p in Kᶜ, ENNReal.ofReal (H * η) * ENNReal.ofReal (g p) ∂m n := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hK] with p hp
          apply hmono n η hη.le p
          exact (le_abs_self _).trans (hM _ _ _ _ _ (hn n).le
            (hbox n).1 (hbox n).2.1 (hbox n).2.2 (hM' p hp))
        _ = ENNReal.ofReal (H * η) * ∫⁻ p in Kᶜ, ENNReal.ofReal (g p) ∂m n := by
          rw [lintegral_const_mul _ hg_cont.measurable.ennreal_ofReal]
        _ ≤ ENNReal.ofReal (H * η) * D := by
          exact mul_le_mul_right ((setLIntegral_le_lintegral Kᶜ (fun p => ENNReal.ofReal (g p))).trans (hgD n)) _
    have hε' : ENNReal.ofReal (H * η) * D ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hD.ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = η * (H * D.toReal) := by ring
        _ ≤ η * (H * D.toReal + 1) := by gcongr; linarith
        _ = (ε : ℝ) := by dsimp only [η]; field_simp
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact htail.trans hε'
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hw₀_cont
  -- Vague product convergence and local uniform kernel convergence identify compact tests.
  have hv (f : C_c(ℝ × ℝ, ℝ)) : Tendsto (fun n => ∫ p, f p ∂(νn n : Measure (ℝ × ℝ)))
      atTop (𝓝 (∫ p, f p ∂ν)) :=
    tendsto_integral_withDensity_of_locally_uniform
      (fun g => (tendsto_integral_prod_of_tendstoVaguely hζ hμ g).2.2) hw_cont hw₀_cont
      (tendstoUniformlyOn_heat_mul_rnField z s t β h sn tn βn hn hs ht hβ) f
  -- Tightness upgrades compact-test convergence to convergence of finite measures.
  obtain ⟨ν₀, hν₀, hν⟩ := tendsto_finiteMeasure_of_tight_of_compactlySupported cap.toNNReal
    hmass htight hv
  -- Identify total masses with partition functions and pass to their real values.
  have ht_eq : ∀ n, (νn n : Measure (ℝ × ℝ)) univ =
      measureToMeasurePartitionFunction z (βn n) (sn n) (tn n) (hn n) (μn n) (ζn n) := by
    intro n
    rw [hnν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ (hw_cont n).measurable.ennreal_ofReal.aemeasurable]
    rfl
  have h_eq : (ν₀ : Measure (ℝ × ℝ)) univ = measureToMeasurePartitionFunction z β s t h μ ζ := by
    rw [hν₀, show ν = m₀.withDensity (fun p => ENNReal.ofReal (w₀ p)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hw₀_cont.measurable.ennreal_ofReal.aemeasurable]
    rfl
  refine ⟨h_eq ▸ measure_lt_top (ν₀ : Measure (ℝ × ℝ)) univ, ?_⟩
  have hmasslim := NNReal.continuous_coe.continuousAt.tendsto.comp hν.mass
  simpa only [Function.comp_def, FiniteMeasure.mass, FiniteMeasure.coeFn_def,
    ENNReal.coe_toNNReal_eq_toReal, ht_eq, h_eq] using hmasslim

end GreensCDRP
end
