module

public import KPZErgodicity.AppendixB.LatticeShape
public import KPZErgodicity.AppendixB.CellControl
public import KPZErgodicity.Frozen.AppendixB.CellMoment
public import KPZErgodicity.Frozen.AppendixB.ShapeErrorSup
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import KPZErgodicity.AppendixB.Provider.IntegrableEdges

/-! The anchored lattice-to-continuum comparison in Appendix B, `lm:Bus54`. -/

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-- The supplied spatial norm controls the product norm, as used in the
rounding step of Appendix B, `lm:Bus54`. -/
theorem spatial_norm_controls_product {d : ℕ} (hd : 0 < d) (ν : SpatialNorm d) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ≤ K * ν.val x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc : Continuous ν.val :=
    continuousOn_univ.mp (ν.val.convexOn.continuousOn isOpen_univ)
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Space d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hun : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
  have hpos : 0 < ν.val u := by
    refine lt_of_le_of_ne (apply_nonneg ν.val u) ?_
    intro h
    have hz := ν.property u h.symm
    rw [hz, norm_zero] at hun
    exact zero_ne_one hun
  refine ⟨(ν.val u)⁻¹, inv_pos.mpr hpos, fun x => ?_⟩
  by_cases hx : x = 0
  · simp only [hx, norm_zero, map_zero, mul_zero, le_refl]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv := hmin (by simpa only [Metric.mem_sphere, dist_zero_right] using
    (norm_smul_inv_norm (𝕜 := ℝ) hx))
  change ν.val u ≤ ν.val ((‖x‖⁻¹ : ℝ) • x) at hv
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at hv
  have hmul : ν.val u * ‖x‖ ≤ ν.val x := by
    simpa only [mul_comm] using (le_inv_mul_iff₀ hn).mp hv
  exact (le_inv_mul_iff₀ hpos).mpr hmul

/-- The supplied cell moment supplies a measurable finite majorant on the
approved cell; Appendix B, `sup b`. -/
theorem cell_moment_majorant
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (F : Ω → Space d → Space d → ℝ) (k : Lattice d)
    (hCell : cell_moment P F k) :
    ∃ H : Ω → ℝ, Measurable H ∧ (∀ ω, 0 ≤ H ω) ∧
      MemLp H (d : ℝ≥0∞) P ∧
      ∀ᵐ ω ∂P, ∀ x ∈ cell k, |F ω 0 x| ≤ H ω := by
  refine ⟨fun ω => (cellSup F k ω).toReal, hCell.1.ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, hCell.2.2, ?_⟩
  filter_upwards [hCell.2.1] with ω hω
  intro x hx
  have hb : ENNReal.ofReal |F ω 0 x| ≤ cellSup F k ω :=
    le_iSup_of_le ⟨x, hx⟩ le_rfl
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp hb

/-- Flooring a real endpoint retains a bounded fractional increment and
enlarges its lattice radius by at most one; Appendix B, `lm:Bus54`. -/
theorem floor_endpoint {d : ℕ} (x : Space d) :
    x ∈ cell (fun i => ⌊x i⌋) ∧
      ‖x - latticeCast (fun i => ⌊x i⌋)‖ ≤ 1 ∧
      ‖latticeCast (fun i => ⌊x i⌋)‖ ≤ ‖x‖ + 1 := by
  have hfrac : ‖x - latticeCast (fun i => ⌊x i⌋)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change ‖x i - (⌊x i⌋ : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (x i)]
  refine ⟨⟨fun i => Int.floor_le _, fun i => (Int.lt_floor_add_one _).le⟩, hfrac, ?_⟩
  calc
    _ = ‖x - (x - latticeCast (fun i => ⌊x i⌋))‖ := by rw [sub_sub_cancel]
    _ ≤ ‖x‖ + ‖x - latticeCast (fun i => ⌊x i⌋)‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + 1 := add_le_add le_rfl hfrac

/-- The lattice error, cell error, and fractional drift give the anchored
real-endpoint bound in Appendix B, `lm:Bus54`. -/
theorem anchored_real_error {d : ℕ}
    (f : Space d → Space d → ℝ) (m : Space d)
    (hadd : ∀ x y z, f x y + f y z = f x z)
    (hlat : ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ z : Lattice d,
        ‖latticeCast z‖ ≤ C * n →
        |f 0 (latticeCast z) - ∑ i, m i * (z i : ℝ)| ≤ ε * n)
    (hcell : ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ z : Lattice d,
        ‖latticeCast z‖ ≤ C * n → ∀ x ∈ cell z,
        |f (latticeCast z) x| ≤ ε * n) :
    ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ x : Space d,
        ‖x‖ ≤ C * n → |f 0 x - ∑ i, m i * x i| ≤ ε * n := by
  intro C hC ε hε
  obtain ⟨N₁, hN₁⟩ := hlat (C + 1) (by linarith only [hC]) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hcell (C + 1) (by linarith only [hC]) (ε / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((∑ i, |m i|) / (ε / 3))
  refine ⟨max N₁ (max N₂ N₃), fun n hn hn0 x hx => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hlarge : N₃ ≤ n := (le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hn)
  have hM : (∑ i, |m i|) ≤ ε / 3 * n := by
    have hlt := (div_lt_iff₀ (show 0 < ε / 3 by positivity)).mp hN₃
    have hle : (N₃ : ℝ) ≤ n := by exact_mod_cast hlarge
    nlinarith only [hlt, hle, hε]
  let z : Lattice d := fun i => ⌊x i⌋
  obtain ⟨hxcell, hfrac, hround⟩ := floor_endpoint x
  have hz : ‖latticeCast z‖ ≤ (C + 1) * n := by
    calc
      _ ≤ ‖x‖ + 1 := hround
      _ ≤ C * n + 1 := add_le_add hx le_rfl
      _ ≤ (C + 1) * n := by nlinarith only [hn1]
  have hl := hN₁ n ((le_max_left N₁ _).trans hn) hn0 z hz
  have hb := hN₂ n ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hn))
    hn0 z hz x hxcell
  -- The missing drift term is bounded by the coordinate l1 norm of m.
  have hm : |∑ i, m i * (x i - (z i : ℝ))| ≤ ∑ i, |m i| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    have hi : |x i - (z i : ℝ)| ≤ 1 := by
      have := norm_le_pi_norm (x - latticeCast z) i
      exact this.trans hfrac
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  have heq : f 0 x - ∑ i, m i * x i =
      (f 0 (latticeCast z) - ∑ i, m i * (z i : ℝ)) +
      f (latticeCast z) x - ∑ i, m i * (x i - (z i : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [hadd 0 (latticeCast z) x]
  rw [heq]
  calc
    _ ≤ |f 0 (latticeCast z) - ∑ i, m i * (z i : ℝ)| +
        |f (latticeCast z) x| + |∑ i, m i * (x i - (z i : ℝ))| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε / 3 * n + ε / 3 * n + ε / 3 * n :=
      add_le_add (add_le_add hl hb) (hm.trans hM)
    _ = ε * n := by ring

end KPZErgodicity.AppendixB


namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-- The lattice shape and cell control imply the continuum shape limit on
one measurable full event; Appendix B, `lm:Bus54`. -/
theorem cocycle_shape_provider {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P] (T : LatticeAction d Ω)
    (hT : generators_preserve P T) (ν : SpatialNorm d)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (p : ℝ) (hp : (d : ℝ) < p) (k : Lattice d)
    (hEdge : ∀ i, MemLp (edge F i) (ENNReal.ofReal p) P)
    (hCell : cell_moment P F k) :
    ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
      ∀ ω ∈ E, ∀ C : ℝ≥0, 0 < C →
        Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ *
          shapeErrorSup ν F (mF P T F (integrable_edges_provider P F hp hEdge) ω) ω
            (C * (n : ℝ≥0))) atTop (𝓝 0) :=
by
  classical
  -- First reduce every centered increment to the difference of two anchored errors.
  obtain ⟨A, hAm, hAP, hA⟩ := hF.2
  have hAa : ∀ᵐ ω ∂P, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hAP
  have hanchor (ω : Ω) (hω : ω ∈ A) (m x y : Space d) :
      F ω x y - ∑ i, m i * (y i - x i) =
        (F ω 0 y - ∑ i, m i * y i) - (F ω 0 x - ∑ i, m i * x i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [hA ω hω 0 x y]
  -- The independently proved lattice input supplies the anchored lattice estimate.
  have hlat := ae_uniform_sublinear_lattice_error hd P T hT F hF hCov p hp hEdge
  -- Extract the finite measurable cell bound and lower the edge moment.
  obtain ⟨H, hHm, hH0, hHi, hbound⟩ := cell_moment_majorant P F k hCell
  have hed : ∀ i, MemLp (edge F i) (d : ℝ≥0∞) P := by
    intro i
    apply (hEdge i).mono_exponent
    simpa only [← ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hp.le
  have hcells := cell_majorant_sublinear hd P T hT F hF hCov k
    (lattice_sections_memLp P T hT F hF hCov _ hed) H hHm hH0 hHi hbound
  -- Keep every radius and tolerance on a single measurable full event.
  obtain ⟨E, hEa, hEm, hE⟩ := (hlat.and (hcells.and hAa)).exists_measurable_mem
  refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).1 hEa, ?_⟩
  intro ω hω C hC
  obtain ⟨K, hK, hnorm⟩ := spatial_norm_controls_product hd ν
  have hCpos : (0 : ℝ) < C := hC
  -- Combine the lattice estimate, cell estimate and bounded fractional drift.
  have hr := anchored_real_error (F ω)
    (mF P T F (integrable_edges_provider P F hp hEdge) ω)
    (hA ω (hE ω hω).2.2) (hE ω hω).1 (hE ω hω).2.1
  -- Bound the supremum directly, without asserting its measurability.
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  by_cases hδtop : δ = ∞
  · subst δ
    exact Filter.Eventually.of_forall (fun _ => le_top)
  have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  obtain ⟨N, hN⟩ := hr (K * C) (mul_pos hK hCpos)
    (δ.toReal / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn0 : 0 < n := (le_max_right N 1).trans hn
  have hsup : shapeErrorSup ν F
      (mF P T F (integrable_edges_provider P F hp hEdge) ω) ω (C * (n : ℝ≥0)) ≤
      ENNReal.ofReal (δ.toReal * n) := by
    apply iSup_le
    intro q
    have hxy := q.property
    have hx : ‖q.val.1‖ ≤ (K * C) * n := by
      calc
        _ ≤ K * ν.val q.val.1 := hnorm _
        _ ≤ K * ((C : ℝ) * n) := mul_le_mul_of_nonneg_left
          ((le_max_left _ _).trans hxy) hK.le
        _ = _ := by ring
    have hy : ‖q.val.2‖ ≤ (K * C) * n := by
      calc
        _ ≤ K * ν.val q.val.2 := hnorm _
        _ ≤ K * ((C : ℝ) * n) := mul_le_mul_of_nonneg_left
          ((le_max_right _ _).trans hxy) hK.le
        _ = _ := by ring
    have hxerr := hN n hnN hn0 q.val.1 hx
    have hyerr := hN n hnN hn0 q.val.2 hy
    apply ENNReal.ofReal_le_ofReal
    have heq := hanchor ω (hE ω hω).2.2
      (mF P T F (integrable_edges_provider P F hp hEdge) ω) q.val.1 q.val.2
    rw [heq]
    exact (abs_sub _ _).trans (by linarith only [hxerr, hyerr])
  calc
    _ ≤ (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (δ.toReal * n) :=
      mul_le_mul_right hsup _
    _ = δ := by
      rw [ENNReal.ofReal_mul hδreal.le, ENNReal.ofReal_natCast, mul_left_comm,
        ENNReal.inv_mul_cancel (by exact_mod_cast hn0.ne') (by simp), mul_one,
        ENNReal.ofReal_toReal hδtop]

end KPZErgodicity.AppendixB
