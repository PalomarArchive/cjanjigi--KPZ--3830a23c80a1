module

public import KPZErgodicity.AppendixB.LatticeReduction
public import KPZErgodicity.Frozen.AppendixB.MF
public import KPZErgodicity.AppendixB.Provider.IntegrableEdges
public import ErgodicTheory.CocycleDrift
public import ErgodicTheory.CubicalMaximal
public import ErgodicTheory.Shape.UniformLatticeLimit

/-! The conditional drift and independently proved lattice estimate used by `lm:Bus54`. -/

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter
open scoped Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The directional limits have precisely the conditional drift
m(F), as used in Appendix B, `lm:Bus54`. -/
theorem lattice_directional_drift {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (hT : generators_preserve P T)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (p : ℝ) (hp : (d : ℝ) < p)
    (hEdge : ∀ i, MemLp (edge F i) (ENNReal.ofReal p) P) :
    ∀ᵐ ω ∂P, ∀ z : Lattice d,
      Tendsto (fun n => F ω 0 (latticeCast ((n + 1) • z)) /
        ((n + 1 : ℕ) : ℝ)) atTop
        (𝓝 (∑ i, mF P T F (integrable_edges_provider P F hp hEdge) ω i * (z i : ℝ))) := by
  classical
  -- Exponent-one section integrability also covers the zero-dimensional lattice.
  have hi : ∀ z, Integrable (fun ω => F ω 0 (latticeCast z)) P := fun z =>
    (lattice_sections_memLp P T hT F hF hCov 1
      (fun i => memLp_one_iff_integrable.mpr (integrable_edges_provider P F hp hEdge i)) z).integrable le_rfl
  have hdir := ErgodicTheory.cocycle_directional_drift P d
    T.shift T.shift_zero (fun z w ω => (T.shift_add z w ω).symm) (measurePreserving_lattice_shift P T hT)
    (fun z ω => F ω 0 (latticeCast z)) (lattice_section_add P T F hF hCov) hi
  -- Coordinate evaluation of the basis sum identifies m(F).
  filter_upwards [hdir] with ω hω
  intro z
  convert hω z using 1
  apply congrArg (fun r : ℝ => 𝓝 r)
  apply Finset.sum_congr rfl
  intro i _
  have he : latticeCast (ErgodicTheory.Shape.latticeBasis i) = basisVector i := by
    ext j
    simp only [ErgodicTheory.Shape.latticeBasis, latticeCast, basisVector, Pi.single_apply]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
  simp only [mF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVector,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, coordinateInvariant, he]
  rfl


/-- Almost every lattice restriction has the exact conditional linear drift,
uniformly on all finite windows; Appendix B, `lm:Bus54`. -/
theorem ae_uniform_sublinear_lattice_error
    {d : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (hT : generators_preserve P T)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (p : ℝ) (hp : (d : ℝ) < p)
    (hEdge : ∀ i, MemLp (edge F i) (ENNReal.ofReal p) P) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∀ z : Lattice d, ‖latticeCast z‖ ≤ C * n →
          |F ω 0 (latticeCast z) -
            ∑ i, mF P T F (integrable_edges_provider P F hp hEdge) ω i *
              (z i : ℝ)| ≤ ε * n := by
  classical
  -- Choose the intermediate moment and apply cubical maximal control.
  obtain ⟨q, hdq, hqp⟩ := exists_between hp
  have hq : 0 < q := (Nat.cast_pos.mpr hd).trans hdq
  have ha : 1 < p / q := (one_lt_div hq).mpr hqp
  let H : Ω → ℝ := fun ω => ∑ i, |edge F i ω| ^ q
  have hme (i : Fin d) : Measurable (edge F i) :=
    hF.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hHm : Measurable H :=
    Finset.measurable_sum _ (fun i _ => (hme i).abs.pow_const q)
  have hH0 : ∀ ω, 0 ≤ H ω := fun ω =>
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hHi : MemLp H (ENNReal.ofReal (p / q)) P := by
    apply memLp_finsetSum
    intro i _
    have hi := (hEdge i).norm_rpow_div (ENNReal.ofReal q)
    simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs,
      ← ENNReal.ofReal_div_of_pos hq] using hi
  have hcube := ErgodicTheory.cubical_averages_bounded P d T.shift T.shift_zero
    (fun z w ω => (T.shift_add z w ω).symm) (measurePreserving_lattice_shift P T hT)
    H hHm hH0 (p / q) ha hHi
  -- Countably many translated edge identities hold on the same full event.
  have hedges : ∀ᵐ ω ∂P, ∀ z : Lattice d, ∀ i : Fin d,
      ErgodicTheory.Shape.edgeDifference (fun z => F ω 0 (latticeCast z)) z i =
        edge F i (T.shift z ω) := by
    apply ae_all_iff.mpr
    intro z
    apply ae_all_iff.mpr
    intro i
    filter_upwards [lattice_section_add P T F hF hCov z (ErgodicTheory.Shape.latticeBasis i)]
      with ω hω
    have he : latticeCast (ErgodicTheory.Shape.latticeBasis i) = basisVector i := by
      ext j
      simp only [ErgodicTheory.Shape.latticeBasis, latticeCast, basisVector, Pi.single_apply]
      split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
    change F ω 0 (latticeCast (z + ErgodicTheory.Shape.latticeBasis i)) -
      F ω 0 (latticeCast z) = F (T.shift z ω) 0 (basisVector i)
    rw [hω, he]
    exact add_sub_cancel_left _ _
  filter_upwards [lattice_directional_drift P T hT F hF hCov p hp hEdge,
    hcube, hedges] with ω hdir hbound hedge
  obtain ⟨K, hK, hbound⟩ := hbound
  -- The normalized energy is bounded by a cubical orbit average.
  have henergy : ∀ R : ℕ, 1 ≤ R → ∃ A : ℝ, ∀ n : ℕ+,
      (n : ℝ)⁻¹ ^ d * ErgodicTheory.Shape.latticeEnergy
        (fun z => F ω 0 (latticeCast z)) q hq (n.val * R + 1) ≤ A := by
    intro R _
    refine ⟨(2 * (R : ℝ) + 3) ^ d * K, fun n => ?_⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
    have heq : ErgodicTheory.Shape.latticeEnergy (fun z => F ω 0 (latticeCast z)) q hq
        (n.val * R + 1) =
        ∑ z ∈ ErgodicTheory.Shape.cube d (n.val * R + 1), H (T.shift z ω) := by
      unfold ErgodicTheory.Shape.latticeEnergy
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro i _
      rw [hedge]
    rw [heq]
    have hb := (div_le_iff₀ (by positivity)).mp (hbound (n.val * R + 1))
    have hratio : (n : ℝ)⁻¹ * (2 * ((n.val * R + 1 : ℕ) : ℝ) + 1) ≤
        2 * (R : ℝ) + 3 := by
      apply (inv_mul_le_iff₀ hn0).mpr
      push_cast
      nlinarith only [hn]
    calc
      _ ≤ (n : ℝ)⁻¹ ^ d * (K * (2 * ((n.val * R + 1 : ℕ) : ℝ) + 1) ^ d) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((n : ℝ)⁻¹ * (2 * ((n.val * R + 1 : ℕ) : ℝ) + 1)) ^ d * K := by
        rw [mul_pow]; ring
      _ ≤ (2 * (R : ℝ) + 3) ^ d * K :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio d) hK
  -- Apply the deterministic interpolation and rational-net conclusion.
  exact ErgodicTheory.Shape.uniform_lattice_limit d hd q hdq
    (fun z => F ω 0 (latticeCast z))
    (mF P T F (integrable_edges_provider P F hp hEdge) ω) hdir henergy

end KPZErgodicity.AppendixB
