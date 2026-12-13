module

public import ErgodicTheory.AddAction
public import ErgodicTheory.Pointwise
public import ErgodicTheory.StationaryTail
public import ErgodicTheory.Shape.MultilinearInterpolation

/-! Conditional directional drifts for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace ErgodicTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Iterating a lattice shift follows the corresponding lattice ray;
independent lattice input to `lm:Bus54`. -/
theorem lattice_shift_iterate (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (z : Fin d → ℤ) (n : ℕ) (ω : Ω) :
    (T z : Ω → Ω)^[n] ω = T (n • z) ω := by
  exact iterate_add_action (fun z => (T z : Ω → Ω)) h0 hadd z n ω

omit [IsProbabilityMeasure μ] in
/-- Cocycle values on a lattice ray telescope to the orbit sum in the
Birkhoff step of the independent lattice input to `lm:Bus54`. -/
theorem cocycle_ray_sum (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (c : (Fin d → ℤ) → Ω → ℝ)
    (hc : ∀ z w, ∀ᵐ ω ∂μ, c (z + w) ω = c z ω + c w (T z ω))
    (z : Fin d → ℤ) (n : ℕ) :
    ∀ᵐ ω ∂μ, c (n • z) ω =
      ∑ j ∈ Finset.range n, c z ((T z : Ω → Ω)^[j] ω) := by
  -- The zero section vanishes by the cocycle identity at the identity shift.
  have hzero : ∀ᵐ ω ∂μ, c 0 ω = 0 := by
    filter_upwards [hc 0 0] with ω hω
    simpa only [zero_add, h0] using (add_eq_left.mp hω.symm)
  induction n with
  | zero => simpa only [zero_smul, Finset.range_zero, Finset.sum_empty] using hzero
  | succ n hn =>
    -- Append one increment at the end of the ray.
    filter_upwards [hn, hc (n • z) z] with ω hω hstep
    rw [succ_nsmul, hstep, hω, Finset.sum_range_succ,
      lattice_shift_iterate d T h0 hadd]

/-- Birkhoff gives the conditional limit in each individual lattice direction
before the full-action drift identification in the independent lattice input to `lm:Bus54`. -/
theorem cocycle_ray_limit (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (c : (Fin d → ℤ) → Ω → ℝ)
    (hc : ∀ z w, ∀ᵐ ω ∂μ, c (z + w) ω = c z ω + c w (T z ω))
    (hi : ∀ z, Integrable (c z) μ) :
    ∀ᵐ ω ∂μ, ∀ z : Fin d → ℤ,
      Tendsto (fun n => c ((n + 1) • z) ω / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ[c z | MeasurableSpace.invariants (T z)] ω)) := by
  -- Countability places all directional Birkhoff limits on one full event.
  apply ae_all_iff.mpr
  intro z
  filter_upwards [pointwise_birkhoff μ (T z) (hT z) (c z) (hi z),
    ae_all_iff.mpr (fun n => cocycle_ray_sum μ d T h0 hadd c hc z (n + 1))]
    with ω hlim hsum
  apply hlim.congr
  intro n
  rw [orbitAverage, hsum n, div_eq_inv_mul]

/-- Stationary boundary terms make each directional limit invariant under every
lattice shift in the independent lattice input to `lm:Bus54`. -/
theorem cocycle_ray_limit_invariant (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (c : (Fin d → ℤ) → Ω → ℝ)
    (hc : ∀ z w, ∀ᵐ ω ∂μ, c (z + w) ω = c z ω + c w (T z ω))
    (hi : ∀ z, Integrable (c z) μ) (z w : Fin d → ℤ) :
    (fun ω => μ[c z | MeasurableSpace.invariants (T z)] (T w ω)) =ᵐ[μ]
      μ[c z | MeasurableSpace.invariants (T z)] := by
  have hlim := cocycle_ray_limit μ d T h0 hadd hT c hc hi
  have hshift := (hT w).quasiMeasurePreserving.ae hlim
  have htail := stationary_boundary_sublinear μ
    (fun n => T ((n + 1) • z)) (fun _ => hT _) (c w) (hi w)
  have hid : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      c ((n + 1) • z) (T w ω) - c ((n + 1) • z) ω =
        c w (T ((n + 1) • z) ω) - c w ω := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [hc w ((n + 1) • z), hc ((n + 1) • z) w] with ω h₁ h₂
    rw [add_comm w] at h₁
    linarith only [h₁, h₂]
  filter_upwards [hlim, hshift, htail, hid] with ω hω hs ht heq
  -- The comparison difference vanishes by the integrable stationary tail bound.
  have ht' : Tendsto
      (fun n => c w (T ((n + 1) • z) ω) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, abs_div, Nat.abs_cast] using ht
  have hconst : Tendsto (fun n => c w ω / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (c w ω)).comp (tendsto_add_atTop_nat 1)
  have hdiff := (hs z).sub (hω z)
  have hzero : Tendsto
      (fun n => c ((n + 1) • z) (T w ω) / ((n + 1 : ℕ) : ℝ) -
        c ((n + 1) • z) ω / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_zero] using (ht'.sub hconst).congr (fun n => by
      rw [← sub_div, ← sub_div, heq n])
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

/-- The directional conditional expectation is the conditional expectation on
 the whole invariant field, by invariant versions and the tower property in the independent lattice input to `lm:Bus54`. -/
theorem cocycle_ray_condExp (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (c : (Fin d → ℤ) → Ω → ℝ)
    (hc : ∀ z w, ∀ᵐ ω ∂μ, c (z + w) ω = c z ω + c w (T z ω))
    (hi : ∀ z, Integrable (c z) μ) (z : Fin d → ℤ) :
    μ[c z | MeasurableSpace.invariants (T z)] =ᵐ[μ]
      μ[c z | ⨅ w, MeasurableSpace.invariants (T w)] := by
  let I := ⨅ w, MeasurableSpace.invariants (T w)
  let : MeasurableSpace Ω := mΩ
  have hle : I ≤ mΩ :=
    (iInf_le _ 0).trans (MeasurableSpace.invariants_le (T 0))
  -- Replace the directional expectation by a whole-action measurable version.
  let : Countable (Multiplicative (Fin d → ℤ)) :=
    Countable.of_equiv (Fin d → ℤ) Multiplicative.ofAdd
  obtain ⟨v, hv, hveq⟩ := ErgodicTheory.invariant_version μ
    (fun w : Multiplicative (Fin d → ℤ) => T w.toAdd)
    h0 (fun z w => hadd z.toAdd w.toAdd) (fun w => hT w.toAdd)
    (μ[c z | MeasurableSpace.invariants (T z)])
    (stronglyMeasurable_condExp.measurable.mono
      (MeasurableSpace.invariants_le (T z)) le_rfl)
    (fun w => cocycle_ray_limit_invariant μ d T h0 hadd hT c hc hi z w.toAdd)
  have hvI : Measurable[I] v := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro w
    exact MeasurableSpace.measurableSet_iInf.mp (hv hs) (Multiplicative.ofAdd w)
  have hvint : Integrable v μ := integrable_condExp.congr hveq.symm
  have hproj : μ[v | I] = v := condExp_of_stronglyMeasurable hle hvI.stronglyMeasurable hvint
  have htower := condExp_condExp_of_le (μ := μ) (f := c z)
    (iInf_le (fun w => MeasurableSpace.invariants (T w)) z)
    (MeasurableSpace.invariants_le (T z))
  have heq := (condExp_congr_ae (m := I) hveq).trans htower
  rw [hproj] at heq
  exact hveq.symm.trans heq

/-- Changing variables by a lattice shift leaves conditional expectation on
 the whole invariant field unchanged; independent lattice input to `lm:Bus54`. -/
theorem condExp_lattice_shift (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (f : Ω → ℝ) (hf : Integrable f μ) (z : Fin d → ℤ) :
    μ[(fun ω => f (T z ω)) | ⨅ w, MeasurableSpace.invariants (T w)] =ᵐ[μ]
      μ[f | ⨅ w, MeasurableSpace.invariants (T w)] := by
  let I := ⨅ w, MeasurableSpace.invariants (T w)
  let : MeasurableSpace Ω := mΩ
  have hle : I ≤ mΩ := (iInf_le _ z).trans (MeasurableSpace.invariants_le (T z))
  have hfi : Integrable (fun ω => f (T z ω)) μ :=
    (hT z).integrable_comp_emb (T z).measurableEmbedding |>.mpr hf
  -- Test against invariant measurable sets and change variables on each set.
  have hid : μ[f | I] =ᵐ[μ] μ[(fun ω => f (T z ω)) | I] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hle hfi
      (fun _ _ _ => integrable_condExp.integrableOn) _
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp hle hf hs]
    have hIz : I ≤ MeasurableSpace.invariants (T z) := iInf_le _ z
    have hsI := MeasurableSpace.measurableSet_invariants.mp (hIz s hs)
    have hp := (hT z).restrict_preimage hsI.1
    rw [hsI.2] at hp
    exact (hp.integral_comp (T z).measurableEmbedding f).symm
  exact hid.symm

/-- Conditioning the cocycle identity on the whole invariant field gives
additivity of its drift; independent lattice input to `lm:Bus54`. -/
theorem cocycle_condExp_add (d : ℕ) (T : (Fin d → ℤ) → Ω ≃ᵐ Ω)
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (c : (Fin d → ℤ) → Ω → ℝ)
    (hc : ∀ z w, ∀ᵐ ω ∂μ, c (z + w) ω = c z ω + c w (T z ω))
    (hi : ∀ z, Integrable (c z) μ) (z w : Fin d → ℤ) :
    μ[c (z + w) | ⨅ v, MeasurableSpace.invariants (T v)] =ᵐ[μ]
      (fun ω => μ[c z | ⨅ v, MeasurableSpace.invariants (T v)] ω +
        μ[c w | ⨅ v, MeasurableSpace.invariants (T v)] ω) := by
  have hw : Integrable (fun ω => c w (T z ω)) μ :=
    (hT z).integrable_comp_emb (T z).measurableEmbedding |>.mpr (hi w)
  exact (condExp_congr_ae (hc z w)).trans
    ((condExp_add (hi z) hw _).trans
      (Filter.EventuallyEq.rfl.add (condExp_lattice_shift μ d T hT (c w) (hi w) z)))

open ErgodicTheory.Shape

/-- Every directional cocycle slope is the linear combination of the coordinate
conditional drifts in the independent lattice input to `lm:Bus54`. -/
theorem cocycle_directional_drift
    (d : ℕ) (T : Lattice d → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (c : Lattice d → Ω → ℝ)
    (hc : ∀ z w, ∀ᵐ ω ∂μ, c (z + w) ω = c z ω + c w (T z ω))
    (hi : ∀ z, Integrable (c z) μ) :
    ∀ᵐ ω ∂μ, ∀ z : Lattice d,
      Tendsto (fun n => c ((n + 1) • z) ω / ((n + 1 : ℕ) : ℝ))
        atTop
        (𝓝 (∑ i, μ[c (latticeBasis i) | MeasurableSpace.invariants (T (latticeBasis i))] ω *
          (z i : ℝ))) := by
  classical
  -- Countably many conditional identities hold on a single full event.
  have haddCE := ae_all_iff.mpr (fun z => ae_all_iff.mpr
    (fun w => cocycle_condExp_add μ d T hT c hc hi z w))
  have hCE := ae_all_iff.mpr (fun z => cocycle_ray_condExp μ d T h0 hadd hT c hc hi z)
  filter_upwards [cocycle_ray_limit μ d T h0 hadd hT c hc hi, haddCE, hCE]
    with ω hlim hsum hcond
  -- The full-field conditional drift is an additive map on the lattice.
  let L : Lattice d →+ ℝ :=
    { toFun := fun z => μ[c z | ⨅ w, MeasurableSpace.invariants (T w)] ω
      map_zero' := by
        have hz := hsum 0 0
        simp only [zero_add] at hz
        linarith only [hz]
      map_add' := hsum }
  intro z
  have hlinear : L z = ∑ i, L (latticeBasis i) * (z i : ℝ) := by
    -- Decompose a lattice point into its integer coordinate multiples.
    conv_lhs => rw [pi_eq_sum_univ' z]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, zsmul_eq_mul]
    change (z i : ℝ) * L (latticeBasis i) = L (latticeBasis i) * (z i : ℝ)
    exact mul_comm _ _
  have htarget : μ[c z | MeasurableSpace.invariants (T z)] ω =
      ∑ i, μ[c (latticeBasis i) | MeasurableSpace.invariants (T (latticeBasis i))] ω * (z i : ℝ) := by
    rw [hcond z]
    change L z = _
    rw [hlinear]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcond (latticeBasis i)]
    rfl
  rw [← htarget]
  exact hlim z

end ErgodicTheory
