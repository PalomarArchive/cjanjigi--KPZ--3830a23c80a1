module

public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Mild.FieldMeasurable
public import PathLaws.Polymer.SemiDiscrete.KernelAux
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `SHEchaos_rep` (KH-E48): the SHE Green kernel is jointly measurable in
its strictly time ordered endpoints and the random continuous field. -/
theorem measurable_she_green_readout {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → GreensCDRP.NormalizedGreenFunction) (hZ : Measurable Z) (β : ℝ) :
    Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      GreensCDRP.sheGreen (Z q.2) β q.1) := by
  -- Evaluate the measurable continuous field at the ordered endpoints.
  have he := (GreensCDRP.measurable_continuousMap_orderedQuad_eval Z hZ).comp
    (f := fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      (q.2, ((⟨q.1.1, (show q.1.1.1 < q.1.1.2.2.1 from q.1.2).le⟩ : ↥GreensCDRP.timeOrderedQuadruples), β)))
    (by fun_prop)
  -- The deterministic heat factor preserves joint measurability.
  exact (GreensCDRP.measurable_heat.comp (f := fun q :
    ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      (q.1.1.2.2.1 - q.1.1.1, q.1.1.2.2.2 - q.1.1.2.1)) (by fun_prop)).mul he

/-- H `ZNshort` (KH-E45): measurable Brownian rows give a jointly measurable
scaled OCY kernel, including the ordered-coordinate boundary and zero branch. -/
theorem measurable_scaled_ocy_readout {Ω : Type*} [MeasurableSpace Ω]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ r, Measurable (B r))
    (γ : InverseTemperature) (N : ℕ+) :
    Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      scaledOcyKernel (fun r => B r q.2) γ N q.1) := by
  classical
  let D := ↥GreensCDRP.strictTimeOrderedQuadruples × Ω
  let x : D → ℝ := fun q => ocyBrownianCoordinate N q.1.1.1 q.1.1.2.1
  let y : D → ℝ := fun q => ocyBrownianCoordinate N q.1.1.2.2.1 q.1.1.2.2.2
  have hx : Measurable x := by dsimp [x, ocyBrownianCoordinate]; fun_prop
  have hy : Measurable y := by dsimp [y, ocyBrownianCoordinate]; fun_prop
  let c : D → LevelInterval := fun q =>
    ⟨(⌊q.1.1.1 * (N : ℝ)⌋, ⌊q.1.1.2.2.1 * (N : ℝ)⌋),
      Int.floor_le_floor (mul_le_mul_of_nonneg_right q.1.2.le (Nat.cast_nonneg N.val))⟩
  have hc : Measurable c := by
    apply Measurable.subtype_mk
    exact (Int.measurable_floor.comp (by fun_prop)).prodMk
      (Int.measurable_floor.comp (by fun_prop))
  -- On each fixed level interval, evaluate the joint measurable partition function.
  let g : LevelInterval → D → ℝ := fun mn q =>
    if x q ≤ y q then Real.sqrt (N : ℝ) *
      (Real.exp (-(max (x q) (y q) - x q) - γ.1 ^ 2 / 2 *
        (max (x q) (y q) - x q)) *
        (zSd (fun r => B r q.2) γ mn
          ⟨(x q, max (x q) (y q)), le_max_left _ _⟩).1) else 0
  have hg (mn : LevelInterval) : Measurable (g mn) := by
    have hz := (measurable_zSd_provider mn).comp
      (f := fun q : D => ((fun r => B r q.2), γ,
        (⟨(x q, max (x q) (y q)), le_max_left _ _⟩ : OrderedEndpoints)))
      ((Measurable.of_eval (fun r => (hB r).comp measurable_snd)).prodMk
        (measurable_const.prodMk ((hx.prodMk (hx.max hy)).subtype_mk)))
    exact Measurable.ite (measurableSet_le hx hy)
      (measurable_const.mul ((Measurable.exp
        ((hx.max hy |>.sub hx).neg.sub (measurable_const.mul ((hx.max hy).sub hx)))).mul hz))
      measurable_const
  have he (q : D) : scaledOcyKernel (fun r => B r q.2) γ N q.1 = g (c q) q := by
    dsimp [scaledOcyKernel, g, c, x, y]
    split_ifs with h
    · simp only [max_eq_right h, ySd]
      apply congrArg (fun z : ℝ => Real.sqrt (N : ℝ) * z)
      apply congrArg (fun z : ℝ => Real.exp (-(y q - x q) - γ.1 ^ 2 / 2 * (y q - x q)) * z)
      apply congrArg (fun v : OrderedEndpoints => (zSd (fun r => B r q.2) γ _ v).1)
      exact Subtype.ext (Prod.ext rfl (max_eq_right h).symm)
    · rfl
  -- Countably many measurable floor cells cover every preimage.
  intro s hs
  have hp : (fun q : D => scaledOcyKernel (fun r => B r q.2) γ N q.1) ⁻¹' s =
      ⋃ mn : LevelInterval, (c ⁻¹' {mn}) ∩ (g mn ⁻¹' s) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    rw [he]
    exact ⟨fun h => ⟨c q, rfl, h⟩, fun ⟨mn, hm, h⟩ => hm ▸ h⟩
  rw [hp]
  exact MeasurableSet.iUnion fun mn => (hc (measurableSet_singleton mn)).inter (hg mn hs)

end KPZHorizon

end
