module

public import KPZErgodicity.Main.Shape.CghOcyUnitTemperature
public import PathLaws.Polymer.SemiDiscrete.Kernel

@[expose] public section

open PathLaws.Polymer.SemiDiscrete KPZHorizon

namespace KPZErgodicity

/-- H `ZNshort` and CGH `eq:Upsilon`: the guarded logarithmic formula for the
rescaled first OCY curve on its open spatial domain. -/
def is_rescaled_ocy_top_curve (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (B : Environment) (γ : InverseTemperature) (f : C(ocyTopDomain N d, ℝ)) : Prop :=
  ∀ x : ocyTopDomain N d,
    0 < scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
      (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩ ∧
    f x = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      (Real.log (scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
        (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) + (d : ℝ) / 24)

/-- H `ZNshort` and CGH `eq:Upsilon`: the logarithmic first-curve formula
defines a unique continuous curve for every deterministic environment and
positive temperature. -/
theorem existsUnique_rescaled_ocy_top_curve (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (B : Environment) (γ : InverseTemperature) :
    ∃! f : C(ocyTopDomain N d, ℝ), is_rescaled_ocy_top_curve N d B γ f := by
  classical
  let mn : LevelInterval := ⟨(⌊(0 : ℝ) * (N : ℝ)⌋,
    ⌊(d : ℝ) * (N : ℝ)⌋), Int.floor_le_floor
      (mul_le_mul_of_nonneg_right d.2.le (Nat.cast_nonneg N.val))⟩
  have hstart : ocyBrownianCoordinate N 0 0 = 0 := by
    simp [ocyBrownianCoordinate]
  let ep : ocyTopDomain N d → OrderedEndpoints := fun x =>
    ⟨(ocyBrownianCoordinate N 0 0,
      ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x.1)), by
        rw [hstart]
        exact x.2.le⟩
  have hcont : Continuous (fun x : ocyTopDomain N d =>
      scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
        (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) := by
    -- The prefactor identity reduces continuity to the fixed-level zSd kernel.
    have he : Continuous ep := by
      apply Continuous.subtype_mk
      fun_prop [ocyBrownianCoordinate]
    have hz : Continuous (fun x : ocyTopDomain N d => (zSd B γ mn (ep x)).1) := by
      exact (continuous_zSd_provider mn).comp (continuous_const.prodMk (continuous_const.prodMk he))
    have hpref : Continuous (fun x : ocyTopDomain N d =>
        ocyScalingPrefactor N γ 0 d 0 ((d : ℝ) ^ (2 / 3 : ℝ) * x.1)) := by
      fun_prop [ocyScalingPrefactor]
    have hformula : ∀ x : ocyTopDomain N d,
        scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
          (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩ =
          ocyScalingPrefactor N γ 0 d 0 ((d : ℝ) ^ (2 / 3 : ℝ) * x.1) *
            (zSd B γ mn (ep x)).1 := by
      intro x
      have h := scaled_ocy_kernel_eq_prefactor_identity B γ N
        ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩
        (by rw [hstart]; exact x.2.le)
      have hmn : (⟨(⌊(0 : ℝ) * (N : ℝ)⌋,
          ⌊(d : ℝ) * (N : ℝ)⌋), Int.floor_le_floor
            (mul_le_mul_of_nonneg_right d.2.le (Nat.cast_nonneg N.val))⟩ : LevelInterval) = mn := by
        apply Subtype.ext
        simp [mn]
      have hep : (⟨(ocyBrownianCoordinate N 0 0,
          ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x.1)),
          by rw [hstart]; exact x.2.le⟩ : OrderedEndpoints) = ep x := rfl
      rw [hmn, hep] at h
      simpa [ocyBrownianCoordinate, ocyScalingPrefactor] using h
    rw [show (fun x : ocyTopDomain N d =>
      scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
        (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) =
      fun x => ocyScalingPrefactor N γ 0 d 0
        ((d : ℝ) ^ (2 / 3 : ℝ) * x.1) * (zSd B γ mn (ep x)).1 by
          funext x
          exact hformula x]
    exact hpref.mul hz
  have hpos : ∀ x : ocyTopDomain N d,
      0 < scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
        (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩ := by
    intro x
    -- The domain makes the Brownian endpoints strictly ordered.
    have h := scaled_ocy_kernel_eq_prefactor_identity B γ N
      ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩
      (by rw [hstart]; exact x.2.le)
    have hx : 0 < ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x.1) := by
      exact x.2
    rw [h]
    -- Both the scaling prefactor and the ordered-endpoint kernel are positive.
    apply mul_pos
    · unfold ocyScalingPrefactor
      positivity
    · apply (zSd_pos_iff_provider B γ mn _).2
      right
      change ocyBrownianCoordinate N 0 0 < ocyBrownianCoordinate N d
        ((d : ℝ) ^ (2 / 3 : ℝ) * x.1)
      rw [hstart]
      exact hx
  -- Positivity permits taking the logarithm continuously on the whole domain.
  have hlog : Continuous (fun x : ocyTopDomain N d =>
      Real.log (scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
        (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Real.continuousAt_log (hpos x).ne').comp
      (f := fun y : ocyTopDomain N d => scaledOcyKernel B γ N
        ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * y.1), d.2⟩)
      hcont.continuousAt
  have hscaled : Continuous (fun x : ocyTopDomain N d =>
      (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
          (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) + (d : ℝ) / 24)) := by
    exact continuous_const.mul (hlog.add continuous_const)
  -- Bundle the formula and identify its unique continuous representative.
  let f : C(ocyTopDomain N d, ℝ) :=
    ⟨(fun x => (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      (Real.log (scaledOcyKernel B γ N ⟨(0, 0, (d : ℝ),
        (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) + (d : ℝ) / 24)), hscaled⟩
  refine ⟨f, ?_, ?_⟩
  · intro x
    exact ⟨hpos x, rfl⟩
  · intro g hg
    ext x
    exact (hg x).2.trans (show f x = _ from rfl).symm

end KPZErgodicity

end
