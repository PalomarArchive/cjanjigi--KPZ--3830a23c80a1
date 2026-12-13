module

public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannTotallyErgodic
public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalIntervalRationalJumpTest
public import KPZErgodicity.Main.ExceptionalSlopes.ExceptionalSymmetries
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalIntervalAvoidEvent

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

private theorem zero_one_of_strong_mixing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Ω) (hmix : HermiteSobolev.IsStronglyMixing μ T)
    (A : Set Ω) (hA : MeasurableSet A) (hinv : T ⁻¹' A =ᵐ[μ] A) :
    μ A = 0 ∨ μ A = 1 := by
  let : IsProbabilityMeasure μ := hmix.1
  -- Measure preservation iterates almost-everywhere invariance.
  have hi (n : ℕ) : (T^[n]) ⁻¹' A =ᵐ[μ] A :=
    hmix.2.1.quasiMeasurePreserving.preimage_iterate_ae_eq n hinv
  have hmass (n : ℕ) : μ (A ∩ (T^[n]) ⁻¹' A) = μ A := by
    have he : A ∩ (T^[n]) ⁻¹' A =ᵐ[μ] A := by
      filter_upwards [hi n] with x hx
      simp only [Set.mem_inter_iff, Set.mem_preimage] at *
      rw [hx, and_self]
    exact measure_congr he
  -- Mixing the invariant event with itself identifies its mass with its square.
  have ht := hmix.2.2 A A hA hA
  have hc : Tendsto (fun n : ℕ => μ (A ∩ (T^[n]) ⁻¹' A)) atTop (𝓝 (μ A)) := by
    simp only [hmass, tendsto_const_nhds]
  have hp : μ A * μ A = μ A := tendsto_nhds_unique ht hc
  have hpR := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_mul] at hpR
  have hf : (μ A).toReal * ((μ A).toReal - 1) = 0 := by nlinarith
  have hd : (μ A).toReal = 0 ∨ (μ A).toReal = 1 := by
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hd with h | h
  · left
    rw [ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top μ A)
  · right
    rw [ENNReal.toReal_eq_one_iff] at h
    exact h

/-- The interval zero-one law follows from `exceptional_interval_rational_jump_test_provider`,
`busemann_shift_covariance_provider`, `exceptionalSlopes_signedCocycleShift`, and
`HermiteSobolev.canonical_generator_mixing`. -/
theorem exceptional_interval_zero_one_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (kappa mu : ℝ) (hkappa : kappa < mu) :
    @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
      (exceptionalIntervalAvoidEvent B kappa mu) ∧
    HermiteSobolev.completedMeasure P.1 (exceptionalIntervalAvoidEvent B kappa mu) ∈
      ({0, 1} : Set ℝ≥0∞) := by
  classical
  -- The literal avoid event is the complement of the measurable hit event.
  have hevent : exceptionalIntervalAvoidEvent B kappa mu =
      (exceptionalIntervalHitEvent B kappa mu)ᶜ := by
    ext ω
    simp [exceptionalIntervalAvoidEvent, exceptionalIntervalHitEvent, Set.not_nonempty_iff_eq_empty]
  have hmeas : @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
      (exceptionalIntervalAvoidEvent B kappa mu) := by
    rw [hevent]
    exact ((exceptional_interval_rational_jump_test_provider ι P W hW hrecall Z hZ B hB).2
      kappa mu hkappa).compl
  refine ⟨hmeas, ?_⟩
  -- Choose compatible canonical actions and use the nonzero spatial generator.
  obtain ⟨U₀, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  let m : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ : @Measure HermiteSobolev.HDual m := HermiteSobolev.completedMeasure P.1
  let : MeasurableSpace HermiteSobolev.HDual := m
  have hmix := (HermiteSobolev.canonical_generator_mixing ι U R P G hG).1 0 (-1) (by norm_num)
  let : IsProbabilityMeasure μ := hmix.1
  obtain ⟨E, hE, hEone, hcov⟩ :=
    busemann_shift_covariance_provider ι U R P W hW hrecall Z hZ B hB 0 1
  have hae : ∀ᵐ ω ∂μ, ω ∈ E :=
    (ae_mem_iff_measure_eq hE.nullMeasurableSet).2 (by simpa using hEone)
  -- Covariance and invariance of the full slope set give almost-everywhere pullback invariance.
  have hpre : (G (.shift 0 (-1))) ⁻¹' exceptionalIntervalAvoidEvent B kappa mu =ᵐ[μ]
      exceptionalIntervalAvoidEvent B kappa mu := by
    filter_upwards [hae] with ω hω
    have hc : signedCocycleShift 0 1 (B (G (.shift 0 (-1)) ω)) = B ω := by
      funext lam sig
      ext ⟨⟨s, x⟩, ⟨t, y⟩⟩
      have hh := hcov s x t y lam sig ω hω
      simp only [neg_zero] at hh
      rw [← hG (.shift 0 (-1))] at hh
      exact hh
    have hs : exceptionalSlopes (B (G (.shift 0 (-1)) ω)) = exceptionalSlopes (B ω) := by
      rw [← hc, exceptionalSlopes_signedCocycleShift]
    change (Set.Icc kappa mu ∩ exceptionalSlopes (B (G (.shift 0 (-1)) ω)) = ∅) =
      (Set.Icc kappa mu ∩ exceptionalSlopes (B ω) = ∅)
    rw [hs]
  -- Apply mixing directly to the completed-measurable avoid event.
  have hz := zero_one_of_strong_mixing μ (G (.shift 0 (-1))) hmix
    (exceptionalIntervalAvoidEvent B kappa mu) hmeas hpre
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz

end KPZErgodicity
end
