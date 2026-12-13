module

public import HermiteSobolev.Mixing.Generators
public import HermiteSobolev.Space.ProbabilitySpaceModel
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftCovariance
public import KPZErgodicity.Frozen.Main.BusemannCovariance.BusemannLaw
public import KPZErgodicity.Frozen.Main.BusemannErgodicity.SignedShiftInvariant
public import ErgodicTheory.AEFactor

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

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

/-- The Busemann shift law is totally ergodic: sealed `busemann_shift_covariance`
transfers `HermiteSobolev.canonical_generator_mixing` to invariant events via the
almost-everywhere factor zero-one argument. -/
theorem busemann_totally_ergodic_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (r z : ℝ) (hrz : (r,z) ≠ (0,0)) (A : Set SignedCocycle)
    (hA : @MeasurableSet _ signedCocycleSigma A)
    (hinv : signed_shift_invariant r z A) :
    busemannLaw P.1 B A = 0 ∨ busemannLaw P.1 B A = 1 := by
  classical
  -- Choose the compatible canonical actions and dual automorphisms.
  obtain ⟨U₀, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  let m : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ : @Measure HermiteSobolev.HDual m := HermiteSobolev.completedMeasure P.1
  let : MeasurableSpace HermiteSobolev.HDual := m
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  have hn : (-r, -z) ≠ (0, 0) := by
    intro h
    apply hrz
    exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h))
      (neg_eq_zero.mp (congrArg Prod.snd h))
  have hmix := (HermiteSobolev.canonical_generator_mixing ι U R P G hG).1 (-r) (-z) hn
  let : IsProbabilityMeasure μ := hmix.1
  -- Covariance on one full event makes the pulled-back event almost invariant.
  obtain ⟨E, hE, hEone, hcov⟩ := busemann_shift_covariance_provider ι U R P W hW hrecall Z hZ B hB r z
  have hae : ∀ᵐ ω ∂μ, ω ∈ E := by
    apply (ae_mem_iff_measure_eq hE.nullMeasurableSet).2
    simpa using hEone
  have hpre : (G (.shift (-r) (-z))) ⁻¹' (B ⁻¹' A) =ᵐ[μ] B ⁻¹' A := by
    filter_upwards [hae] with ω hω
    have hc : signedCocycleShift r z (B (G (.shift (-r) (-z)) ω)) = B ω := by
      funext lam sig
      ext ⟨⟨s, x⟩, ⟨t, y⟩⟩
      have hh := hcov s x t y lam sig ω hω
      rw [← hG (.shift (-r) (-z))] at hh
      exact hh
    change (B (G (.shift (-r) (-z)) ω) ∈ A) = (B ω ∈ A)
    have hin := congrArg (fun S : Set SignedCocycle => B (G (.shift (-r) (-z)) ω) ∈ S) hinv
    change (signedCocycleShift r z (B (G (.shift (-r) (-z)) ω)) ∈ A) = _ at hin
    rw [hc] at hin
    exact hin.symm
  have hmeas : MeasurableSet (B ⁻¹' A) := hB.1 hA
  have hzero := zero_one_of_strong_mixing μ (G (.shift (-r) (-z))) hmix
    (B ⁻¹' A) hmeas hpre
  -- The literal pushforward law has the same mass as the pulled-back event.
  have hlaw : busemannLaw P.1 B A = μ (B ⁻¹' A) := Measure.map_apply hB.1 hA
  rw [hlaw]
  exact hzero

end KPZErgodicity

end
