module

public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import HermiteSobolev.Symmetry.DualActions
public import HermiteSobolev.Symmetry.NoiseCovariance
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenShiftCovariance

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- Finite-source CDRP Green ratios are invariant under shifts (`thm:bcov`). -/
theorem is_point_source_ratio_shift_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) (r z : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (a b s x t y v : ℝ),
        is_point_source_ratio (Z ω) a b s x t y v ↔
        is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (a+r) (b+z) (s+r) (x+z) (t+r) (y+z) v := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- The dual shift preserves the canonical law and pulls back the noise.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift (-r) (-z))) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift (-r) (-z), rfl⟩)
    change MeasurePreserving (G (.shift (-r) (-z)) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hnoise (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shiftFun r z f) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)) =ᵐ[P.1] W g := by
    have heq : U.1 (.shift r z) f = g :=
      Lp.ext ((U.property (.shift r z) f).trans hg.symm)
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG (.shift (-r) (-z)) f] with ω hω
    change W f ((G (.shift (-r) (-z)) : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe] at hω
    simpa only [HermiteSobolev.inverseSymmetry, neg_neg, heq] using hω
  have hcov := GreensCDRP.greenFunction_and_normalizedGreen_shift_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ r z
    (HermiteSobolev.dualSymmetry R (.shift (-r) (-z))) hmp hnoise
  -- The common covariance event also has full measure in the completion.
  filter_upwards [hcov] with ω hω
  have hg (a b u c : ℝ) (h : a < u) :
      AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
        (a+r) (b+z) (u+r) (c+z) ((add_lt_add_iff_right r).mpr h) =
      AppendixC.green (Z ω) a b u c h := by
    exact hω.2 a b u c 1 h
  intro a b s x t y v
  -- Translation preserves strict times, the denominator, and the ratio.
  constructor
  · rintro ⟨hs, ht, hp, hv⟩
    refine ⟨(add_lt_add_iff_right r).mpr hs, (add_lt_add_iff_right r).mpr ht, ?_, ?_⟩
    · rw [hg a b s x hs]; exact hp
    · rw [hg a b t y ht, hg a b s x hs]; exact hv
  · rintro ⟨hs, ht, hp, hv⟩
    have hs' : a < s := (add_lt_add_iff_right r).mp hs
    have ht' : a < t := (add_lt_add_iff_right r).mp ht
    refine ⟨hs', ht', ?_, ?_⟩
    · rw [hg a b s x hs'] at hp; exact hp
    · rw [hg a b t y ht', hg a b s x hs'] at hv; exact hv

end KPZErgodicity

end
