module

public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import HermiteSobolev.Symmetry.DualActions
public import HermiteSobolev.Symmetry.NoiseCovariance
public import GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenShearCovariance

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- Finite-source CDRP Green ratios acquire the endpoint exponential under shear
(`thm:bcov`, `bus-shear`). -/
theorem is_point_source_ratio_shear_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) (r c : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (a z s x t y v : ℝ),
        is_point_source_ratio (Z ω) a z s x t y v ↔
        is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shear r c) ω))
          a (z - c * (a - r)) s (x - c * (s - r)) t (y - c * (t - r))
          (Real.exp (c * (y - x) - c ^ 2 / 2 * (t - s)) * v) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- The canonical dual automorphism preserves measure and transforms white noise.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shear r c)) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shear r c, rfl⟩)
    change MeasurePreserving (G (.shear r c) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hnoise (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shearFun r (-c) f) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R (.shear r c) ω)) =ᵐ[P.1] W g := by
    have heq : U.1 (.shear r (-c)) f = g :=
      Lp.ext ((U.property (.shear r (-c)) f).trans hg.symm)
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG (.shear r c) f] with ω hω
    change W f ((G (.shear r c) : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe] at hω
    simpa only [HermiteSobolev.inverseSymmetry, heq] using hω
  have hcov := GreensCDRP.greenFunction_and_normalizedGreen_shear_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ r (-c)
    (HermiteSobolev.dualSymmetry R (.shear r c)) hmp hnoise
  -- Completion leaves the a.e. filter unchanged; use the common strict-time event.
  filter_upwards [hcov] with ω hω
  have hg (a z u b : ℝ) (h : a < u) :
      AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shear r c) ω))
        a (z - c * (a - r)) u (b - c * (u - r)) h =
      Real.exp (c * (b - z) - c ^ 2 / 2 * (u - a)) *
        AppendixC.green (Z ω) a z u b h := by
    have hh := hω.2 a z u b 1 h
    simp only [neg_mul, ← sub_eq_add_neg, neg_sq] at hh
    change Real.exp (-(c * (b - z)) + c ^ 2 * (u - a) / 2) *
      AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shear r c) ω))
        a (z - c * (a - r)) u (b - c * (u - r)) h = _ at hh
    have he : Real.exp (c * (b - z) - c ^ 2 / 2 * (u - a)) *
        Real.exp (-(c * (b - z)) + c ^ 2 * (u - a) / 2) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1; congr 1; ring
    calc
      _ = (Real.exp (c * (b - z) - c ^ 2 / 2 * (u - a)) *
          Real.exp (-(c * (b - z)) + c ^ 2 * (u - a) / 2)) * _ := by rw [he, one_mul]
      _ = _ := by rw [mul_assoc, hh]; rfl
  intro a z s x t y v
  have he : Real.exp (c * (y - z) - c ^ 2 / 2 * (t - a)) =
      Real.exp (c * (y - x) - c ^ 2 / 2 * (t - s)) *
        Real.exp (c * (x - z) - c ^ 2 / 2 * (s - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- Both strict time witnesses survive; positive exponential factors preserve the denominator.
  constructor
  · rintro ⟨hs, ht, hp, hv⟩
    refine ⟨hs, ht, ?_, ?_⟩
    · rw [hg a z s x hs]
      exact mul_pos (Real.exp_pos _) hp
    · rw [hg a z t y ht, hg a z s x hs, he, hv]
      field_simp
  · rintro ⟨hs, ht, hp, hv⟩
    rw [hg a z s x hs] at hp
    have hp' : 0 < AppendixC.green (Z ω) a z s x hs :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hp
    refine ⟨hs, ht, hp', ?_⟩
    rw [hg a z t y ht, hg a z s x hs, he] at hv
    have hex := Real.exp_ne_zero (c * (y - x) - c ^ 2 / 2 * (t - s))
    have hes := Real.exp_ne_zero (c * (x - z) - c ^ 2 / 2 * (s - a))
    field_simp at hv ⊢
    nlinarith [hv]

end KPZErgodicity

end
