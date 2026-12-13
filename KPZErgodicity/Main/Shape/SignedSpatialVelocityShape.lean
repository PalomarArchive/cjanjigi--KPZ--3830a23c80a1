module

public import KPZErgodicity.Main.Shape.BusemannVelocityFromShape
public import KPZErgodicity.Main.Shape.CesaroDenseCocycleBoxShape
public import KPZErgodicity.Main.Busemann.CesaroSignedSpatialLaw
public import KPZErgodicity.Main.Busemann.CesaroDenseSlopeOrder
public import KPZErgodicity.Main.Shape.CesaroAddedSlopeSignedIdentification
public import HermiteSobolev.Symmetry.TestActions
public import HermiteSobolev.Symmetry.L2Actions

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The signed limit lies between two dense slopes on a forward spatial
increment, by `dense_signed_slope_sequence` and the dense slope order. -/
theorem dense_signed_spatial_sandwich (D : Set ℝ) (hdense : Dense D)
    (c : DenseSlopeIndex D → ContinuousCocycle) (mu : ℝ) (sig : BusemannSign)
    (b : ContinuousCocycle)
    (hlim : ∀ q, dense_signed_limit D c mu sig q (b q))
    (horder : ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x y : ℝ, x ≤ y →
      c l ((t,x),(t,y)) ≤ c m ((t,x),(t,y)))
    (l u : D) (hl : (l : ℝ) < mu) (hu : mu < (u : ℝ))
    (t x y : ℝ) (hxy : x ≤ y) :
    c l ((t,x),(t,y)) ≤ b ((t,x),(t,y)) ∧
      b ((t,x),(t,y)) ≤ c u ((t,x),(t,y)) := by
  -- A single sequence approaches the chosen slope from the requested side.
  obtain ⟨s, hs, hside⟩ := dense_signed_slope_sequence D hdense mu sig
  have hbetween : ∀ᶠ n in atTop, (l : ℝ) ≤ s n ∧ (s n : ℝ) ≤ u := by
    filter_upwards [hs.eventually (Ioo_mem_nhds hl hu)] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have ht : Tendsto (fun n => c (s n) ((t,x),(t,y))) atTop
      (𝓝 (b ((t,x),(t,y)))) := by
    cases sig <;> exact (hlim _).comp hside.2
  -- Pass the two eventual dense-order inequalities to the limit.
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [hbetween] with n hn
    exact horder l (s n) hn.1 t x y hxy
  · apply le_of_tendsto ht
    filter_upwards [hbetween] with n hn
    exact horder (s n) u hn.2 t x y hxy

/-- Dense shape and spatial order yield the signed velocity estimate, using
`cocycleShapeError_velocity_uniform` and `dense_signed_limit_additive` (KE42,
`int-shape`). -/
theorem dense_signed_velocity_shape (D : Set ℝ) (hdense : Dense D)
    (c : D → ContinuousCocycle) (mu : ℝ) (sig : BusemannSign)
    (b : ContinuousCocycle)
    (hlim : ∀ q, dense_signed_limit D c mu sig q (b q))
    (hadd : ∀ l x y z, c l (x,y) + c l (y,z) = c l (x,z))
    (horder : ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x y : ℝ, x ≤ y →
      c l ((t,x),(t,y)) ≤ c m ((t,x),(t,y)))
    (hshape : ∀ l : D, Tendsto (cocycleExpandingBoxError (c l) l 1) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ a v : ℝ, A ≤ a →
      |b ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2) := by
  -- Choose dense slopes strictly on both sides and close to the target.
  obtain ⟨l, hlD, hl⟩ := hdense.exists_between (show mu - η/2 < mu by linarith)
  obtain ⟨u, huD, hu⟩ := hdense.exists_between (show mu < mu + η/2 by linarith)
  let L : D := ⟨l, hlD⟩
  let U : D := ⟨u, huD⟩
  obtain ⟨A₁, hA₁, hL⟩ := cocycleShapeError_velocity_uniform (c L) l (hshape L) (η/2) (by positivity)
  obtain ⟨A₂, hA₂, hU⟩ := cocycleShapeError_velocity_uniform (c U) u (hshape U) (η/2) (by positivity)
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), ?_⟩
  intro a v ha
  have ha0 : 0 ≤ a := le_of_lt (lt_of_lt_of_le hA₁ ((le_max_left _ _).trans ha))
  have hle := hL a v ((le_max_left _ _).trans ha)
  have hue := hU a v ((le_max_right _ _).trans ha)
  simp only [cocycleShapeError, sub_self, mul_zero, sub_zero] at hle hue
  have hba := dense_signed_limit_additive D hdense c mu sig b hlim hadd
  have hca (k : D) (x y : ℝ × ℝ) : c k (x,y) = -c k (y,x) := by
    have h₁ := hadd k x y x
    have h₂ := hadd k x x x
    linarith
  have hbb (x y : ℝ × ℝ) : b (x,y) = -b (y,x) := by
    have h₁ := hba x y x
    have h₂ := hba x x x
    linarith
  have hv : |v| ≤ 1 + v^2 := by
    have h := sq_nonneg (|v| - 1/2)
    nlinarith [sq_abs v]
  have hgapl : |l - mu| ≤ η/2 := by rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  have hgapu : |u - mu| ≤ η/2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hg (z : ℝ) (hz : |z - mu| ≤ η/2) :
      |(z-mu)*(a*v)| ≤ (η/2)*a*(1+v^2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0]
    have h₁ := mul_le_mul_of_nonneg_right hz (mul_nonneg ha0 (abs_nonneg v))
    have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ (η/2)*a by positivity)
    nlinarith
  have hgl := hg l hgapl
  have hgu := hg u hgapu
  rw [abs_le] at hle hue hgl hgu ⊢
  -- The order reverses on backward increments by cocycle antisymmetry.
  by_cases hv0 : 0 ≤ a*v
  · have hs := dense_signed_spatial_sandwich D hdense c mu sig b hlim horder L U hl.2 hu.1 (-a) 0 (a*v) hv0
    dsimp [L, U] at hs
    constructor <;> nlinarith [hle.1, hle.2, hue.1, hue.2, hgl.1, hgl.2, hgu.1, hgu.2]
  · have hs := dense_signed_spatial_sandwich D hdense c mu sig b hlim horder L U hl.2 hu.1 (-a) (a*v) 0 (le_of_not_ge hv0)
    have hb := hbb (-a,0) (-a,a*v)
    have hcL := hca L (-a,0) (-a,a*v)
    have hcU := hca U (-a,0) (-a,a*v)
    dsimp [L, U] at hs hcL hcU
    constructor <;> nlinarith [hle.1, hle.2, hue.1, hue.2, hgl.1, hgl.2, hgu.1, hgu.2]

/-- The CDRP signed cocycles simultaneously have the quadratic-weighted
spatial velocity shape, by `cesaro_dense_cocycle_box_shape_ae` and
`cesaro_limit_slope_order_completed_ae` (KE42, `int-shape`). -/
theorem signed_spatial_velocity_shape_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (mu : ℝ) (sig : BusemannSign)
      (η : ℝ), 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ v : ℝ,
        |F p mu sig ((-a,0),(-a,a*v)) - mu*(a*v)| ≤ η*a*(1+v^2) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  have hconstructed : is_cesaro_limit_law P BM D Z ν := ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  -- Use the action witnesses on the original Cesàro law and dense set.
  obtain ⟨A₀, hA, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let A : HermiteSobolev.L2Actions := ⟨A₀, hA⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι A
  let R : HermiteSobolev.TestActions ι A := ⟨R₀, hR⟩
  have hs := cesaro_dense_cocycle_box_shape_ae ι A R P W hW hrecall Z hZ BM hBM D ν hconstructed
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU hr hk ν S hS hw
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  -- Intersect the common events before choosing any slope, sign or tolerance.
  filter_upwards [hs, ho, hc, hF] with p hp ho hc hf
  intro mu sig η hη
  obtain ⟨A, hA, hbound⟩ := dense_signed_velocity_shape D hdense (extendedBusemann p)
    mu sig (F p mu sig) (hf mu sig) (fun l x y z => (hc l).1 x y z) ho
    (fun l => hp l 1 zero_lt_one) η hη
  exact ⟨A, hA, fun a ha v => hbound a v ha⟩

end KPZErgodicity

end
