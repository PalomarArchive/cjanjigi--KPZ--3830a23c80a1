module

public import KPZErgodicity.Main.Shape.SignedSpatialVelocityShape

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The radius-one box shape bounds the same-time dense cocycle error at
large scales, as a consequence of `cocycleShapeLogError_eventually_le`
(`bus:exp`). -/
theorem dense_cocycle_spatial_error_large (b : ContinuousCocycle) (mu : ℝ)
    (hshape : Tendsto (cocycleExpandingBoxError b mu 1) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t x : ℝ, A ≤ max |t| |x| →
      |cocycleShapeError b mu ((t, 0), (t, x))| ≤ η * (|t| + |x|) := by
  -- The accepted box theorem gives small error at every sufficiently large integer scale.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (cocycleShapeLogError_eventually_le b mu hshape (η / 2) (by positivity))
  let A : ℝ := max 1 ((N : ℝ) + 2)
  refine ⟨A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro t x ht
  let R : ℝ := max |t| |x|
  have hR1 : 1 ≤ R := (le_max_left _ _).trans ht
  have hRN : (N : ℝ) + 2 ≤ R := (le_max_right _ _).trans ht
  let n : ℕ+ := ⟨Nat.ceil R + 1, by omega⟩
  have hnlo : R ≤ (n : ℝ) := by
    have hc := Nat.le_ceil R
    dsimp [n]
    push_cast
    linarith
  have hnhi : (n : ℝ) < R + 2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    dsimp [n]
    push_cast
    linarith
  have hNle : N ≤ n := by
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hnreal
  have hbox : ((t, 0), (t, x)) ∈ cocycleExpandingBox 1 n := by
    change |t| ≤ 1 * (n : ℝ) ∧ |(0 : ℝ)| ≤ 1 * (n : ℝ) ∧
      |t| ≤ 1 * (n : ℝ) ∧ |x| ≤ 1 * (n : ℝ)
    simp only [one_mul, abs_zero]
    have ht' : |t| ≤ (n : ℝ) := (le_max_left _ _).trans hnlo
    have hx' : |x| ≤ (n : ℝ) := (le_max_right _ _).trans hnlo
    exact ⟨ht', by positivity, ht', hx'⟩
  have hb := hN n hNle _ hbox
  -- The ceiling costs at most a fixed factor once the scale exceeds one.
  have hsum : R ≤ |t| + |x| := max_le (by linarith [abs_nonneg x])
    (by linarith [abs_nonneg t])
  have hn : (n : ℝ) ≤ 2 * (|t| + |x|) := by linarith
  have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ η / 2 by positivity)
  nlinarith

/-- Dense shape and slope order bound every signed spatial increment on a
common large scale, using `dense_signed_spatial_sandwich` (`bus:exp`). -/
theorem dense_signed_spatial_error_large (D : Set ℝ) (hdense : Dense D)
    (c : D → ContinuousCocycle) (mu : ℝ) (sig : BusemannSign)
    (b : ContinuousCocycle)
    (hlim : ∀ q, dense_signed_limit D c mu sig q (b q))
    (hadd : ∀ l x y z, c l (x,y) + c l (y,z) = c l (x,z))
    (horder : ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x y : ℝ, x ≤ y →
      c l ((t,x),(t,y)) ≤ c m ((t,x),(t,y)))
    (hshape : ∀ l : D, Tendsto (cocycleExpandingBoxError (c l) l 1) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t x : ℝ, A ≤ max |t| |x| →
      |b ((t,0),(t,x)) - mu*x| ≤ η * (|t| + |x|) := by
  -- Choose dense slopes close enough to absorb the slope gaps.
  obtain ⟨l, hlD, hl⟩ := hdense.exists_between (show mu - η/2 < mu by linarith)
  obtain ⟨u, huD, hu⟩ := hdense.exists_between (show mu < mu + η/2 by linarith)
  let L : D := ⟨l, hlD⟩
  let U : D := ⟨u, huD⟩
  obtain ⟨A₁, hA₁, hL⟩ := dense_cocycle_spatial_error_large (c L) l (hshape L) (η/2) (by positivity)
  obtain ⟨A₂, hA₂, hU⟩ := dense_cocycle_spatial_error_large (c U) u (hshape U) (η/2) (by positivity)
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), ?_⟩
  intro t x ht
  have hle := hL t x ((le_max_left _ _).trans ht)
  have hue := hU t x ((le_max_right _ _).trans ht)
  simp only [cocycleShapeError, sub_self, mul_zero, sub_zero] at hle hue
  have hba := dense_signed_limit_additive D hdense c mu sig b hlim hadd
  have hca (k : D) (a d : ℝ × ℝ) : c k (a,d) = -c k (d,a) := by
    have h₁ := hadd k a d a
    have h₂ := hadd k a a a
    linarith
  have hbb (a d : ℝ × ℝ) : b (a,d) = -b (d,a) := by
    have h₁ := hba a d a
    have h₂ := hba a a a
    linarith
  have hgapl : |l - mu| ≤ η/2 := by rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  have hgapu : |u - mu| ≤ η/2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hg (z : ℝ) (hz : |z - mu| ≤ η/2) :
      |(z-mu)*x| ≤ (η/2) * (|t| + |x|) := by
    rw [abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right hz (abs_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_left (show |x| ≤ |t| + |x| by linarith [abs_nonneg t])
      (show 0 ≤ η/2 by positivity)
    exact h₁.trans h₂
  have hgl := hg l hgapl
  have hgu := hg u hgapu
  rw [abs_le] at hle hue hgl hgu ⊢
  -- Reverse the dense order for negative increments using antisymmetry.
  by_cases hx : 0 ≤ x
  · have hs := dense_signed_spatial_sandwich D hdense c mu sig b hlim horder L U hl.2 hu.1 t 0 x hx
    dsimp [L, U] at hs
    constructor <;> nlinarith [hle.1, hle.2, hue.1, hue.2, hgl.1, hgl.2, hgu.1, hgu.2]
  · have hs := dense_signed_spatial_sandwich D hdense c mu sig b hlim horder L U hl.2 hu.1 t x 0 (le_of_not_ge hx)
    have hb := hbb (t,0) (t,x)
    have hcL := hca L (t,0) (t,x)
    have hcU := hca U (t,0) (t,x)
    dsimp [L, U] at hs hcL hcU
    constructor <;> nlinarith [hle.1, hle.2, hue.1, hue.2, hgl.1, hgl.2, hgu.1, hgu.2]

/-- The CDRP signed cocycles simultaneously satisfy the large-scale spatial
bound, by `cesaro_dense_cocycle_box_shape_ae` and
`cesaro_limit_slope_order_completed_ae` (`bus:exp`). -/
theorem signed_spatial_error_large_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [MeasureTheory.IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (mu : ℝ) (sig : BusemannSign)
      (η : ℝ), 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ t x : ℝ,
        A ≤ max |t| |x| →
        |F p mu sig ((t,0),(t,x)) - mu*x| ≤ η * (|t| + |x|) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : MeasureTheory.IsProbabilityMeasure ν := hprob
  have hconstructed : is_cesaro_limit_law P BM D Z ν := ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  obtain ⟨A₀, hA, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let A : HermiteSobolev.L2Actions := ⟨A₀, hA⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι A
  let R : HermiteSobolev.TestActions ι A := ⟨R₀, hR⟩
  -- The continuous box theorem already supplies the moment and Borel–Cantelli estimates.
  have hs := cesaro_dense_cocycle_box_shape_ae ι A R P W hW hrecall Z hZ BM hBM D ν hconstructed
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU hr hk ν S hS hw
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  -- Intersect the common events before choosing slope, sign, time, or tolerance.
  filter_upwards [hs, ho, hc, hF] with p hp ho hc hf
  intro mu sig η hη
  exact dense_signed_spatial_error_large D hdense (extendedBusemann p) mu sig (F p mu sig)
    (hf mu sig) (fun l x y z => (hc l).1 x y z) ho
    (fun l => hp l 1 zero_lt_one) η hη

end KPZErgodicity

end
