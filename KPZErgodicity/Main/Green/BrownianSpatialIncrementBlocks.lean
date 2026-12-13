module

public import PathLaws.Brownian.TwoSided

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws

noncomputable section

namespace KPZErgodicity

/-- The separated finite increment vectors of `IsTwoSidedBrownianReal` are
independent, including touching endpoints, as in the spatial mixing run plan. -/
theorem brownian_spatial_increment_blocks_indep
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B μ) {p q : ℕ} {R a : ℝ}
    (hR : 0 ≤ R) (ha : 2 * R ≤ a) (s : Fin p → ℝ) (t : Fin q → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (-R) R) (ht : ∀ j, t j ∈ Set.Icc (-R) R) :
    IndepFun (fun ω i => B ω (s i) - B ω (-R))
      (fun ω j => B ω (a + t j) - B ω (a - R)) μ := by
  classical
  let X : Fin p → Ω → ℝ := fun i ω => B ω (s i) - B ω (-R)
  let Y : Fin q → Ω → ℝ := fun j ω => B ω (a + t j) - B ω (a - R)
  have hg := (isTwoSidedBrownianReal_iff_gaussian_provider.mp hB).1
  have := hg.isProbabilityMeasure
  -- Each increment is a linear image of two evaluations of the same process.
  have hXY : IsGaussianProcess (Sum.elim X Y) μ := by
    apply hg.of_isGaussianProcess
    intro k
    cases k with
    | inl i =>
      exact ⟨{s i, -R}, {
        toFun f := f ⟨s i, by simp⟩ - f ⟨-R, by simp⟩
        map_add' f g := by simp; ring
        map_smul' c f := by simp; ring }, fun ω => rfl⟩
    | inr j =>
      exact ⟨{a + t j, a - R}, {
        toFun f := f ⟨a + t j, by simp⟩ - f ⟨a - R, by simp⟩
        map_add' f g := by simp; ring
        map_smul' c f := by simp; ring }, fun ω => rfl⟩
  -- Ordered endpoints make the four-term cross-covariance vanish.
  have hcov (i : Fin p) (j : Fin q) : cov[X i, Y j; μ] = 0 := by
    have hsi := hs i
    have htj := ht j
    have horder : s i ≤ a - R := by linarith [hsi.2]
    have hleft : -R ≤ s i := hsi.1
    have hright : a - R ≤ a + t j := by linarith [htj.1]
    change cov[fun ω => B ω (s i) - B ω (-R),
      fun ω => B ω (a + t j) - B ω (a - R); μ] = 0
    rw [covariance_fun_sub_fun_sub (hg.hasGaussianLaw_eval _).memLp_two
      (hg.hasGaussianLaw_eval _).memLp_two (hg.hasGaussianLaw_eval _).memLp_two
      (hg.hasGaussianLaw_eval _).memLp_two]
    have hc := (isTwoSidedBrownianReal_iff_gaussian_provider.mp hB).2
    have heval (x y : ℝ) : cov[fun ω => B ω x, fun ω => B ω y; μ] =
        twoSidedBrownianCovariance x y := by
      rw [covariance_eq_sub (hg.hasGaussianLaw_eval x).memLp_two
        (hg.hasGaussianLaw_eval y).memLp_two, (hc.1 x).2, (hc.1 y).2, zero_mul, sub_zero]
      exact (hc.2 x y).2
    simp_rw [heval, twoSidedBrownianCovariance]
    rw [abs_of_nonpos (show s i - (a + t j) ≤ 0 by linarith),
      abs_of_nonpos (show s i - (a - R) ≤ 0 by linarith),
      abs_of_nonpos (show -R - (a + t j) ≤ 0 by linarith),
      abs_of_nonpos (show -R - (a - R) ≤ 0 by linarith)]
    ring
  exact hXY.indepFun_of_covariance_eq_zero
    (fun i => (hXY.hasGaussianLaw_eval (.inl i)).aemeasurable)
    (fun j => (hXY.hasGaussianLaw_eval (.inr j)).aemeasurable) hcov

/-- `IsTwoSidedBrownianReal.reanchor_provider` preserves the full path law,
as used in the spatial mixing run plan. -/
theorem brownian_reanchor_path_map_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : IsTwoSidedBrownianReal B μ) (c : ℝ) :
    μ.map (fun ω => reanchorPath c (B ω)) = μ.map B :=
  (hB.reanchor_provider c).2.map_eq

end KPZErgodicity
