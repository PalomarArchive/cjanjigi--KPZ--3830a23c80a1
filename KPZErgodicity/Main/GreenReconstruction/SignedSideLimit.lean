module

public import KPZErgodicity.Main.GreenReconstruction.GreenSignedFamily
public import Mathlib.Topology.Instances.Real.Lemmas
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

-- Extract an explicit rational neighborhood from the signed reconstruction limit.
private theorem rational_near
    {c : DenseSlopeIndex rationalBusemannSlopes → ContinuousCocycle}
    {a v : ℝ} {sig : BusemannSign} {q : (ℝ × ℝ) × (ℝ × ℝ)}
    (h : dense_signed_limit rationalBusemannSlopes c a sig q v) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℚ, |(r : ℝ) - a| < δ →
      (match sig with | .minus => (r : ℝ) < a | .plus => a < (r : ℝ)) →
      |c ⟨(r : ℝ), ⟨r, rfl⟩⟩ q - v| < ε := by
  cases sig <;> simp only [dense_signed_limit] at h ⊢
  all_goals
   have he := (Metric.tendsto_nhds.mp h ε hε)
   obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp he
   obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs
   refine ⟨δ, hδ, ?_⟩
   intro r hr hside
   apply hsub
   apply hball
   constructor
   · simpa only [Metric.mem_ball, Real.dist_eq] using hr
   · simpa only [Set.mem_Iio, Set.mem_Ioi] using hside

-- A rational close to the moving slope can lie on either prescribed side while
-- remaining in the fixed neighborhood of the target slope.
private theorem signed_side_limit
    {c : DenseSlopeIndex rationalBusemannSlopes → ContinuousCocycle}
    {b : ℝ → BusemannSign → ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)}
    (h : ∀ a sig, dense_signed_limit rationalBusemannSlopes c a sig q (b a sig))
    (a : ℝ) (sig : BusemannSign) :
    Tendsto (fun x => b x sig) (𝓝[<] a) (𝓝 (b a .minus)) ∧
    Tendsto (fun x => b x sig) (𝓝[>] a) (𝓝 (b a .plus)) := by
  constructor
  · apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, htarget⟩ := rational_near (h a .minus) (ε / 2) (by linarith)
    refine ⟨δ / 2, by linarith, ?_⟩
    intro x hx hxa
    have hxa' : |x - a| < δ / 2 := by simpa only [Real.dist_eq] using hxa
    have hx' : x < a := hx
    obtain ⟨η, hη, hmove⟩ := rational_near (h x sig) (ε / 2) (by linarith)
    cases sig with
    | minus =>
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show max (x - η) (a - δ) < x by
        simp only [max_lt_iff]; constructor <;> linarith [abs_sub_lt_iff.mp hxa'])
      have hm := hmove r (by rw [abs_sub_lt_iff]; constructor <;> linarith [le_max_left (x-η) (a-δ)]) hr₂
      have ht := htarget r (by rw [abs_sub_lt_iff]; constructor <;> linarith [le_max_right (x-η) (a-δ)]) (by linarith)
      rw [Real.dist_eq, abs_sub_lt_iff] at *
      constructor <;> linarith
    | plus =>
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show x < min (x + η) a by simp only [lt_min_iff]; constructor <;> linarith)
      have hm := hmove r (by rw [abs_sub_lt_iff]; constructor <;> linarith [min_le_left (x+η) a]) hr₁
      have ht := htarget r (by rw [abs_sub_lt_iff]; constructor <;> linarith [min_le_right (x+η) a, abs_sub_lt_iff.mp hxa']) (by linarith [min_le_right (x+η) a])
      rw [Real.dist_eq, abs_sub_lt_iff] at *
      constructor <;> linarith
  · apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, htarget⟩ := rational_near (h a .plus) (ε / 2) (by linarith)
    refine ⟨δ / 2, by linarith, ?_⟩
    intro x hx hxa
    have hxa' : |x - a| < δ / 2 := by simpa only [Real.dist_eq] using hxa
    have hx' : a < x := hx
    obtain ⟨η, hη, hmove⟩ := rational_near (h x sig) (ε / 2) (by linarith)
    cases sig with
    | minus =>
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show max (x - η) a < x by simp only [max_lt_iff]; constructor <;> linarith)
      have hm := hmove r (by rw [abs_sub_lt_iff]; constructor <;> linarith [le_max_left (x-η) a]) hr₂
      have ht := htarget r (by rw [abs_sub_lt_iff]; constructor <;> linarith [le_max_right (x-η) a, abs_sub_lt_iff.mp hxa']) (by linarith [le_max_right (x-η) a])
      rw [Real.dist_eq, abs_sub_lt_iff] at *
      constructor <;> linarith
    | plus =>
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show x < min (x + η) (a + δ) by
        simp only [lt_min_iff]; constructor <;> linarith [abs_sub_lt_iff.mp hxa'])
      have hm := hmove r (by rw [abs_sub_lt_iff]; constructor <;> linarith [min_le_left (x+η) (a+δ)]) hr₁
      have ht := htarget r (by rw [abs_sub_lt_iff]; constructor <;> linarith [min_le_right (x+η) (a+δ)]) (by linarith)
      rw [Real.dist_eq, abs_sub_lt_iff] at *
      constructor <;> linarith

/-- `original-signed-side-limit`: the accepted signed reconstruction in
`is_original_noise_busemann` and `dense_signed_limit` gives both one-sided slope
limits for both signs and all endpoints on the same event. -/
theorem original_noise_busemann_signed_side_limit
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ (s x t y lam : ℝ) (sig : BusemannSign),
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[<] lam)
          (𝓝 (B ω lam .minus ((s,x),(t,y)))) ∧
        Tendsto (fun mu : ℝ => B ω mu sig ((s,x),(t,y))) (𝓝[>] lam)
          (𝓝 (B ω lam .plus ((s,x),(t,y)))) := by
  -- Use the simultaneous reconstruction event directly.
  filter_upwards [hB.2.2.2] with ω hω
  intro s x t y lam sig
  exact signed_side_limit (hω.2 · · ((s,x),(t,y))) lam sig

end KPZErgodicity

end
