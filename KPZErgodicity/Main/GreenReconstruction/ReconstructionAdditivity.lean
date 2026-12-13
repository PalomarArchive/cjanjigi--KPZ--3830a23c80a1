module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Additivity from `is_dense_green_ratio_limit` and `dense_signed_limit`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

private theorem dense_ratio_additivity
    {z : GreensCDRP.NormalizedGreenFunction} {lam : ℚ} {b : ContinuousCocycle}
    (h : is_dense_green_ratio_limit z lam b) :
    ∀ a c d : ℝ × ℝ, b (a, c) + b (c, d) = b (a, d) := by
  -- Cancel the middle Green value for rational endpoints.
  have hrat (a c d : ℚ × ℚ) :
      b (rationalCocycleEndpoint (a, c)) + b (rationalCocycleEndpoint (c, d)) =
        b (rationalCocycleEndpoint (a, d)) := by
    obtain ⟨u, hu, htu⟩ := h (a, c)
    obtain ⟨v, hv, htv⟩ := h (c, d)
    obtain ⟨w, hw, htw⟩ := h (a, d)
    have heq : (fun n => u n * v n) =ᶠ[atTop] w := by
      filter_upwards [hu, hv, hw] with n hn₁ hn₂ hn₃
      obtain ⟨_, _, hp₁, h₁⟩ := hn₁
      obtain ⟨_, _, hp₂, h₂⟩ := hn₂
      obtain ⟨_, _, _, h₃⟩ := hn₃
      rw [h₁, h₂, h₃]
      exact div_mul_div_cancel₀' (ne_of_gt hp₂) _ _
    have ht := tendsto_nhds_unique ((htu.mul htv).congr' heq) htw
    apply Real.exp_injective
    simpa only [Real.exp_add] using ht
  -- Extend over the dense product of three rational endpoint grids.
  have hdense : DenseRange (fun q : (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) =>
      (((q.1.1 : ℝ), (q.1.2 : ℝ)),
       (((q.2.1.1 : ℝ), (q.2.1.2 : ℝ)), ((q.2.2.1 : ℝ), (q.2.2.2 : ℝ))))) :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
      ((Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
        (Rat.denseRange_cast.prodMap Rat.denseRange_cast))
  have hc₁ : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      b (q.1, q.2.1) + b (q.2.1, q.2.2)) := by fun_prop
  have hc₂ : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      b (q.1, q.2.2)) := by fun_prop
  have heq := hdense.equalizer hc₁ hc₂ (funext fun q => hrat q.1 q.2.1 q.2.2)
  intro a c d
  exact congrFun heq (a, c, d)

/-- The `is_original_noise_busemann` reconstruction is additive on one common event. -/
theorem original_noise_busemann_additivity
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ (lam : ℝ) (sig : BusemannSign) (r x s y t z : ℝ),
        B ω lam sig ((r,x),(s,y)) + B ω lam sig ((s,y),(t,z)) =
          B ω lam sig ((r,x),(t,z)) := by
  filter_upwards [hB.2.2.2] with ω hω
  have hrat (lam : ℚ) (a c d : ℝ × ℝ) := dense_ratio_additivity (hω.1 lam) a c d
  intro lam sig r x s y t z
  -- Approach each sign by a nontrivial one-sided rational sequence.
  cases sig with
  | minus =>
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictMono_tendsto lam
    let uD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
    have htD : Tendsto uD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[<] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
    have h₁ := (hω.2 lam .minus ((r,x),(s,y))).comp htD
    have h₂ := (hω.2 lam .minus ((s,y),(t,z))).comp htD
    have h₃ := (hω.2 lam .minus ((r,x),(t,z))).comp htD
    exact tendsto_nhds_unique ((h₁.add h₂).congr' (Eventually.of_forall
      (fun n => hrat (u n) (r,x) (s,y) (t,z)))) h₃
  | plus =>
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
    let uD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
    have htD : Tendsto uD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
    have h₁ := (hω.2 lam .plus ((r,x),(s,y))).comp htD
    have h₂ := (hω.2 lam .plus ((s,y),(t,z))).comp htD
    have h₃ := (hω.2 lam .plus ((r,x),(t,z))).comp htD
    exact tendsto_nhds_unique ((h₁.add h₂).congr' (Eventually.of_forall
      (fun n => hrat (u n) (r,x) (s,y) (t,z)))) h₃

end KPZErgodicity
end
