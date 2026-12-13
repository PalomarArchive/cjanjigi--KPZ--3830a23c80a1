module

public import KPZErgodicity.Frozen.AppendixC.InitialData.W1
public import KPZErgodicity.Frozen.AppendixC.InitialData.W2
public import KPZErgodicity.Frozen.AppendixC.InitialData.W3
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import Mathlib.Order.Filter.AtTopBot.Group

/-! Reflection of stationary cone conditions and ray asymptotics. -/

@[expose] public section

namespace KPZErgodicity.AppendixC
open Filter
open scoped Topology

private def rayReflection : PositiveReal ≃ NegativeReal where
  toFun x := ⟨-x.1, neg_neg_of_pos x.2⟩
  invFun x := ⟨-x.1, neg_pos.mpr x.2⟩
  left_inv x := by ext; exact neg_neg _
  right_inv x := by ext; exact neg_neg _

private lemma reflection_map :
    map rayReflection positiveInfinity = negativeInfinity := by
  rw [← comap_equiv_symm]
  simp only [positiveInfinity, negativeInfinity, comap_comap]
  change comap (fun x : NegativeReal => -(x : ℝ)) atTop = _
  change comap ((fun x : ℝ => -x) ∘ (fun x : NegativeReal => (x : ℝ))) atTop = _
  rw [← comap_comap]
  congr 1
  exact (OrderIso.neg ℝ).comap_atBot

private lemma reflection_map_symm :
    map rayReflection.symm negativeInfinity = positiveInfinity := by
  rw [← reflection_map, map_map]
  simp only [Equiv.symm_comp_self, map_id]

/-- Reflection preserves the cone and the two sign tests in `def:initF`. -/
theorem reflection_w (g : ℝ → PositiveReal) («λ» δ μ : ℝ) :
    (w1 (stationaryDatum (fun x => g (-x))) (-«λ») δ ↔
      w1 (stationaryDatum g) «λ» δ) ∧
    (w2 (stationaryDatum (fun x => g (-x))) (-«λ») δ ↔
      w2 (stationaryDatum g) «λ» δ) ∧
    (w3 (stationaryDatum (fun x => g (-x))) (-«λ») (-μ) ↔
      w3 (stationaryDatum g) «λ» μ) := by
  have hn : Function.Surjective (fun x : ℝ => -x) := (fun y => ⟨-y, neg_neg y⟩)
  have cone (x r : ℝ) : |x / r + -«λ»| = |(-x) / r + «λ»| := by
    rw [neg_div]
    have he : -(x / r) + «λ» = -(x / r + -«λ») := by ring
    rw [he, abs_neg]
  have sign (x : ℝ) : -«λ» * x = «λ» * (-x) := by ring
  have slope (x : ℝ) : -μ * x = μ * (-x) := by ring
  constructor
  · -- Substitute the reflected coordinate in the cone infimum.
    unfold w1 stationaryDatum
    simp_rw [cone, sign]
    rw [show (fun r : NegativeReal => _ ) = _ from ?_]
    funext r
    congr 1
    exact hn.iInf_comp (fun x : ℝ => ⨅ (_ : |x / (r : ℝ) + «λ»| ≤ δ),
      ((Real.log (g x : ℝ) - «λ» * x : ℝ) : EReal))
  constructor
  · -- The same substitution preserves the same-sign exterior.
    unfold w2 stationaryDatum
    simp_rw [cone, sign]
    apply Iff.of_eq
    apply congrArg (fun F : NegativeReal → EReal => Filter.limsup F negativeInfinity ≤ 0)
    funext r
    simpa only [abs_neg] using hn.iSup_comp (fun x : ℝ =>
      ⨆ (_ : 0 ≤ «λ» * x) (_ : δ ≤ |x / (r : ℝ) + «λ»|),
        (((Real.log (g x : ℝ) - «λ» * x) / (|(r : ℝ)| + |x|) : ℝ) : EReal))
  · -- Negate the opposite-tail witness together with the slope.
    unfold w3 stationaryDatum
    simp_rw [sign, slope]
    apply Iff.of_eq
    apply congrArg (fun F : NegativeReal → EReal => Filter.limsup F negativeInfinity ≤ 0)
    funext r
    simpa only [abs_neg] using hn.iSup_comp (fun x : ℝ =>
      ⨆ (_ : «λ» * x ≤ 0),
        (((Real.log (g x : ℝ) - μ * x) / (|(r : ℝ)| + |x|) : ℝ) : EReal))

/-- At negative slope, reflection exchanges the two ray conditions in
`specialW` (H31). -/
theorem g1_reflection_iff_g2
    (g : ℝ → PositiveReal) («λ» : ℝ) (hneg : «λ» < 0) :
    g1 (fun x => g (-x)) (-«λ») ↔ g2 g «λ» := by
  -- Reflection exchanges the two rays and leaves the absolute slope unchanged.
  have hp (x : PositiveReal) : |(x : ℝ)| = (x : ℝ) := abs_of_pos x.2
  have hn (x : NegativeReal) : |(x : ℝ)| = -(x : ℝ) := abs_of_neg x.2
  have ht : Tendsto (fun x : PositiveReal => Real.log (g (-x) : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 (-«λ»)) ↔
      Tendsto (fun x : NegativeReal => Real.log (g x : ℝ) / |(x : ℝ)|)
        negativeInfinity (𝓝 |«λ»|) := by
    rw [abs_of_neg hneg, ← reflection_map, tendsto_map'_iff]
    simp only [Function.comp_def, rayReflection, Equiv.coe_fn_mk,
      abs_neg, hp]
  have hs : Filter.limsup (fun x : NegativeReal =>
      ((Real.log (g (-x) : ℝ) / |(x : ℝ)| : ℝ) : EReal)) negativeInfinity =
      Filter.limsup (fun x : PositiveReal =>
        ((Real.log (g x : ℝ) / (x : ℝ) : ℝ) : EReal)) positiveInfinity := by
    rw [← reflection_map_symm, ← limsup_comp]
    simp only [Function.comp_def, rayReflection, Equiv.coe_fn_symm_mk,
      hn]
  unfold g1 g2
  rw [hs, ht, abs_of_neg hneg]
  exact and_comm

end KPZErgodicity.AppendixC
