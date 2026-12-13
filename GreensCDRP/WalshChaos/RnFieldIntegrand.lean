module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.WalshChaos.ChaosMild

/-!
# The field times the heat kernel solves the mild equation at each point

Interface of helper item X6b (Run 035 plan revision 2.1, §4.3, row X6b). Let `Z` be a continuous
modification of the normalized chaos series (`IsNormalizedGreenField`), `β ≠ 0`, and `J` a Walsh integral from
`s` for a filtration `G` compatible with the noise. For `t > s` and `x`, the integrand
`(ω, (r, z)) ↦ 1_{(s,t)}(r) ρ(t − r, x − z) ρ(r − s, z − y) Z_ω((s, y, r, z), β)` (extended by `0`
for `r ≤ s`) is the class of an element `X` of the Walsh domain `𝒫₂`, and
`ρ(t − s, x − y) Z((s, y, t, x), β) = ρ(t − s, x − y) + β J(X)` almost surely: the mild equation
of `eq:Greens` at `(t, x)`, as used by part (vi) of `thm:rnreg` (V7), the second moments (V5)
and the superposition (F5, F6).

Proof (calibration): X6a with `V(r, z) = ρ(r − s, z − y) (Z((s, y, r, z), β) − 1)`, which
`IsNormalizedGreenField` gives as the sum of the unnormalized chaos series; then the almost-everywhere
sections identify `X` with the jointly measurable integrand (V6, heat-kernel measurability).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- X6b. Let `Z` be a continuous modification of the normalized chaos series of the noise `W`,
`J` a Walsh integral from `s` for a filtration `G` compatible with `W`, and `β ≠ 0`. For `t > s`
and `x`, some `X ∈ 𝒫₂` is the class of
`(ω, (r, z)) ↦ 1_{(s,t)}(r) ρ(t − r, x − z) ρ(r − s, z − y) Z_ω((s, y, r, z), β)` (`0` for
`r ≤ s`), and `ρ(t − s, x − y) Z((s, y, t, x), β) = ρ(t − s, x − y) + β J(X)` almost surely (`thm:rnreg`). -/
theorem exists_walshDomain_heat_mul_rnField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SigmaFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J) (y β : ℝ)
    (hβ : β ≠ 0) (t x : ℝ) (hst : s < t) :
    ∃ X : walshDomain P s G,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        (fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
          heat (t - p.2.1) (x - p.2.2) *
          (if h : s < p.2.1 then
            heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0)) ∧
      (fun ω => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β)) =ᵐ[P]
        fun ω => heat (t - s) (x - y) + β * (J X : Ω → ℝ) ω := by
  obtain ⟨hZm, I, hI, hpt⟩ := hZ
  -- The normalized chaos sums at the points `(s, y, r, z)` with `r > s`.
  have hex : ∀ (r z : ℝ) (hr : s < r), ∃ V : Lp ℝ 2 P,
      HasChaosSeriesSum P I β (fun k q => rhoK k s y r z q / heat (r - s) (z - y)) V ∧
      (fun ω => Z ω (⟨(s, y, r, z), hr.le⟩, β)) =ᵐ[P] fun ω => 1 + V ω :=
    fun r z hr => (hpt s y r z β hr.le).1 hr
  choose! V' hV'c hV'Z using hex
  -- The unnormalized chaos sums `ρ(r − s, z − y) V'(r, z)`.
  have hVc : ∀ r z : ℝ, s < r → HasChaosSeriesSum P I β (fun k q => rhoK k s y r z q)
      ((fun r z => heat (r - s) (z - y) • V' r z) r z) := by
    intro r z hr
    obtain ⟨g, hg, hconv⟩ := hV'c r z hr
    have hpos := HeatKernel.heat_pos (sub_pos.2 hr) (z - y)
    refine ⟨fun k => heat (r - s) (z - y) • g k, fun k hk => ?_, ?_⟩
    · filter_upwards [hg k hk, Lp.coeFn_smul (heat (r - s) (z - y)) (g k)] with p h1 h2
      rw [h2, Pi.smul_apply, h1, smul_eq_mul]
      field_simp
    · refine (hconv.const_smul (heat (r - s) (z - y))).congr fun n => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_comm]
  obtain ⟨X, hXsec, hXJ⟩ := exists_walshDomain_chaos_mild P W s G hG J hJ I hI y β hβ
    (fun r z => heat (r - s) (z - y) • V' r z) hVc t x hst
  refine ⟨X, ?_, ?_⟩
  · -- The integrand: identify the sections, then use joint measurability.
    have hHm : Measurable (fun p : Ω × (ℝ × ℝ) =>
        (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 * heat (t - p.2.1) (x - p.2.2) *
          (if h : s < p.2.1 then
            heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0)) := by
      have hd := measurable_field_dite Z hZm s y β
      have e : (fun p : Ω × (ℝ × ℝ) =>
          (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 * heat (t - p.2.1) (x - p.2.2) *
            (if h : s < p.2.1 then
              heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0)) =
          fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
            heat (t - p.2.1) (x - p.2.2) * heat (p.2.1 - s) (p.2.2 - y) *
            (if h : s < p.2.1 then Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0) := by
        funext p
        by_cases h : s < p.2.1
        · simp only [h, ↓reduceDIte]
          ring
        · simp only [h, ↓reduceDIte, mul_zero]
      rw [e]
      refine (((Measurable.indicator measurable_const measurableSet_Ioo).comp
        (f := fun p : Ω × (ℝ × ℝ) => p.2.1) (by fun_prop)).mul
        (measurable_heat.comp (f := fun p : Ω × (ℝ × ℝ) => (t - p.2.1, x - p.2.2))
          (by fun_prop))).mul
        (measurable_heat.comp (f := fun p : Ω × (ℝ × ℝ) => (p.2.1 - s, p.2.2 - y))
          (by fun_prop)) |>.mul hd
    have hm : MeasurableSet {p : Ω × (ℝ × ℝ) |
        ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) p =
          (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 * heat (t - p.2.1) (x - p.2.2) *
            (if h : s < p.2.1 then
              heat (p.2.1 - s) (p.2.2 - y) * Z p.1 (⟨(s, y, p.2.1, p.2.2), h.le⟩, β) else 0)} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable hHm
    refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
    refine (Measure.ae_ae_comm hm).mpr ?_
    filter_upwards [hXsec] with q hq
    by_cases hr : s < q.1
    · filter_upwards [hq, hV'Z q.1 q.2 hr,
        Lp.coeFn_smul (heat (q.1 - s) (q.2 - y)) (V' q.1 q.2)] with ω h1 h2 h3
      rw [h1, h3, Pi.smul_apply, smul_eq_mul]
      simp only [hr, ↓reduceDIte]
      rw [h2]
      ring
    · filter_upwards [hq] with ω h1
      rw [h1, Set.indicator_of_notMem (fun h => hr h.1), zero_mul, zero_mul, zero_mul]
  · -- The equation at `(t, x)`.
    filter_upwards [hV'Z t x hst, hXJ, Lp.coeFn_smul (heat (t - s) (x - y)) (V' t x)]
      with ω h1 h2 h3
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, ← mul_assoc β β⁻¹, mul_inv_cancel₀ hβ, one_mul]
    ring

end GreensCDRP

end
