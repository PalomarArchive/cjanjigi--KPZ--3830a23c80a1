module

public import GreensCDRP.Frozen.Assumptions.MildSolution
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Analysis.VolterraBound
import GreensCDRP.Walsh.Defs
import Mathlib.MeasureTheory.Measure.Prod

import GreensCDRP.Walsh.IntegralUnique

/-!
# V4: uniqueness in the class of mild solutions

Interface of helper item V4 (Run 035 plan, revision 2.1, §4.4, row V4; route §2.2, L3). Two
mild solutions of `U(t,x) = J₀(t,x) + β ∫_s^t ∫ ρ(t − r, x − z) U(r,z) W(dz dr)` in the class
`IsMildSolution`, for the same `W`, `s`, `G`, `β` and initial term `J₀`, are modifications of each
other: for every `t > s` and `x`, `U(t,x) = V(t,x)` almost surely.

Route: the Walsh integrals of the two solutions coincide, because they agree on the elementary
integrands, whose span is dense in `𝒫₂`. Then `w = U − V` satisfies `w(t,x) = β J(X_U − X_V)`
almost surely, so by the isometry and Tonelli `f(t,x) = E|w(t,x)|²` satisfies
`f(t,x) = β² ∫_s^t ∫ ρ(t − r, x − z)² f(r,z) dz dr`, and the right-hand integral is
`‖X_U − X_V‖² < ∞`. The Volterra bound V3 with source `c = 0` gives `f = 0`. Neither the white
noise property of `W` nor the compatibility of `G` is used, and of `P` only s-finiteness (Tonelli).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- `∫ ‖f‖² = ‖f‖₂²` in `ℝ≥0∞`. -/
private lemma lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_ofNat]
  simpa only [Nat.cast_ofNat, one_div] using
    (ENNReal.rpow_inv_natCast_pow (by decide : (2 : ℕ) ≠ 0) (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ)).symm

/-- `‖a‖ₑ² = ofReal (a²)` for a real `a`. -/
private lemma enorm_sq_eq_ofReal_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

/-- A process jointly measurable on `Ω × (s, ∞) × ℝ` agrees, at times `r > s`, with a jointly
measurable function on `Ω × ℝ²` (move the times `r ≤ s` to `s + 1`). -/
private lemma exists_measurable_extension {Ω : Type*} [MeasurableSpace Ω] (s : ℝ)
    (U : ℝ → ℝ → Ω → ℝ) (hU : Measurable (fun q : Ω × Set.Ioi s × ℝ => U q.2.1 q.2.2 q.1)) :
    ∃ Ux : Ω × (ℝ × ℝ) → ℝ, Measurable Ux ∧
      ∀ p : Ω × (ℝ × ℝ), s < p.2.1 → Ux p = U p.2.1 p.2.2 p.1 := by
  let c : ℝ → Set.Ioi s := fun r => ⟨if s < r then r else s + 1, by
    split_ifs with h
    · exact h
    · exact lt_add_one s⟩
  have hc : Measurable c :=
    (Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi s)) measurable_id
      measurable_const).subtype_mk
  refine ⟨fun p => U (c p.2.1) p.2.2 p.1, ?_, ?_⟩
  · exact hU.comp (f := fun p : Ω × (ℝ × ℝ) => (p.1, (c p.2.1, p.2.2)))
      (measurable_fst.prodMk ((hc.comp (f := fun p : Ω × (ℝ × ℝ) => p.2.1)
        measurable_snd.fst).prodMk measurable_snd.snd))
  · intro p hp
    have hcp : ((c p.2.1 : Set.Ioi s) : ℝ) = p.2.1 := by
      simp [c, hp]
    simp only [hcp]

/-- V4 (`lem:uniq`). Two mild solutions in the class `IsMildSolution`, for the same noise `W`, initial time
`s`, filtration `G`, coefficient `β` and initial term `J₀`, are modifications of each other:
for every `t > s` and `x`, `U(t,x) = V(t,x)` almost surely. -/
theorem isMildSolution_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (β : ℝ) (J₀ : ℝ → ℝ → Ω → ℝ)
    (U V : ℝ → ℝ → Ω → ℝ) (hU : IsMildSolution P W s G β J₀ U)
    (hV : IsMildSolution P W s G β J₀ V) :
    ∀ t : ℝ, s < t → ∀ x : ℝ, U t x =ᵐ[P] V t x := by
  obtain ⟨hUm, -, J, hJ, hUeq⟩ := hU
  obtain ⟨hVm, -, J', hJ', hVeq⟩ := hV
  have hJJ : J' = J := walshIntegral_unique P W s G J' J hJ' hJ
  choose XU hXU hUJ using hUeq
  choose XV hXV hVJ using hVeq
  obtain ⟨Ux, hUxm, hUx⟩ := exists_measurable_extension s U hUm
  obtain ⟨Vx, hVxm, hVx⟩ := exists_measurable_extension s V hVm
  have hDm : Measurable fun p : Ω × (ℝ × ℝ) => ‖Ux p - Vx p‖ₑ ^ 2 :=
    (hUxm.sub hVxm).enorm.pow_const 2
  -- `f(r, z) = E|w(r, z)|²`, measurable on `ℝ²`.
  set f : ℝ → ℝ → ENNReal := fun r z => ∫⁻ ω, ‖Ux (ω, (r, z)) - Vx (ω, (r, z))‖ₑ ^ 2 ∂P
  have hfm : Measurable fun q : ℝ × ℝ => f q.1 q.2 := hDm.lintegral_prod_left'
  -- The renewal identity `f = β² ρ² ⋆ f`, with a finite right-hand integral.
  have key : ∀ t : ℝ, s < t → ∀ x : ℝ,
      f t x = ENNReal.ofReal (β ^ 2) * ∫⁻ r in Set.Ioo s t, ∫⁻ z,
          ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z ∧
      (∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z) < ⊤ := by
    intro t ht x
    set D : walshDomain P s G := XU t ht x - XV t ht x with hD_def
    let F : Ω × (ℝ × ℝ) → ℝ := fun p => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 *
      heat (t - p.2.1) (x - p.2.2) * (Ux p - Vx p)
    -- The class of `D` is the integrand of `w`.
    have hDrep : ((D : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F := by
      have h1 : ((D : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
            ((XU t ht x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) -
            ((XV t ht x : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) := by
        rw [hD_def, Submodule.coe_sub]
        exact Lp.coeFn_sub _ _
      filter_upwards [h1, hXU t ht x, hXV t ht x] with p hp1 hp2 hp3
      rw [hp1, Pi.sub_apply, hp2, hp3]
      by_cases hr : p.2.1 ∈ Set.Ioo s t
      · simp only [F, hUx p hr.1, hVx p hr.1]
        ring
      · simp only [F, Set.indicator_of_notMem hr, zero_mul]
        ring
    have hFm : Measurable F := by
      have hind : Measurable fun p : Ω × (ℝ × ℝ) =>
          (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) p.2.1 :=
        (measurable_const.indicator measurableSet_Ioo).comp
          (f := fun p : Ω × (ℝ × ℝ) => p.2.1) measurable_snd.fst
      have hheat : Measurable fun p : Ω × (ℝ × ℝ) => heat (t - p.2.1) (x - p.2.2) :=
        measurable_heat.comp (f := fun p : Ω × (ℝ × ℝ) => (t - p.2.1, x - p.2.2))
          ((measurable_const.sub measurable_snd.fst).prodMk
            (measurable_const.sub measurable_snd.snd))
      exact (hind.mul hheat).mul (hUxm.sub hVxm)
    -- The square of the integrand, factor by factor.
    have hFsq : ∀ p : Ω × (ℝ × ℝ), ‖F p‖ₑ ^ 2 =
        (Set.Ioo s t).indicator (fun _ => (1 : ENNReal)) p.2.1 *
          ENNReal.ofReal (heat (t - p.2.1) (x - p.2.2) ^ 2) * ‖Ux p - Vx p‖ₑ ^ 2 := by
      intro p
      by_cases hr : p.2.1 ∈ Set.Ioo s t
      · simp only [F, Set.indicator_of_mem hr, one_mul, enorm_mul, mul_pow,
          enorm_sq_eq_ofReal_sq]
      · simp [F, Set.indicator_of_notMem hr]
    -- Tonelli: `‖D‖² = ∫_s^t ∫ ρ(t − r, x − z)² f(r, z) dz dr`.
    have hI : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) =
        ∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z := by
      rw [lintegral_prod_symm' _ (hFm.enorm.pow_const 2)]
      have hin : ∀ q : ℝ × ℝ, ∫⁻ ω, ‖F (ω, q)‖ₑ ^ 2 ∂P =
          (Set.Ioo s t).indicator (fun _ => (1 : ENNReal)) q.1 *
            (ENNReal.ofReal (heat (t - q.1) (x - q.2) ^ 2) * f q.1 q.2) := by
        intro q
        have hmq : Measurable fun ω : Ω => ‖Ux (ω, q) - Vx (ω, q)‖ₑ ^ 2 :=
          hDm.comp (f := fun ω : Ω => (ω, q)) measurable_prodMk_right
        simp only [hFsq]
        rw [lintegral_const_mul _ hmq, mul_assoc]
      simp only [hin]
      have hm : Measurable fun q : ℝ × ℝ =>
          (Set.Ioo s t).indicator (fun _ => (1 : ENNReal)) q.1 *
            (ENNReal.ofReal (heat (t - q.1) (x - q.2) ^ 2) * f q.1 q.2) := by
        have hind : Measurable fun q : ℝ × ℝ =>
            (Set.Ioo s t).indicator (fun _ => (1 : ENNReal)) q.1 :=
          (measurable_const.indicator measurableSet_Ioo).comp
            (f := fun q : ℝ × ℝ => q.1) measurable_fst
        have hheat : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (heat (t - q.1) (x - q.2) ^ 2) :=
          ((measurable_heat.comp (f := fun q : ℝ × ℝ => (t - q.1, x - q.2))
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).pow_const 2).ennreal_ofReal
        exact hind.mul (hheat.mul hfm)
      rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Set.Ioo s t
      · simp only [Set.indicator_of_mem hr, one_mul]
      · simp only [Set.indicator_of_notMem hr, zero_mul, lintegral_zero]
    -- `‖D‖² = ∫ ‖F‖²`.
    have hD2 : eLpNorm ((D : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) 2
        (P.prod (volume : Measure (ℝ × ℝ))) ^ 2 =
          ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) := by
      rw [← lintegral_enorm_sq_eq_eLpNorm_sq _ (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hDrep] with p hp
      rw [hp]
    -- `f(t, x) = β² ‖J D‖²`.
    have hfJ : f t x = ENNReal.ofReal (β ^ 2) * eLpNorm (J D : Ω → ℝ) 2 P ^ 2 := by
      rw [← lintegral_enorm_sq_eq_eLpNorm_sq _ (Lp.aestronglyMeasurable _),
        ← enorm_sq_eq_ofReal_sq,
        ← lintegral_const_mul _ ((Lp.stronglyMeasurable _).measurable.enorm.pow_const 2)]
      have hVJ' := hVJ t ht x
      rw [hJJ] at hVJ'
      refine lintegral_congr_ae ?_
      filter_upwards [hUJ t ht x, hVJ', Lp.coeFn_sub (J (XU t ht x)) (J (XV t ht x))]
        with ω h1 h2 h3
      rw [hUx (ω, (t, x)) ht, hVx (ω, (t, x)) ht, h1, h2, hD_def, map_sub, h3, Pi.sub_apply,
        ← mul_pow, ← enorm_mul]
      congr 2
      ring
    have hiso : eLpNorm (J D : Ω → ℝ) 2 P =
        eLpNorm ((D : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) 2
          (P.prod (volume : Measure (ℝ × ℝ))) := by
      rw [← Lp.enorm_def, ← Lp.enorm_def, LinearIsometry.enorm_map]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hfJ, hiso, hD2, hI]
    · rw [← hI, ← hD2]
      exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top _)
  -- The Volterra bound with `c = 0`.
  obtain ⟨K, -, -, hK⟩ := exists_volterra_bound β
  have hfm' : Measurable fun q : Set.Ioi s × ℝ => f q.1 q.2 :=
    hfm.comp (f := fun q : Set.Ioi s × ℝ => ((q.1 : ℝ), q.2))
      (measurable_subtype_coe.prodMap measurable_id)
  intro t ht x
  have hle := hK s 0 0 f hfm'
    (fun t ht x => by rw [zero_mul, zero_add]; exact (key t ht x).1.le)
    (fun t ht x => (key t ht x).2) t ht x
  rw [zero_mul, zero_mul, nonpos_iff_eq_zero] at hle
  have h0 := (lintegral_eq_zero_iff (hDm.comp (f := fun ω : Ω => (ω, (t, x)))
    measurable_prodMk_right)).1 hle
  filter_upwards [h0] with ω hω
  rw [← hUx (ω, (t, x)) ht, ← hVx (ω, (t, x)) ht]
  simpa [sub_eq_zero] using hω

end GreensCDRP

end
