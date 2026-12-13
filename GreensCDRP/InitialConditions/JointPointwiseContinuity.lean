module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedTriples
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Continuity.RnPolynomialReadouts
import GreensCDRP.Continuity.RnPolynomialBounds
import GaussianAnalysis.HeatKernel.GapBoxBounds
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Topology.ICM.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open Filter Topology in
private theorem rpow_four (r : ℝ) : |r| ^ (4 : ℝ) = |r| ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

open Filter Topology in
/-- The common integrand bound of both orientations: free point `a`, integration point `w`. -/
private theorem integrand_le {CP Cg T K τ a w zv : ℝ} (hτ : 0 < τ) (hCP : 0 ≤ CP)
    (hzv0 : 0 ≤ zv) (hzv : zv ≤ CP * (1 + |a| ^ (4 : ℝ) + |w| ^ (4 : ℝ))) (haK : |a| ≤ K)
    (hgap : (1 + |w| ^ 4) * |ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w)| ≤
      Cg * Real.exp (-(w ^ 2 / (16 * T)))) :
    |heat τ (a - w) * zv| ≤ CP * (1 + K ^ 4) * Cg * Real.exp (-(w ^ 2 / (16 * T))) := by
  rw [heat_eq_centered_gaussianPDFReal hτ]
  rw [rpow_four, rpow_four] at hzv
  have hg0 : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w) :=
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  rw [abs_of_nonneg hg0] at hgap
  rw [abs_of_nonneg (mul_nonneg hg0 hzv0)]
  have hK0 : 0 ≤ K := (abs_nonneg a).trans haK
  have ha4 : |a| ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (abs_nonneg a) haK 4
  have hw4 : 0 ≤ |w| ^ 4 := by positivity
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hpoly : 1 + |a| ^ 4 + |w| ^ 4 ≤ (1 + K ^ 4) * (1 + |w| ^ 4) := by nlinarith
  calc ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w) * zv
      ≤ ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w) *
          (CP * ((1 + K ^ 4) * (1 + |w| ^ 4))) :=
        mul_le_mul_of_nonneg_left (hzv.trans (mul_le_mul_of_nonneg_left hpoly hCP)) hg0
    _ = CP * (1 + K ^ 4) *
          ((1 + |w| ^ 4) * ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w)) := by
        ring
    _ ≤ CP * (1 + K ^ 4) * (Cg * Real.exp (-(w ^ 2 / (16 * T)))) :=
        mul_le_mul_of_nonneg_left hgap (mul_nonneg hCP (by positivity))
    _ = CP * (1 + K ^ 4) * Cg * Real.exp (-(w ^ 2 / (16 * T))) := by ring

open Filter Topology in
/-- Dominated continuity of a parametric integral under local domination. -/
private theorem continuous_integral_of_local_bound {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (μ : Measure ℝ) (F : X → ℝ → ℝ)
    (hcont : ∀ y, Continuous fun p => F p y) (hmeas : ∀ p, Continuous (F p))
    (hdom : ∀ p0 : X, ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ᶠ p in 𝓝 p0, ∀ y, |F p y| ≤ g y) :
    Continuous fun p => ∫ y, F p y ∂μ := by
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  obtain ⟨g, hg, hb⟩ := hdom p0
  exact continuousAt_of_dominated (Eventually.of_forall fun p => (hmeas p).aestronglyMeasurable)
    (hb.mono fun p hp => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hp y) hg
    (ae_of_all _ fun y => (hcont y).continuousAt)

open Filter Topology in
/-- The open parameter domain `{((s,t,x),β) : s < t}`. -/
private abbrev PD : Set ((ℝ × ℝ × ℝ) × ℝ) := strictTimeOrderedTriples ×ˢ Set.univ

open Filter Topology in
private theorem PD_lt (p : ↥PD) : p.1.1.1 < p.1.1.2.1 := p.2.1

open Filter Topology in
/-- Continuity of the heat factor on the open domain. -/
private theorem continuous_heat_PD (g : ↥PD → ℝ) (hg : Continuous g) :
    Continuous fun p : ↥PD => heat (p.1.1.2.1 - p.1.1.1) (g p) := by
  have hτ : ∀ p : ↥PD, 0 < p.1.1.2.1 - p.1.1.1 := fun p => sub_pos.2 (PD_lt p)
  have heq : (fun p : ↥PD => heat (p.1.1.2.1 - p.1.1.1) (g p)) = fun p =>
      (Real.sqrt (2 * Real.pi * (p.1.1.2.1 - p.1.1.1)))⁻¹ *
        Real.exp (-(g p ^ 2) / (2 * (p.1.1.2.1 - p.1.1.1))) :=
    funext fun p => HeatKernel.heat_eq_of_pos (hτ p) _
  rw [heq]
  refine Continuous.mul ?_ ?_
  · exact Continuous.inv₀ (by fun_prop) fun p =>
      (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos Real.pi_pos) (hτ p))).ne'
  · exact Real.continuous_exp.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun p => (mul_pos two_pos (hτ p)).ne')

open Filter Topology in
/-- Local domination near a point of the domain, uniform in both orientations: on a
neighbourhood, `t − s ∈ [ε, 2T]`, `|s|, |t| ≤ T`, the free point in `[−K, K]` and `|β| ≤ B`. -/
private theorem eventually_box (p0 : ↥PD) (ε T K B : ℝ)
    (hεd : ε = (p0.1.1.2.1 - p0.1.1.1) / 2) (hTd : T = |p0.1.1.1| + |p0.1.1.2.1| + ε)
    (hKd : K = |p0.1.1.2.2| + 1) (hBd : B = |p0.1.2| + 1) :
    0 < ε ∧ 0 < T ∧ 0 < K ∧ 0 < B ∧
    ∀ᶠ p in 𝓝 p0, p.1.1.2.1 - p.1.1.1 ∈ Set.Icc ε (2 * T) ∧ |p.1.1.1| ≤ T ∧
      |p.1.1.2.1| ≤ T ∧ |p.1.1.2.2| ≤ K ∧ |p.1.2| ≤ B := by
  have hlt := PD_lt p0
  have hs0 := abs_nonneg p0.1.1.1
  have ht0 := abs_nonneg p0.1.1.2.1
  have hle1 := le_abs_self p0.1.1.1
  have hle2 := neg_abs_le p0.1.1.1
  have hle3 := le_abs_self p0.1.1.2.1
  have hle4 := neg_abs_le p0.1.1.2.1
  have hε : 0 < ε := by rw [hεd]; linarith
  have hT : 0 < T := by rw [hTd]; linarith
  refine ⟨hε, hT, by rw [hKd]; positivity, by rw [hBd]; positivity, ?_⟩
  have c1 : Continuous fun p : ↥PD => |p.1.1.1 - p0.1.1.1| := by fun_prop
  have c2 : Continuous fun p : ↥PD => |p.1.1.2.1 - p0.1.1.2.1| := by fun_prop
  have c3 : Continuous fun p : ↥PD => |p.1.1.2.2 - p0.1.1.2.2| := by fun_prop
  have c4 : Continuous fun p : ↥PD => |p.1.2 - p0.1.2| := by fun_prop
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [c1.continuousAt.eventually
      (gt_mem_nhds (show |p0.1.1.1 - p0.1.1.1| < ε / 2 by simpa using hε2)),
    c2.continuousAt.eventually
      (gt_mem_nhds (show |p0.1.1.2.1 - p0.1.1.2.1| < ε / 2 by simpa using hε2)),
    c3.continuousAt.eventually
      (gt_mem_nhds (show |p0.1.1.2.2 - p0.1.1.2.2| < 1 by simp)),
    c4.continuousAt.eventually
      (gt_mem_nhds (show |p0.1.2 - p0.1.2| < 1 by simp))] with p h1 h2 h3 h4
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  have h3' := abs_sub_abs_le_abs_sub p.1.1.2.2 p0.1.1.2.2
  have h4' := abs_sub_abs_le_abs_sub p.1.2 p0.1.2
  refine ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

open Filter Topology in
/-- Joint continuity of both superpositions on `{s < t}`, `prop:IC:Holder` (deterministic core). -/
private theorem joint_continuous_of_bounds (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hpos : ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < z (⟨(s, y, t, x), h⟩, β))
    (hgr : ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
      |s| ≤ T → |t| ≤ T → |β| ≤ B →
        z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (μ ζ : Measure ℝ) (hμ : μ ∈ icm) (hζ : ζ ∈ icm) (V U : (ℝ × ℝ × ℝ) × ℝ → ℝ)
    (hV : ∀ (p : (ℝ × ℝ × ℝ) × ℝ) (h : p.1.1 < p.1.2.1),
      V p = (superposition z p.2 p.1.1 p.1.2.1 p.1.2.2 h μ).toReal)
    (hU : ∀ (p : (ℝ × ℝ × ℝ) × ℝ) (h : p.1.1 < p.1.2.1),
      U p = (terminalSuperposition z p.2 p.1.1 p.1.2.1 p.1.2.2 h ζ).toReal) :
    ContinuousOn V (strictTimeOrderedTriples ×ˢ Set.univ) ∧
    ContinuousOn U (strictTimeOrderedTriples ×ˢ Set.univ) := by
  -- the two integrands on the open domain
  let FV : ↥PD → ℝ → ℝ := fun p y =>
    heat (p.1.1.2.1 - p.1.1.1) (p.1.1.2.2 - y) *
      z (⟨(p.1.1.1, y, p.1.1.2.1, p.1.1.2.2), (PD_lt p).le⟩, p.1.2)
  let FU : ↥PD → ℝ → ℝ := fun p w =>
    heat (p.1.1.2.1 - p.1.1.1) (w - p.1.1.2.2) *
      z (⟨(p.1.1.1, p.1.1.2.2, p.1.1.2.1, w), (PD_lt p).le⟩, p.1.2)
  have hFV0 : ∀ p y, 0 ≤ FV p y := fun p y =>
    mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le
  have hFU0 : ∀ p w, 0 ≤ FU p w := fun p w =>
    mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le
  have hFVc : ∀ y, Continuous fun p => FV p y := fun y =>
    (continuous_heat_PD _ (by fun_prop)).mul (by fun_prop)
  have hFUc : ∀ w, Continuous fun p => FU p w := fun w =>
    (continuous_heat_PD _ (by fun_prop)).mul (by fun_prop)
  have hFVm : ∀ p, Continuous (FV p) := by
    intro p
    exact ((HeatKernel.continuous_heat_space _).comp
      (continuous_const.sub continuous_id)).mul (by fun_prop)
  have hFUm : ∀ p, Continuous (FU p) := by
    intro p
    exact ((HeatKernel.continuous_heat_space _).comp
      (continuous_id.sub continuous_const)).mul (by fun_prop)
  -- local Gaussian domination, both orientations
  have hdom : ∀ p0 : ↥PD, ∃ T : ℝ, 0 < T ∧ ∃ C : ℝ, ∀ᶠ p in 𝓝 p0, ∀ y,
      |FV p y| ≤ C * Real.exp (-(1 / (16 * T) * y ^ 2)) ∧
      |FU p y| ≤ C * Real.exp (-(1 / (16 * T) * y ^ 2)) := by
    intro p0
    obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = (p0.1.1.2.1 - p0.1.1.1) / 2 := ⟨_, rfl⟩
    obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = |p0.1.1.1| + |p0.1.1.2.1| + ε := ⟨_, rfl⟩
    obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = |p0.1.1.2.2| + 1 := ⟨_, rfl⟩
    obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = |p0.1.2| + 1 := ⟨_, rfl⟩
    obtain ⟨hε, hT, hK, hB, hev⟩ := eventually_box p0 ε T K B hεd hTd hKd hBd
    obtain ⟨CP, hCP, hCPb⟩ := hgr T B hT hB
    obtain ⟨Cg, -, hCg⟩ := GaussianAnalysis.gaussianPDFReal_gap_box_bounds T K ε hT hK hε 4
    refine ⟨T, hT, CP * (1 + K ^ 4) * Cg, hev.mono fun p hp y => ?_⟩
    obtain ⟨hτ, hs, ht, hx, hβ⟩ := hp
    have hτ0 : 0 < p.1.1.2.1 - p.1.1.1 := sub_pos.2 (PD_lt p)
    have hexp : Real.exp (-(y ^ 2 / (16 * T))) = Real.exp (-(1 / (16 * T) * y ^ 2)) := by
      congr 1; ring
    have hxK : p.1.1.2.2 ∈ Set.Icc (-K) K := abs_le.mp hx
    have hgap := (hCg (p.1.1.2.1 - p.1.1.1) (p.1.1.2.1 - p.1.1.1) p.1.1.2.2 p.1.1.2.2 y
      hτ0.le hτ0.le hτ hτ hxK hxK).1
    constructor
    · rw [← hexp]
      exact integrand_le hτ0 hCP (hpos _ _ _ _ _ _).le
        (hCPb p.1.1.1 y p.1.1.2.1 p.1.1.2.2 p.1.2 (PD_lt p).le hs ht hβ) hx hgap
    · rw [← hexp]
      have h := integrand_le (a := p.1.1.2.2) (w := y) hτ0 hCP (hpos _ _ _ _ _ _).le
        ((hCPb p.1.1.1 p.1.1.2.2 p.1.1.2.1 y p.1.2 (PD_lt p).le hs ht hβ).trans_eq
          (by ring)) hx hgap
      show |heat (p.1.1.2.1 - p.1.1.1) (y - p.1.1.2.2) * _| ≤ _
      rw [heat_sub_comm]
      exact h
  have hint : ∀ (ν : Measure ℝ), ν ∈ icm → ∀ T : ℝ, 0 < T → ∀ C : ℝ,
      Integrable (fun y => C * Real.exp (-(1 / (16 * T) * y ^ 2))) ν := fun ν hν T hT C =>
    (integrable_exp_of_mem_icm_union_zero (Or.inl hν) (by positivity)).const_mul C
  -- the real readouts are the Bochner integrals
  have hVeq : PD.domRestrict V = fun p => ∫ y, FV p y ∂μ := by
    funext p
    rw [Set.domRestrict_apply, hV p.1 (PD_lt p)]
    rw [integral_eq_lintegral_of_nonneg_ae (f := FV p) (ae_of_all _ (hFV0 p))
      (hFVm p).aestronglyMeasurable]
    rfl
  have hUeq : PD.domRestrict U = fun p => ∫ w, FU p w ∂ζ := by
    funext p
    rw [Set.domRestrict_apply, hU p.1 (PD_lt p)]
    rw [integral_eq_lintegral_of_nonneg_ae (f := FU p) (ae_of_all _ (hFU0 p))
      (hFUm p).aestronglyMeasurable]
    rfl
  refine ⟨?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (PD.domRestrict V)
    rw [hVeq]
    refine continuous_integral_of_local_bound μ FV hFVc hFVm fun p0 => ?_
    obtain ⟨T, hT, C, hC⟩ := hdom p0
    exact ⟨_, hint μ hμ T hT C, hC.mono fun p hp y => (hp y).1⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (PD.domRestrict U)
    rw [hUeq]
    refine continuous_integral_of_local_bound ζ FU hFUc hFUm fun p0 => ?_
    obtain ⟨T, hT, C, hC⟩ := hdom p0
    exact ⟨_, hint ζ hζ T hT C, hC.mono fun p hp y => (hp y).2⟩

open Filter Topology in
/-- `prop:IC:Holder`: both superpositions are jointly continuous at strictly ordered times. -/
theorem isRnField_superposition_joint_continuous_ae :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
        ∀ V U : (ℝ × ℝ × ℝ) × ℝ → ℝ,
          (∀ (p : (ℝ × ℝ × ℝ) × ℝ) (h : p.1.1 < p.1.2.1),
            V p = (superposition (Z ω) p.2 p.1.1 p.1.2.1 p.1.2.2 h μ).toReal) →
          (∀ (p : (ℝ × ℝ × ℝ) × ℝ) (h : p.1.1 < p.1.2.1),
            U p = (terminalSuperposition (Z ω) p.2 p.1.1 p.1.2.1 p.1.2.2 h ζ).toReal) →
          ContinuousOn V (strictTimeOrderedTriples ×ˢ Set.univ) ∧
          ContinuousOn U (strictTimeOrderedTriples ×ˢ Set.univ) := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ] with ω hω
  obtain ⟨hp, hg⟩ := Continuity.polynomial_bounds_readout (Z ω) hω
  intro μ ζ hμ hζ V U hV hU
  exact joint_continuous_of_bounds (Z ω) hp hg μ ζ hμ hζ V U hV hU

end GreensCDRP
end
