module

public import GreensCDRP.Frozen.Assumptions.TimeSpaceInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnPolynomialReadouts
import GreensCDRP.InitialConditions.PartitionFinite
import GreensCDRP.Continuity.RnGrowth
import GreensCDRP.Continuity.RnPolynomialBounds
import GaussianAnalysis.HeatKernel.GapBoxBounds
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.Topology.ICM.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

/-! ### Readouts of `rem:nogo` and `cor:growth` (iv) at one realization -/

open Filter Topology in
/-- Readout of a finite five-variable seminorm (H-56 form of the appendix). -/
private theorem holderSYTXB_readout {α γ η L : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hη : 0 < η)
    {Γ : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ)} {f : ↥Γ → ℝ} (hL : 0 ≤ L)
    (hH : endpointInverseTemperatureHolderSeminorm α γ η Γ f ≤ ENNReal.ofReal L) (p q : ↥Γ) :
    |f p - f q| ≤ L * (|p.1.1.2.2.1 - q.1.1.2.2.1| ^ α + |p.1.1.1 - q.1.1.1| ^ α +
        |p.1.1.2.2.2 - q.1.1.2.2.2| ^ γ + |p.1.1.2.1 - q.1.1.2.1| ^ γ +
        |p.1.2 - q.1.2| ^ η) := by
  have t1 : 0 ≤ |p.1.1.2.2.1 - q.1.1.2.2.1| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have t2 : 0 ≤ |p.1.1.1 - q.1.1.1| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have t3 : 0 ≤ |p.1.1.2.2.2 - q.1.1.2.2.2| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  have t4 : 0 ≤ |p.1.1.2.1 - q.1.1.2.1| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  have t5 : 0 ≤ |p.1.2 - q.1.2| ^ η := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hpq : p = q
  · subst hpq
    rw [sub_self, abs_zero]
    exact mul_nonneg hL (by linarith)
  have hD : 0 < |p.1.1.2.2.1 - q.1.1.2.2.1| ^ α + |p.1.1.1 - q.1.1.1| ^ α +
      |p.1.1.2.2.2 - q.1.1.2.2.2| ^ γ + |p.1.1.2.1 - q.1.1.2.1| ^ γ +
      |p.1.2 - q.1.2| ^ η := by
    by_contra hD'
    have hD := not_lt.mp hD'
    have e : ∀ {a b c : ℝ}, 0 < c → |a - b| ^ c = 0 → a = b := fun hc h =>
      sub_eq_zero.1 (abs_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)).1 h).1)
    apply hpq
    apply Subtype.ext
    exact Prod.ext (Prod.ext (e hα (by linarith)) (Prod.ext (e hγ (by linarith))
      (Prod.ext (e hα (by linarith)) (e hγ (by linarith))))) (e hη (by linarith))
  have h : ENNReal.ofReal (|f p - f q| /
      (|p.1.1.2.2.1 - q.1.1.2.2.1| ^ α + |p.1.1.1 - q.1.1.1| ^ α +
        |p.1.1.2.2.2 - q.1.1.2.2.2| ^ γ + |p.1.1.2.1 - q.1.1.2.1| ^ γ +
        |p.1.2 - q.1.2| ^ η)) ≤ ENNReal.ofReal L := by
    refine le_trans ?_ hH
    unfold endpointInverseTemperatureHolderSeminorm
    exact le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl))
  rw [ENNReal.ofReal_le_ofReal_iff hL, div_le_iff₀ hD] at h
  exact h

open Filter Topology in
/-- `cor:growth` (iv) at one realization: beyond some radius `K₀ ≥ 1`, the five-variable
seminorm on `ℝ⁴_↑(T,R,1/R) × [−B,B]` is at most `R⁷`, read out as an increment bound. -/
private theorem field_increment_le (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) {α γ η T B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hη : 0 < η)
    (hlim : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
        (fun q => z (⟨q.1.1, le_of_lt
          (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) atTop (𝓝 0)) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ R : ℝ, K₀ ≤ R →
      ∀ (s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ) (h₁ : s₁ < t₁) (h₂ : s₂ < t₂),
        s₁ ∈ Set.Icc (-T) T → t₁ ∈ Set.Icc (-T) T → s₂ ∈ Set.Icc (-T) T →
        t₂ ∈ Set.Icc (-T) T → |y₁| ≤ R → |x₁| ≤ R → |y₂| ≤ R → |x₂| ≤ R →
        1 / R ≤ t₁ - s₁ → 1 / R ≤ t₂ - s₂ → β₁ ∈ Set.Icc (-B) B → β₂ ∈ Set.Icc (-B) B →
        |z (⟨(s₁, y₁, t₁, x₁), h₁.le⟩, β₁) - z (⟨(s₂, y₂, t₂, x₂), h₂.le⟩, β₂)| ≤
          R ^ 7 * (|t₁ - t₂| ^ α + |s₁ - s₂| ^ α + |x₁ - x₂| ^ γ + |y₁ - y₂| ^ γ +
            |β₁ - β₂| ^ η) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((hlim.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max K₀ 1, le_max_right _ _, fun R hR s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂
    hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂ hg₁ hg₂ hb₁ hb₂ => ?_⟩
  obtain ⟨hlt, hR1⟩ := hK₀ R (le_of_max_le_left hR)
  have hR0 : 0 < R := by linarith
  have hone : R ^ (7 : ℝ) * R ^ (-7 : ℝ) = 1 := by
    rw [← Real.rpow_add hR0]; norm_num
  have h7 : R ^ (7 : ℝ) = R ^ 7 := by exact_mod_cast Real.rpow_natCast R 7
  have hHle : endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T R (1 / R) ×ˢ Set.Icc (-B) B)
      (fun q => z (⟨q.1.1, le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)) ≤
        ENNReal.ofReal (R ^ 7) := by
    set H := endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T R (1 / R) ×ˢ Set.Icc (-B) B)
      (fun q => z (⟨q.1.1, le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))
    calc H = ENNReal.ofReal (R ^ (7 : ℝ)) * ENNReal.ofReal (R ^ (-7 : ℝ)) * H := by
          rw [← ENNReal.ofReal_mul (by positivity), hone, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (R ^ (7 : ℝ)) * (ENNReal.ofReal (R ^ (-7 : ℝ)) * H) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (R ^ (7 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlt.le zero_le
      _ = ENNReal.ofReal (R ^ 7) := by rw [mul_one, h7]
  have hm₁ : ((s₁, y₁, t₁, x₁), β₁) ∈ timeSpaceGapBox T R (1 / R) ×ˢ Set.Icc (-B) B :=
    ⟨⟨h₁, hs₁, ht₁, abs_le.mp hy₁, abs_le.mp hx₁, hg₁⟩, hb₁⟩
  have hm₂ : ((s₂, y₂, t₂, x₂), β₂) ∈ timeSpaceGapBox T R (1 / R) ×ˢ Set.Icc (-B) B :=
    ⟨⟨h₂, hs₂, ht₂, abs_le.mp hy₂, abs_le.mp hx₂, hg₂⟩, hb₂⟩
  exact holderSYTXB_readout hα hγ hη (by positivity) hHle ⟨_, hm₁⟩ ⟨_, hm₂⟩

/-! ### Deterministic estimates -/

open Filter Topology in
private theorem rpow_four (r : ℝ) : |r| ^ (4 : ℝ) = |r| ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

open Filter Topology in
/-- `1 + |a|⁴ + |w|⁴ ≤ (1 + K⁴)(1 + |w|⁴)` for `|a| ≤ K`. -/
private theorem poly_four_le {a w K : ℝ} (ha : |a| ≤ K) :
    1 + |a| ^ (4 : ℝ) + |w| ^ (4 : ℝ) ≤ (1 + K ^ 4) * (1 + |w| ^ 4) := by
  rw [rpow_four, rpow_four]
  have ha4 : |a| ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (abs_nonneg a) ha 4
  have hw4 : 0 ≤ |w| ^ 4 := by positivity
  have hK4 : 0 ≤ K ^ 4 := by positivity
  nlinarith

open Filter Topology in
/-- `u ≤ L^{1-a} u^a` for `0 ≤ u ≤ L` and `0 < a ≤ 1`. -/
private theorem le_mul_rpow_of_le {u L a : ℝ} (hu : 0 ≤ u) (huL : u ≤ L) (ha : 0 < a)
    (ha1 : a ≤ 1) : u ≤ L ^ (1 - a) * u ^ a := by
  rcases hu.eq_or_lt with h | h
  · subst h
    simp [Real.zero_rpow ha.ne']
  · calc u = u ^ (1 - a) * u ^ a := by rw [← Real.rpow_add h]; simp
      _ ≤ L ^ (1 - a) * u ^ a :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le huL (by linarith))
          (Real.rpow_nonneg h.le _)

open Filter Topology in
/-- `max(M,|w|)⁷ ≤ M⁷ (1 + |w|⁷)` for `M ≥ 1`. -/
private theorem max_pow_seven_le {M w : ℝ} (hM : 1 ≤ M) :
    max M |w| ^ 7 ≤ M ^ 7 * (1 + |w| ^ 7) := by
  have hM7 : 1 ≤ M ^ 7 := one_le_pow₀ hM
  have hw7 : 0 ≤ |w| ^ 7 := by positivity
  rcases le_total |w| M with h | h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]; nlinarith [mul_le_mul_of_nonneg_right hM7 hw7]

open Filter Topology in
/-- The algebra of the split in `prop:IC:Holder`: field difference against one heat
kernel, heat difference against one field value. -/
private theorem mul_sub_mul_le {hp hq zp zq a4 a7 CP Cg4 Cg7 M7 E Δ D Lc : ℝ}
    (hCP : 0 ≤ CP) (hM7 : 0 ≤ M7) (hD : 0 ≤ D) (hE : 0 ≤ E) (hCg4 : 0 ≤ Cg4)
    (hzp0 : 0 ≤ zp) (hzp : zp ≤ CP * a4) (hzz : |zp - zq| ≤ M7 * a7 * D)
    (hq0 : 0 ≤ hq) (hq7 : a7 * hq ≤ Cg7 * E) (hd4 : a4 * |hp - hq| ≤ Cg4 * E * Δ)
    (hΔ : Δ ≤ Lc * D) :
    |hp * zp - hq * zq| ≤ (CP * Cg4 * Lc + M7 * Cg7) * E * D := by
  have hsplit : hp * zp - hq * zq = (hp - hq) * zp + hq * (zp - zq) := by ring
  rw [hsplit]
  have e1 : |(hp - hq) * zp| ≤ CP * Cg4 * Lc * E * D := by
    rw [abs_mul, abs_of_nonneg hzp0]
    calc |hp - hq| * zp ≤ |hp - hq| * (CP * a4) := mul_le_mul_of_nonneg_left hzp (abs_nonneg _)
      _ = CP * (a4 * |hp - hq|) := by ring
      _ ≤ CP * (Cg4 * E * Δ) := mul_le_mul_of_nonneg_left hd4 hCP
      _ ≤ CP * (Cg4 * E * (Lc * D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ (mul_nonneg hCg4 hE)) hCP
      _ = CP * Cg4 * Lc * E * D := by ring
  have e2 : |hq * (zp - zq)| ≤ M7 * Cg7 * E * D := by
    rw [abs_mul, abs_of_nonneg hq0]
    calc hq * |zp - zq| ≤ hq * (M7 * a7 * D) := mul_le_mul_of_nonneg_left hzz hq0
      _ = M7 * D * (a7 * hq) := by ring
      _ ≤ M7 * D * (Cg7 * E) := mul_le_mul_of_nonneg_left hq7 (mul_nonneg hM7 hD)
      _ = M7 * Cg7 * E * D := by ring
  calc _ ≤ |(hp - hq) * zp| + |hq * (zp - zq)| := abs_add_le _ _
    _ ≤ CP * Cg4 * Lc * E * D + M7 * Cg7 * E * D := add_le_add e1 e2
    _ = _ := by ring

open Filter Topology in
/-- The heat-kernel part of `prop:IC:Holder` on a gap box (with L5): Gaussian value and difference
bounds through the Mathlib density, and the increment of the field at a common integration
point. Free spatial points `aₚ, a_q ∈ [−K, K]`, integration point `w`. -/
private theorem heat_field_diff_le {T K CP Cg4 Cg7 M Lc τp τq ap aq w zp zq D : ℝ}
    (hτp : 0 < τp) (hτq : 0 < τq) (hCP : 0 ≤ CP) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hap : |ap| ≤ K)
    (hzp0 : 0 ≤ zp) (hzp : zp ≤ CP * (1 + |ap| ^ (4 : ℝ) + |w| ^ (4 : ℝ)))
    (hzz : |zp - zq| ≤ max M |w| ^ 7 * D)
    (hg4 : (1 + |w| ^ 4) *
      |ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τp hτp.le) (ap - w) -
        ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τq hτq.le) (aq - w)| ≤
      Cg4 * Real.exp (-(w ^ 2 / (16 * T))) * (|τp - τq| + |ap - aq|))
    (hg7 : (1 + |w| ^ 7) *
      |ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τq hτq.le) (aq - w)| ≤
      Cg7 * Real.exp (-(w ^ 2 / (16 * T))))
    (hCg4 : 0 ≤ Cg4) (hΔ : |τp - τq| + |ap - aq| ≤ Lc * D) :
    |heat τp (ap - w) * zp - heat τq (aq - w) * zq| ≤
      (CP * (1 + K ^ 4) * Cg4 * Lc + M ^ 7 * Cg7) * Real.exp (-(w ^ 2 / (16 * T))) * D := by
  rw [heat_eq_centered_gaussianPDFReal hτp, heat_eq_centered_gaussianPDFReal hτq]
  have hq0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 (NNReal.mk τq hτq.le) (aq - w)
  rw [abs_of_nonneg hq0] at hg7
  refine mul_sub_mul_le (a4 := 1 + |w| ^ 4) (a7 := 1 + |w| ^ 7) (CP := CP * (1 + K ^ 4))
    (Cg4 := Cg4) (Cg7 := Cg7) (M7 := M ^ 7) (E := Real.exp (-(w ^ 2 / (16 * T))))
    (Δ := |τp - τq| + |ap - aq|) (D := D) (Lc := Lc)
    (mul_nonneg hCP (by positivity)) (by positivity) hD (Real.exp_pos _).le hCg4 hzp0
    ((hzp.trans (mul_le_mul_of_nonneg_left (poly_four_le hap) hCP)).trans_eq (by ring))
    (hzz.trans (mul_le_mul_of_nonneg_right (max_pow_seven_le hM) hD)) hq0 hg7 hg4 hΔ

open Filter Topology in
/-- The time and space differences against the H-56 denominator on a bounded box
(`|u| ≤ L^{1−a}|u|^a`). -/
private theorem coord_diff_le {T K α γ η sp tp ap βp sq tq aq βq : ℝ}
    (hα : α ∈ Set.Ioo 0 (1 / 4)) (hγ : γ ∈ Set.Ioo 0 (1 / 2))
    (hsp : sp ∈ Set.Icc (-T) T) (htp : tp ∈ Set.Icc (-T) T) (hsq : sq ∈ Set.Icc (-T) T)
    (htq : tq ∈ Set.Icc (-T) T) (hap : ap ∈ Set.Icc (-K) K) (haq : aq ∈ Set.Icc (-K) K) :
    |(tp - sp) - (tq - sq)| + |ap - aq| ≤
      ((2 * T) ^ (1 - α) + (2 * K) ^ (1 - γ)) *
        (|tq - tp| ^ α + |sq - sp| ^ α + |aq - ap| ^ γ + |βq - βp| ^ η) := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hγ0, hγ1⟩ := hγ
  have ht : |tq - tp| ≤ 2 * T := by
    rw [abs_le]; constructor <;> linarith [hsp.1, htp.1, htp.2, htq.1, htq.2]
  have hs : |sq - sp| ≤ 2 * T := by
    rw [abs_le]; constructor <;> linarith [hsp.1, hsp.2, hsq.1, hsq.2]
  have ha : |aq - ap| ≤ 2 * K := by
    rw [abs_le]; constructor <;> linarith [hap.1, hap.2, haq.1, haq.2]
  have e1 := le_mul_rpow_of_le (abs_nonneg _) ht hα0 (by linarith)
  have e2 := le_mul_rpow_of_le (abs_nonneg _) hs hα0 (by linarith)
  have e3 := le_mul_rpow_of_le (abs_nonneg _) ha hγ0 (by linarith)
  have hT0 : 0 ≤ (2 * T) ^ (1 - α) := Real.rpow_nonneg (by linarith [htp.1, htp.2]) _
  have hK0 : 0 ≤ (2 * K) ^ (1 - γ) := Real.rpow_nonneg (by linarith [hap.1, hap.2]) _
  have r1 : 0 ≤ |tq - tp| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have r2 : 0 ≤ |sq - sp| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have r3 : 0 ≤ |aq - ap| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  have r4 : 0 ≤ |βq - βp| ^ η := Real.rpow_nonneg (abs_nonneg _) _
  have hsplit : |(tp - sp) - (tq - sq)| ≤ |tq - tp| + |sq - sp| := by
    rw [show (tp - sp) - (tq - sq) = -(tq - tp) + (sq - sp) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  rw [abs_sub_comm ap aq]
  nlinarith [mul_nonneg hT0 r3, mul_nonneg hT0 r4, mul_nonneg hK0 r1, mul_nonneg hK0 r2,
    mul_nonneg hK0 r4]

open Filter Topology in
/-- `prop:IC:Holder`, the integrated estimate, one function: the H-56
seminorm of `p ↦ ∫ F p y μ(dy)` is at most `∫ g` when `|F p y − F q y| ≤ g(y)` times the
H-56 denominator. -/
private theorem holderSTXB_integral_le {α γ η : ℝ} {Γ : Set ((ℝ × ℝ × ℝ) × ℝ)}
    (μ : Measure ℝ) (F : ↥Γ → ℝ → ℝ) (g : ℝ → ℝ) (hg : Integrable g μ) (hg0 : ∀ y, 0 ≤ g y)
    (hFi : ∀ p, Integrable (F p) μ)
    (hb : ∀ p q : ↥Γ, ∀ y, |F p y - F q y| ≤ g y *
      (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
        |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η)) :
    timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p => ∫ y, F p y ∂μ) ≤ ENNReal.ofReal (∫ y, g y ∂μ) := by
  unfold timeSpaceInverseTemperatureHolderSeminorm
  refine iSup_le fun p => iSup_le fun q => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  have hD0 : 0 ≤ |q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
      |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η := by positivity
  apply div_le_of_le_mul₀ hD0 (integral_nonneg hg0)
  calc |∫ y, F p y ∂μ - ∫ y, F q y ∂μ| = |∫ y, (F p y - F q y) ∂μ| := by
        rw [integral_sub (hFi p) (hFi q)]
    _ ≤ ∫ y, |F p y - F q y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, g y * (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
          |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) ∂μ :=
        integral_mono ((hFi p).sub (hFi q)).abs (hg.mul_const _) fun y => hb p q y
    _ = (∫ y, g y ∂μ) * (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
          |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) := integral_mul_const _ _

/-! ### The two orientations on a gap box -/

open Filter Topology in
/-- The gap box `Γ = ℝ³_↑(T,K,δ) × [−B,B]` of `prop:IC` (iv). -/
private abbrev GB (T K δ B : ℝ) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B

open Filter Topology in
private theorem GB_lt {T K δ B : ℝ} (p : ↥(GB T K δ B)) : p.1.1.1 < p.1.1.2.1 := p.2.1.1

open Filter Topology in
private theorem GB_s {T K δ B : ℝ} (p : ↥(GB T K δ B)) : p.1.1.1 ∈ Set.Icc (-T) T := p.2.1.2.1

open Filter Topology in
private theorem GB_t {T K δ B : ℝ} (p : ↥(GB T K δ B)) : p.1.1.2.1 ∈ Set.Icc (-T) T :=
  p.2.1.2.2.1

open Filter Topology in
private theorem GB_x {T K δ B : ℝ} (p : ↥(GB T K δ B)) : p.1.1.2.2 ∈ Set.Icc (-K) K :=
  p.2.1.2.2.2.1

open Filter Topology in
private theorem GB_gap {T K δ B : ℝ} (p : ↥(GB T K δ B)) : δ ≤ p.1.1.2.1 - p.1.1.1 :=
  p.2.1.2.2.2.2

open Filter Topology in
private theorem GB_β {T K δ B : ℝ} (p : ↥(GB T K δ B)) : p.1.2 ∈ Set.Icc (-B) B := p.2.2

open Filter Topology in
private theorem GB_τ {T K δ B : ℝ} (p : ↥(GB T K δ B)) :
    p.1.1.2.1 - p.1.1.1 ∈ Set.Icc δ (2 * T) :=
  ⟨GB_gap p, by linarith [(GB_s p).1, (GB_t p).2]⟩

open Filter Topology in
/-- Deterministic core of `prop:IC` (iv) (b) at one realization, both orientations. -/
private theorem holder_of_bounds (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hpos : ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < z (⟨(s, y, t, x), h⟩, β))
    (hgr : ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
      s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T → β ∈ Set.Icc (-B) B →
        z (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (μ ζ : Measure ℝ) (hμ : μ ∈ icm) (hζ : ζ ∈ icm) (δ B K T : ℝ) (hδ : 0 < δ) (hB : 0 < B)
    (hK : 0 < K) (hT : 0 < T) (α γ η : ℝ) (hα : α ∈ Set.Ioo 0 (1 / 4))
    (hγ : γ ∈ Set.Ioo 0 (1 / 2)) (hη : η ∈ Set.Ioo 0 1)
    (hlim : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
        (fun q => z (⟨q.1.1, le_of_lt
          (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) atTop (𝓝 0)) :
    timeSpaceInverseTemperatureHolderSeminorm α γ η (GB T K δ B) (fun p =>
      (superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal) < ∞ ∧
    timeSpaceInverseTemperatureHolderSeminorm α γ η (GB T K δ B) (fun p =>
      (terminalSuperposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 ζ).toReal) < ∞ := by
  -- `eq:heatdiff`: the guarded derivatives, mean-value bounds and polynomial absorption
  -- give Gaussian envelopes for the heat increment (weight 4) and field increment (weight 7).
  obtain ⟨CP, hCP, hCPb⟩ := hgr T B hT hB
  obtain ⟨Cg4, hCg4, hg4⟩ := GaussianAnalysis.gaussianPDFReal_gap_box_bounds T K δ hT hK hδ 4
  obtain ⟨Cg7, hCg7, hg7⟩ := GaussianAnalysis.gaussianPDFReal_gap_box_bounds T K δ hT hK hδ 7
  obtain ⟨K₀, hK₀1, hinc⟩ := field_increment_le z hα.1 hγ.1 hη.1 hlim
  set M : ℝ := max (max K₀ K) (1 / δ) with hMdef
  have hM1 : 1 ≤ M := hK₀1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMK : K ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMK₀ : K₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMδ : 1 / M ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 / δ ≤ M := le_max_right _ _
    rw [div_le_iff₀ hδ] at this
    linarith
  set Lc : ℝ := (2 * T) ^ (1 - α) + (2 * K) ^ (1 - γ) with hLc
  set c : ℝ := CP * (1 + K ^ 4) * Cg4 * Lc + M ^ 7 * Cg7 with hc
  set g : ℝ → ℝ := fun y => c * Real.exp (-(1 / (16 * T) * y ^ 2)) with hgdef
  have hgexp : ∀ y, Real.exp (-(y ^ 2 / (16 * T))) = Real.exp (-(1 / (16 * T) * y ^ 2)) :=
    fun y => by congr 1; ring
  have hLc0 : 0 ≤ Lc := by positivity
  have hc0 : 0 ≤ c := by
    have := hCg4.le
    have := hCg7.le
    positivity
  have hgi : ∀ ν : Measure ℝ, ν ∈ icm → Integrable g ν := fun ν hν =>
    (integrable_exp_of_mem_icm_union_zero (Or.inl hν) (by positivity)).const_mul c
  have hg0 : ∀ y, 0 ≤ g y := fun y => by positivity
  -- the value bound for integrability in `prop:IC:Holder`
  have hval : ∀ (τ a w zv : ℝ) (hτ : 0 < τ), τ ∈ Set.Icc δ (2 * T) → a ∈ Set.Icc (-K) K →
      0 ≤ zv → zv ≤ CP * (1 + |a| ^ (4 : ℝ) + |w| ^ (4 : ℝ)) →
      |heat τ (a - w) * zv| ≤ CP * (1 + K ^ 4) * Cg4 * Real.exp (-(1 / (16 * T) * w ^ 2)) := by
    intro τ a w zv hτ hτm ham hzv0 hzv
    rw [heat_eq_centered_gaussianPDFReal hτ, ← hgexp]
    have hgv := (hg4 τ τ a a w hτ.le hτ.le hτm hτm ham ham).1
    have hg0' := ProbabilityTheory.gaussianPDFReal_nonneg 0 (NNReal.mk τ hτ.le) (a - w)
    rw [abs_of_nonneg hg0'] at hgv
    rw [abs_of_nonneg (mul_nonneg hg0' hzv0)]
    have hp := (hzv.trans (mul_le_mul_of_nonneg_left (poly_four_le (abs_le.mpr ham)) hCP))
    calc ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w) * zv
        ≤ ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w) *
            (CP * ((1 + K ^ 4) * (1 + |w| ^ 4))) := mul_le_mul_of_nonneg_left hp hg0'
      _ = CP * (1 + K ^ 4) *
            ((1 + |w| ^ 4) * ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - w)) := by
          ring
      _ ≤ CP * (1 + K ^ 4) * (Cg4 * Real.exp (-(w ^ 2 / (16 * T)))) :=
          mul_le_mul_of_nonneg_left hgv (mul_nonneg hCP (by positivity))
      _ = CP * (1 + K ^ 4) * Cg4 * Real.exp (-(w ^ 2 / (16 * T))) := by ring
  have hvali : ∀ ν : Measure ℝ, ν ∈ icm → Integrable
      (fun w => CP * (1 + K ^ 4) * Cg4 * Real.exp (-(1 / (16 * T) * w ^ 2))) ν := fun ν hν =>
    (integrable_exp_of_mem_icm_union_zero (Or.inl hν) (by positivity)).const_mul _
  -- `prop:IC:Holder`: split the product difference. The heat increment uses `eq:heatdiff`;
  -- the field increment uses `cor:growth` (iv), with the same integrable Gaussian envelope.
  have hdiff : ∀ (p q : ↥(GB T K δ B)) (w zp zq : ℝ), 0 ≤ zp →
      zp ≤ CP * (1 + |p.1.1.2.2| ^ (4 : ℝ) + |w| ^ (4 : ℝ)) →
      |zp - zq| ≤ max M |w| ^ 7 *
        (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
          |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) →
      |heat (p.1.1.2.1 - p.1.1.1) (p.1.1.2.2 - w) * zp -
          heat (q.1.1.2.1 - q.1.1.1) (q.1.1.2.2 - w) * zq| ≤
        g w * (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
          |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) := by
    intro p q w zp zq hzp0 hzp hzz
    have hτp : 0 < p.1.1.2.1 - p.1.1.1 := sub_pos.2 (GB_lt p)
    have hτq : 0 < q.1.1.2.1 - q.1.1.1 := sub_pos.2 (GB_lt q)
    have hgd := (hg4 _ _ p.1.1.2.2 q.1.1.2.2 w hτp.le hτq.le (GB_τ p) (GB_τ q) (GB_x p)
      (GB_x q)).2
    have hgv := (hg7 _ _ q.1.1.2.2 q.1.1.2.2 w hτq.le hτq.le (GB_τ q) (GB_τ q) (GB_x q)
      (GB_x q)).1
    have hΔ := coord_diff_le (η := η) (βp := p.1.2) (βq := q.1.2) hα hγ (GB_s p) (GB_t p)
      (GB_s q) (GB_t q) (GB_x p) (GB_x q)
    have hD0 : 0 ≤ |q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
        |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η := by positivity
    have h := heat_field_diff_le (Lc := Lc) hτp hτq hCP hM1 hD0 (abs_le.mpr (GB_x p)) hzp0
      hzp hzz hgd hgv hCg4.le hΔ
    rw [hgexp] at h
    exact h
  -- the forward orientation
  let FV : ↥(GB T K δ B) → ℝ → ℝ := fun p y =>
    heat (p.1.1.2.1 - p.1.1.1) (p.1.1.2.2 - y) *
      z (⟨(p.1.1.1, y, p.1.1.2.1, p.1.1.2.2), (GB_lt p).le⟩, p.1.2)
  -- the terminal orientation
  let FU : ↥(GB T K δ B) → ℝ → ℝ := fun p w =>
    heat (p.1.1.2.1 - p.1.1.1) (w - p.1.1.2.2) *
      z (⟨(p.1.1.1, p.1.1.2.2, p.1.1.2.1, w), (GB_lt p).le⟩, p.1.2)
  have hFVm : ∀ p, AEStronglyMeasurable (FV p) μ := by
    intro p
    refine Continuous.aestronglyMeasurable ?_
    exact ((HeatKernel.continuous_heat_space _).comp
      (continuous_const.sub continuous_id)).mul (by fun_prop)
  have hFUm : ∀ p, AEStronglyMeasurable (FU p) ζ := by
    intro p
    refine Continuous.aestronglyMeasurable ?_
    exact ((HeatKernel.continuous_heat_space _).comp
      (continuous_id.sub continuous_const)).mul (by fun_prop)
  have hFVi : ∀ p, Integrable (FV p) μ := by
    intro p
    have hτ : 0 < p.1.1.2.1 - p.1.1.1 := sub_pos.2 (GB_lt p)
    refine (hvali μ hμ).mono' (hFVm p) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hval _ p.1.1.2.2 y _ hτ (GB_τ p) (GB_x p) (hpos _ _ _ _ _ _).le
      (hCPb p.1.1.1 y p.1.1.2.1 p.1.1.2.2 p.1.2 (GB_lt p).le (GB_s p) (GB_t p) (GB_β p))
  have hFUi : ∀ p, Integrable (FU p) ζ := by
    intro p
    have hτ : 0 < p.1.1.2.1 - p.1.1.1 := sub_pos.2 (GB_lt p)
    refine (hvali ζ hζ).mono' (hFUm p) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    show |heat (p.1.1.2.1 - p.1.1.1) (w - p.1.1.2.2) * _| ≤ _
    rw [heat_sub_comm]
    exact hval _ p.1.1.2.2 w _ hτ (GB_τ p) (GB_x p) (hpos _ _ _ _ _ _).le
      ((hCPb p.1.1.1 p.1.1.2.2 p.1.1.2.1 w p.1.2 (GB_lt p).le (GB_s p) (GB_t p)
        (GB_β p)).trans_eq (by ring))
  -- the field increment at a common integration point (L6: radius max(M, |w|), gap 1/R)
  have hzinc : ∀ (p q : ↥(GB T K δ B)) (w : ℝ),
      |z (⟨(p.1.1.1, w, p.1.1.2.1, p.1.1.2.2), (GB_lt p).le⟩, p.1.2) -
          z (⟨(q.1.1.1, w, q.1.1.2.1, q.1.1.2.2), (GB_lt q).le⟩, q.1.2)| ≤
        max M |w| ^ 7 * (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
          |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) ∧
      |z (⟨(p.1.1.1, p.1.1.2.2, p.1.1.2.1, w), (GB_lt p).le⟩, p.1.2) -
          z (⟨(q.1.1.1, q.1.1.2.2, q.1.1.2.1, w), (GB_lt q).le⟩, q.1.2)| ≤
        max M |w| ^ 7 * (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
          |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) := by
    intro p q w
    set R := max M |w| with hR
    have hRM : M ≤ R := le_max_left _ _
    have hRw : |w| ≤ R := le_max_right _ _
    have hR0 : 0 < R := by linarith
    have hRK : K ≤ R := hMK.trans hRM
    have hgapR : ∀ r : ↥(GB T K δ B), 1 / R ≤ r.1.1.2.1 - r.1.1.1 := fun r =>
      ((one_div_le_one_div_of_le (by linarith) hRM).trans hMδ).trans (GB_gap r)
    have hxR : ∀ r : ↥(GB T K δ B), |r.1.1.2.2| ≤ R := fun r =>
      (abs_le.mpr (GB_x r)).trans hRK
    have hzero : |w - w| ^ γ = 0 := by rw [sub_self, abs_zero, Real.zero_rpow hγ.1.ne']
    constructor
    · have h := hinc R (hMK₀.trans hRM) _ _ _ _ _ _ _ _ _ _ (GB_lt p) (GB_lt q) (GB_s p) (GB_t p)
        (GB_s q) (GB_t q) hRw (hxR p) hRw (hxR q) (hgapR p) (hgapR q) (GB_β p) (GB_β q)
      rw [hzero, add_zero, abs_sub_comm p.1.1.2.1, abs_sub_comm p.1.1.1,
        abs_sub_comm p.1.1.2.2, abs_sub_comm p.1.2] at h
      linarith
    · have h := hinc R (hMK₀.trans hRM) _ _ _ _ _ _ _ _ _ _ (GB_lt p) (GB_lt q) (GB_s p) (GB_t p)
        (GB_s q) (GB_t q) (hxR p) hRw (hxR q) hRw (hgapR p) (hgapR q) (GB_β p) (GB_β q)
      rw [hzero, add_zero, abs_sub_comm p.1.1.2.1, abs_sub_comm p.1.1.1,
        abs_sub_comm p.1.1.2.2, abs_sub_comm p.1.2] at h
      linarith
  -- the real readouts are the Bochner integrals
  have hVeq : (fun p : ↥(GB T K δ B) =>
      (superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal) =
      fun p => ∫ y, FV p y ∂μ := by
    funext p
    rw [integral_eq_lintegral_of_nonneg_ae (f := FV p)
      (ae_of_all _ fun y => mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le) (hFVm p)]
    rfl
  have hUeq : (fun p : ↥(GB T K δ B) =>
      (terminalSuperposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 ζ).toReal) =
      fun p => ∫ w, FU p w ∂ζ := by
    funext p
    rw [integral_eq_lintegral_of_nonneg_ae (f := FU p)
      (ae_of_all _ fun w => mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le) (hFUm p)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hVeq]
    refine lt_of_le_of_lt (holderSTXB_integral_le μ FV g (hgi μ hμ) hg0 hFVi
      fun p q y => ?_) ENNReal.ofReal_lt_top
    exact hdiff p q y _ _ (hpos _ _ _ _ _ _).le
      (hCPb p.1.1.1 y p.1.1.2.1 p.1.1.2.2 p.1.2 (GB_lt p).le (GB_s p) (GB_t p) (GB_β p))
      (hzinc p q y).1
  · rw [hUeq]
    refine lt_of_le_of_lt (holderSTXB_integral_le ζ FU g (hgi ζ hζ) hg0 hFUi
      fun p q w => ?_) ENNReal.ofReal_lt_top
    show |heat (p.1.1.2.1 - p.1.1.1) (w - p.1.1.2.2) * _ -
      heat (q.1.1.2.1 - q.1.1.1) (w - q.1.1.2.2) * _| ≤ _
    rw [heat_sub_comm _ p.1.1.2.2 w, heat_sub_comm _ q.1.1.2.2 w]
    exact hdiff p q w _ _ (hpos _ _ _ _ _ _).le
      ((hCPb p.1.1.1 p.1.1.2.2 p.1.1.2.1 w p.1.2 (GB_lt p).le (GB_s p) (GB_t p)
        (GB_β p)).trans_eq (by ring)) (hzinc p q w).2

open Filter Topology in
/-- `prop:IC:Holder`: both superpositions are finite and have the stated local Hölder regularity. -/
theorem isRnField_superposition_holder_lt_top :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
        (∀ (s t x β : ℝ) (h : s < t),
          superposition (Z ω) β s t x h μ < ∞ ∧
          terminalSuperposition (Z ω) β s t x h ζ < ∞) ∧
        ∀ δ B K T : ℝ, 0 < δ → 0 < B → 0 < K → 0 < T →
        ∀ α γ η : ℝ, α ∈ Set.Ioo 0 (1 / 4) → γ ∈ Set.Ioo 0 (1 / 2) →
          η ∈ Set.Ioo 0 1 →
          let Γ := timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B
          timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p =>
            (superposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
              p.2.1.1 μ).toReal) < ∞ ∧
          timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p =>
            (terminalSuperposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
              p.2.1.1 ζ).toReal) < ∞ := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ, isRnField_growth_ae Ω P W hW Z hZ,
    isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ] with ω hpb hgr hfin
  obtain ⟨hpos, hup⟩ := Continuity.polynomial_bounds_readout (Z ω) hpb
  have hupIcc : ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
        β ∈ Set.Icc (-B) B →
        Z ω (⟨(s, y, t, x), h⟩, β) ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    intro T B hT hB
    obtain ⟨C, hC, hb⟩ := hup T B hT hB
    exact ⟨C, hC, fun s y t x β h hs ht hβ =>
      hb s y t x β h (abs_le.mpr hs) (abs_le.mpr ht) (abs_le.mpr hβ)⟩
  intro μ ζ hμ hζ
  refine ⟨fun s t x β h => ⟨?_, ?_⟩, ?_⟩
  · -- (a), forward: `prop:IC` (i) at `(μ, δ_x)` (`rem:ICMMdelta`)
    have h1 := (hfin μ (Measure.dirac x) (GreensCDRP.Provider.dirac_endpoints_mem_icmm x x μ μ hμ hμ 4).1 s t β h).2
    rwa [measureToMeasurePartitionFunction, lintegral_dirac] at h1
  · -- (a), terminal: `prop:IC` (i) at `(δ_x, ζ)`
    have h1 := (hfin (Measure.dirac x) ζ (GreensCDRP.Provider.dirac_endpoints_mem_icmm x x ζ ζ hζ hζ 4).2 s t β h).2
    simp only [measureToMeasurePartitionFunction, superposition, lintegral_dirac] at h1
    exact h1
  · intro δ B K T hδ hB hK hT α γ η hα hγ hη
    exact holder_of_bounds (Z ω) hpos hupIcc μ ζ hμ hζ δ B K T hδ hB hK hT α γ η hα hγ hη
      ((hgr T B hT hB).2.2 α γ η hα hγ hη)

end GreensCDRP
end
