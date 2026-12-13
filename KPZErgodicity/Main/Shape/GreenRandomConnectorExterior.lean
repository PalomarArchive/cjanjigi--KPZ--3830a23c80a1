module

public import KPZErgodicity.Main.Shape.GreenUpperExteriorTransfer
import GreensCDRP.Polymer.GridDeletionAux

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The unit-cell coordinate estimate used with `green_short_gap_log_linear_bound`. -/
theorem green_connector_cell_coordinate_bound (i u : ℝ) (hu : u ∈ Icc i (i+1)) :
    |u| ≤ |i| + 1 := by
  -- A point of the unit interval is at distance at most one from its left endpoint.
  have h : |u-i| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h' := abs_add_le (u-i) i
  rw [sub_add_cancel] at h'
  linarith

/-- The two normalized short connectors have one simultaneous linear logarithmic
bound on unit cells, by `green_short_gap_log_linear_bound` with parameter one. -/
theorem green_connector_cell_log_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, 0 ≤ C → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (n s a b t x y : ℝ), 1 ≤ n → |s| ≤ C*n → |t| ≤ C*n →
        |x| ≤ C*n → |y| ≤ C*n →
        a-s ∈ Icc (1/4) (1/2) → t-b ∈ Icc (1/4) (1/2) →
        ∀ (hsa : s ≤ a) (hbt : b ≤ t) (i j : ℤ) (u w : ℝ),
        u ∈ Icc (i : ℝ) ((i : ℝ)+1) → w ∈ Icc (j : ℝ) ((j : ℝ)+1) →
        Real.log (Z ω (⟨(s,x,a,u), hsa⟩, 1)) +
          Real.log (Z ω (⟨(b,w,t,y), hbt⟩, 1)) ≤
            K*(n+|(i : ℝ)|+|(j : ℝ)|+3) := by
  filter_upwards [green_short_gap_log_linear_bound P W hW Z hZ] with ω hω
  obtain ⟨_, hlog⟩ := hω
  -- Fix η = 1 so both connector estimates use the same logarithmic bound.
  obtain ⟨A, hA⟩ := hlog 1 (by norm_num)
  intro C hC
  refine ⟨2*|A|+8*C+4, by positivity, ?_⟩
  intro n s a b t x y hn hs ht hx hy hsa hbt hsa' hbt' i j u w hu hw
  -- The connector durations place their interior times near the endpoints.
  have ha : |a| ≤ |s| + 1/2 := by
    have hh := abs_add_le s (a-s)
    have he : s + (a-s) = a := by ring
    rw [he] at hh
    have hd : |a-s| ≤ 1/2 := by rw [abs_of_nonneg (sub_nonneg.mpr hsa')]; exact hsa.2
    linarith
  have hb : |b| ≤ |t| + 1/2 := by
    have hh := abs_add_le t (b-t)
    have he : t + (b-t) = b := by ring
    rw [he] at hh
    have hd : |b-t| ≤ 1/2 := by rw [abs_sub_comm]; rw [abs_of_nonneg (sub_nonneg.mpr hbt')]; exact hbt.2
    linarith
  have h₁ := hA s x a u hsa' (by linarith [hsa.2])
  have h₂ := hA b w t y hbt' (by linarith [hbt.2])
  have hu' := green_connector_cell_coordinate_bound (i : ℝ) u hu
  have hw' := green_connector_cell_coordinate_bound (j : ℝ) w hw
  have hA' := le_abs_self A
  have hApos := abs_nonneg A
  have hCn : 0 ≤ C*n := mul_nonneg hC (by linarith)
  have hcoeff := mul_nonneg (show 0 ≤ 2*|A|+8*C+4 by positivity) (show 0 ≤ n-1 by linarith)
  have hi := abs_nonneg (i : ℝ)
  have hj := abs_nonneg (j : ℝ)
  simp only [one_mul] at h₁ h₂
  have h₁' := (abs_le.mp (le_of_lt h₁)).2
  have h₂' := (abs_le.mp (le_of_lt h₂)).2
  -- Combine both time and cell-coordinate costs into one coefficient for the envelope.
  nlinarith [mul_nonneg (abs_nonneg A) (show 0 ≤ n-1 by linarith), mul_nonneg hC (show 0 ≤ n-1 by linarith),
    mul_nonneg (show 0 ≤ 2*|A|+8*C+3 by positivity) hi,
    mul_nonneg (show 0 ≤ 2*|A|+8*C+3 by positivity) hj]

/-- The product of normalized connectors satisfies the cellwise exponential bound
from `green_connector_cell_log_bound_ae`, using accepted
`green_short_gap_log_linear_bound` (the short-gap input to `thm:Z-cont`), on a
common event. -/
theorem green_connector_cell_product_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, 0 ≤ C → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (n s a b t x y : ℝ), 1 ≤ n → |s| ≤ C*n → |t| ≤ C*n →
        |x| ≤ C*n → |y| ≤ C*n →
        a-s ∈ Icc (1/4) (1/2) → t-b ∈ Icc (1/4) (1/2) →
        ∀ (hsa : s ≤ a) (hbt : b ≤ t) (i j : ℤ) (u w : ℝ),
        u ∈ Icc (i : ℝ) ((i : ℝ)+1) → w ∈ Icc (j : ℝ) ((j : ℝ)+1) →
        Z ω (⟨(s,x,a,u), hsa⟩, 1) * Z ω (⟨(b,w,t,y), hbt⟩, 1) ≤
          Real.exp (K*(n+|(i : ℝ)|+|(j : ℝ)|+3)) := by
  filter_upwards [green_connector_cell_log_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hlog hpos
  intro C hC
  obtain ⟨K, hK, hbound⟩ := hlog C hC
  refine ⟨K, hK, ?_⟩
  intro n s a b t x y hn hs ht hx hy hsa hbt hsa' hbt' i j u w hu hw
  -- Positivity identifies each connector with the exponential of its logarithm.
  have h₁ := hpos.1 ⟨(s,x,a,u), hsa'⟩
  have h₂ := hpos.1 ⟨(b,w,t,y), hbt'⟩
  calc
    _ = Real.exp (Real.log (Z ω (⟨(s,x,a,u), hsa'⟩, 1)) +
          Real.log (Z ω (⟨(b,w,t,y), hbt'⟩, 1))) := by
      rw [Real.exp_add, Real.exp_log h₁, Real.exp_log h₂]
    _ ≤ _ := Real.exp_le_exp.mpr (hbound n s a b t x y hn hs ht hx hy hsa hbt
      hsa' hbt' i j u w hu hw)

/-- The exterior sum with the connector envelope uses
`green_exterior_exponent_absorption` and `green_exterior_gaussian_product_sum_uniform`. -/
theorem green_upper_exterior_connector_sum_bound
    (C K J : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ N : ℝ, ∀ (n s a b t x y α : ℝ) (E : ℝ → ℝ → ℝ),
      N ≤ n → 1 ≤ n → |x| ≤ C*n → |y| ≤ C*n → 1 ≤ t-s →
      (∀ p q, |E p q| ≤ K*(n+|p|+|q|+1)) →
      (∀ i j : ℤ, IntegrableOn (fun u => Real.exp (E u (j : ℝ)))
        (Icc (i : ℝ) ((i : ℝ)+1))) →
      (∀ i j : ℤ, IntegrableOn (fun w => Real.exp (E ((i : ℝ)+1) w))
        (Icc (j : ℝ) ((j : ℝ)+1))) →
      (∑' ij : ℤ × ℤ, if 8*(C+1)*n < max |(ij.1 : ℝ)| |(ij.2 : ℝ)| then
        ENNReal.ofReal ((2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) + J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3) -
          E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
          (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) *
          (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w)))
        else 0) ≤ ENNReal.ofReal (Real.exp (α*(b-a)-(y-x)^2/(2*(t-s)))) := by
  classical
  obtain ⟨N₀, hN₀⟩ := green_exterior_exponent_absorption C (K+J) hC (add_nonneg hK hJ)
  obtain ⟨Q, hQ, hQbound⟩ := green_exterior_gaussian_product_sum_uniform
  let L : ℝ := (2/Real.pi) * Real.exp 9 * Q
  refine ⟨max N₀ L, ?_⟩
  intro n s a b t x y α E hn hn1 hx hy hd hE hi hj
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hL : L ≤ n := le_trans (le_max_right _ _) hn
  let G : ℤ × ℤ → ℝ := fun ij =>
    Real.exp (-(((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/64)
  let P : ℝ := (2/Real.pi) * Real.exp (9 + α*(b-a) - (y-x)^2/(2*(t-s)) - n)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨hG, hGQ⟩ := hQbound x y
  change Summable G at hG
  change (∑' ij, G ij) ≤ Q at hGQ
  -- Bound each exterior weight using the three middle factors and exponent absorption.
  have hmajor (ij : ℤ × ℤ) :
      (if 8*(C+1)*n < max |(ij.1 : ℝ)| |(ij.2 : ℝ)| then
        ENNReal.ofReal ((2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) + J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3) -
          E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
          (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) *
          (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w)))
        else 0) ≤ ENNReal.ofReal (P * G ij) := by
    split_ifs with hext
    · apply ENNReal.ofReal_le_ofReal
      have hm := green_exterior_middle_factors_bound E K n (ij.1 : ℝ) (ij.2 : ℝ)
        hK hE (hi ij.1 ij.2) (hj ij.1 ij.2)
      have ha := hN₀ n x y (ij.1 : ℝ) (ij.2 : ℝ) (t-s)
        hn₀ hn1 hx hy hd hext
      let A : ℝ := 9-(y-x)^2/(4*(t-s)) + α*(b-a) + J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3) -
        (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4
      have hpos : 0 ≤ (2/Real.pi) * Real.exp A := by positivity
      have hfac := mul_le_mul_of_nonneg_left hm hpos
      have hrewrite :
          (2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) + J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3) -
            E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
            (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) =
          ((2/Real.pi) * Real.exp A) * Real.exp (-E ((ij.1 : ℝ)+1) (ij.2 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [A]
        ring
      rw [hrewrite]
      calc
        _ = ((2/Real.pi) * Real.exp A) * (Real.exp (-E ((ij.1 : ℝ)+1) (ij.2 : ℝ)) *
            (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
            (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))) := by ring
        _ ≤ ((2/Real.pi) * Real.exp A) * Real.exp (3*K*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3)) := hfac
        _ ≤ P * G ij := by
          dsimp [P, G]
          simp only [mul_assoc, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          dsimp [A]
          have hneg : -(y-x)^2/(4*(t-s)) = -((y-x)^2/(4*(t-s))) := by ring
          rw [hneg] at ha
          have hdiv : (y-x)^2/(2*(t-s)) = 2*((y-x)^2/(4*(t-s))) := by
            have hne : t-s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hd)
            field_simp; ring
          rw [hdiv]
          have hbase : 0 ≤ n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3 := by positivity
          have hjbase := mul_nonneg hJ hbase
          nlinarith
    · exact bot_le
  -- Sum the nonnegative majorant, then use the uniform Gaussian bound.
  have hsum : (∑' ij : ℤ × ℤ, ENNReal.ofReal (P * G ij)) ≤
      ENNReal.ofReal (P * Q) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ij => mul_nonneg hP (Real.exp_nonneg _))
      (hG.mul_left P), tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGQ hP)
  -- The exponential margin pays the fixed prefactor uniformly in the shifts.
  have hexp : L ≤ Real.exp n := by
    have h := Real.add_one_le_exp n
    linarith
  have hfinal : P*Q ≤ Real.exp (α*(b-a)-(y-x)^2/(2*(t-s))) := by
    have he := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ Real.exp (α*(b-a)-(y-x)^2/(2*(t-s))-n) by positivity)
    dsimp [L, P] at *
    rw [← Real.exp_add] at he
    have hh : α*(b-a)-(y-x)^2/(2*(t-s))-n+n =
        α*(b-a)-(y-x)^2/(2*(t-s)) := by ring
    rw [hh] at he
    rw [show 9 + α*(b-a) - (y-x)^2/(2*(t-s)) - n =
      9 + (α*(b-a)-(y-x)^2/(2*(t-s))-n) by ring, Real.exp_add]
    nlinarith
  exact (ENNReal.tsum_le_tsum hmajor).trans (hsum.trans (ENNReal.ofReal_le_ofReal hfinal))
/-- The actual short Green connectors obey the exterior estimate in `thm:Z-cont`;
this combines `green_upper_damped_cell_integral_bound_ae` with
`green_upper_exterior_connector_sum_bound`. -/
theorem green_upper_random_connector_exterior_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (C K : ℝ), 0 ≤ C → 0 ≤ K →
      ∃ N : ℝ, ∀ (n s a b t x y α M : ℝ), N ≤ n → 1 ≤ n →
        |s| ≤ C*n → |t| ≤ C*n → |x| ≤ C*n → |y| ≤ C*n → 1 ≤ t-s →
        a-s ∈ Icc (1/4) (1/2) → t-b ∈ Icc (1/4) (1/2) →
        1/4 ≤ b-a → ∀ (hsa : s < a) (hab : a < b) (hbt : b < t),
        8*(C+1)*n ≤ M →
        let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
          α*(b-a) + (q-p)^2/(2*(b-a))
        (∀ p q, |E p q| ≤ K*(n+|p|+|q|+1)) →
        (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // M < max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
            Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ)+1) ×ˢ
              Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ)+1),
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
            GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
            GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (α*(b-a)-(y-x)^2/(2*(t-s)))) := by
  classical
  -- The connector, cell, and positivity estimates hold on one common event.
  filter_upwards [green_connector_cell_product_bound_ae P W hW Z hZ,
    green_upper_damped_cell_integral_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hc hcell hp
  intro C K hC hK
  obtain ⟨J, hJ, hconn⟩ := hc C hC
  obtain ⟨N, hN⟩ := green_upper_exterior_connector_sum_bound C K J hC hK hJ
  refine ⟨N, ?_⟩
  intro n s a b t x y α M hn hn1 hst htt hx hy hd hs ht hm hsa hab hbt hM
  dsimp only
  intro hE
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α*(b-a) + (q-p)^2/(2*(b-a))
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t-b) (y-p.2) *
    GreensCDRP.heat (a-s) (p.1-x) * GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let H := fun p : ℝ × ℝ => GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
    GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let cell := fun ij : ℤ × ℤ => Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1) ×ˢ
    Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1)
  let D := fun ij : ℤ × ℤ => (2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) -
    E ((ij.1 : ℝ)+1) (ij.2 : ℝ) - (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) *
    (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
    (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))
  let B := fun ij : ℤ × ℤ => Real.exp (J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3))
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hbt) _)
      (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsa) _))
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
        (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩))).le
  have hHnonneg (p : ℝ × ℝ) : 0 ≤ H p := by
    dsimp [H, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hbt) _).le
        (hp.1 ⟨(b, p.2, t, y), hbt.le⟩).le)
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsa) _).le
        (hp.1 ⟨(s, x, a, p.1), hsa.le⟩).le))
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _).le
        (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩).le)
  -- Compare the actual product pointwise with the heat-weighted integrand.
  have hpoint (ij : ℤ × ℤ) (p : ℝ × ℝ) (hpc : p ∈ cell ij) : H p ≤ B ij * F p := by
    have h := hconn n s a b t x y hn1 hst htt hx hy hs ht hsa.le hbt.le
      ij.1 ij.2 p.1 p.2 hpc.1 hpc.2
    have hheat : 0 ≤ F p := hnonneg p
    have hh := mul_le_mul_of_nonneg_right h hheat
    dsimp [H, F, B, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen] at hh ⊢
    nlinarith
  -- Continuity makes the actual product integrable on every compact cell.
  have hHc : Continuous H := by
    dsimp only [H]
    exact ((GreensCDRP.continuous_grid_green (Z ω) 1 b t hbt Prod.snd (fun _ => y)
      continuous_snd continuous_const).mul
      (GreensCDRP.continuous_grid_green (Z ω) 1 s a hsa (fun _ => x) Prod.fst
        continuous_const continuous_fst)).mul
      (GreensCDRP.continuous_grid_green (Z ω) 1 a b hab Prod.fst Prod.snd continuous_fst continuous_snd)
  -- Compare real integrals using compact-cell integrability, then convert both
  -- nonnegative integrals to lintegrals and apply the accepted cell bound.
  have hcells (ij : ℤ × ℤ) :
      IntegrableOn (fun u => Real.exp (E u (ij.2 : ℝ))) (Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1)) ∧
      IntegrableOn (fun w => Real.exp (E ((ij.1 : ℝ)+1) w)) (Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1)) ∧
      (∫⁻ p in cell ij, ENNReal.ofReal (H p) ∂(volume.prod volume)) ≤
        ENNReal.ofReal (B ij * D ij) := by
    have h := hcell s a b t x y α hs ht hm hab ij.1 ij.2
    change IntegrableOn F (cell ij) (volume.prod volume) ∧ _ at h
    have hHi : IntegrableOn H (cell ij) (volume.prod volume) :=
      hHc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hscaled : IntegrableOn (fun p => B ij * F p) (cell ij) (volume.prod volume) :=
      h.1.const_mul (B ij)
    have hB : 0 ≤ B ij := Real.exp_nonneg _
    have hmono := setIntegral_mono_on hHi hscaled (measurableSet_Icc.prod measurableSet_Icc)
      (fun p hp' => hpoint ij p hp')
    refine ⟨h.2.1, h.2.2.1, ?_⟩
    calc
      _ = ENNReal.ofReal (∫ p in cell ij, H p ∂(volume.prod volume)) :=
        (ofReal_integral_eq_lintegral_ofReal hHi (Filter.Eventually.of_forall hHnonneg)).symm
      _ ≤ ENNReal.ofReal (∫ p in cell ij, B ij * F p ∂(volume.prod volume)) :=
        ENNReal.ofReal_le_ofReal hmono
      _ = ENNReal.ofReal (B ij) * ∫⁻ p in cell ij, ENNReal.ofReal (F p) ∂(volume.prod volume) := by
        rw [integral_const_mul, ENNReal.ofReal_mul hB,
          ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall hnonneg)]
      _ ≤ ENNReal.ofReal (B ij) * ENNReal.ofReal (D ij) := by
        gcongr
        calc
          _ = ENNReal.ofReal (∫ p in cell ij, F p ∂(volume.prod volume)) :=
            (ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall hnonneg)).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal h.2.2.2.2
      _ = _ := (ENNReal.ofReal_mul hB).symm
  have hsum := hN n s a b t x y α E hn hn1 hx hy hd hE
    (fun i j => (hcells (i,j)).1) (fun i j => (hcells (i,j)).2.1)
  -- Sum the enlarged cell bounds over the exterior subtype.
  calc
    _ ≤ ∑' ij : {ij : ℤ × ℤ // M < max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
        ∫⁻ p in cell ij.1, ENNReal.ofReal (H p) ∂(volume.prod volume) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' ij : {ij : ℤ × ℤ // M < max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
        ENNReal.ofReal (B ij.1 * D ij.1) := ENNReal.tsum_le_tsum (fun ij => (hcells ij.1).2.2)
    _ ≤ ∑' ij : ℤ × ℤ, if 8*(C+1)*n < max |(ij.1 : ℝ)| |(ij.2 : ℝ)| then
        ENNReal.ofReal (B ij * D ij) else 0 := by
      apply ENNReal.summable.tsum_le_tsum_of_inj (↑) Subtype.val_injective
        (fun _ _ => bot_le)
      · intro ij
        split_ifs with h
        · exact le_rfl
        · exact (h (lt_of_le_of_lt hM ij.2)).elim
      · exact ENNReal.summable
    _ ≤ _ := by
      apply le_trans _ hsum
      apply ENNReal.tsum_le_tsum
      intro ij
      split_ifs with hext
      · apply le_of_eq
        congr 1
        dsimp [B, D]
        rw [show 9-(y-x)^2/(4*(t-s)) + α*(b-a) + J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3) - E ((ij.1 : ℝ)+1) (ij.2 : ℝ) - (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4 = J*(n+|(ij.1 : ℝ)|+|(ij.2 : ℝ)|+3) + (9-(y-x)^2/(4*(t-s)) + α*(b-a) - E ((ij.1 : ℝ)+1) (ij.2 : ℝ) - (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) by ring, Real.exp_add]
        ring
      · exact le_rfl

end KPZErgodicity

end
