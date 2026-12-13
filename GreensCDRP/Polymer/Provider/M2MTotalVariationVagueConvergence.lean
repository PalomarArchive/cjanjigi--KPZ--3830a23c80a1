module

public import GreensCDRP.Polymer.Provider.M2MTotalVariation
public import GreensCDRP.Polymer.Provider.M2MTotalVariationVagueConvergenceAux
public import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.Polymer.InteriorGreenTest
import GreensCDRP.Convergence.Provider.PartitionConvergence
import GreensCDRP.Convergence.DiracTestConvergence
import GreensCDRP.Setting.Provider.ICMMDirac
import Mathlib

/-! Dirac-boundary total variation convergence in `prop:conv:TV`, with E8. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- Vague boundary variation convergence with strict Gaussian slack gives both
Dirac-mixed variation limits (`prop:conv:TV`, E8), using `prop:conv:part`. -/
theorem m2mPolymer_totalVariation_tendsto_of_formalTV_tendstoVaguely_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t) (μn ζn : ℕ → ↥icm) (μ ζ : ↥icm),
      (∃ a : ℝ, a < 1 / (2 * (t - s)) ∧
        (⨆ n : ℕ, ∫⁻ x : ℝ,
          ENNReal.ofReal ((1 + |x| ^ (4 : ℝ)) * Real.exp (-(a * x ^ 2))) ∂(ζn n).1) < ∞ ∧
        (⨆ n : ℕ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((1 + |y| ^ (4 : ℝ)) * Real.exp (-(a * y ^ 2))) ∂(μn n).1) < ∞) →
      letI : IsFiniteMeasureOnCompacts μ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
      letI : IsFiniteMeasureOnCompacts ζ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl ζ.2)
      TendstoVaguely (fun n =>
        letI : IsFiniteMeasureOnCompacts (μn n).1 :=
          isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (μn n).2)
        formalTV (μn n).1 μ.1) 0 →
      TendstoVaguely (fun n =>
        letI : IsFiniteMeasureOnCompacts (ζn n).1 :=
          isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (ζn n).2)
        formalTV (ζn n).1 ζ.1) 0 →
      ∀ (x y : ℝ) (backward_n forward_n : ℕ → PathLaw s t)
        (backward forward : PathLaw s t),
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) β s t h (μn n).1 (Measure.dirac x) Q (backward_n n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ.1 (Measure.dirac x) Q backward) →
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) (ζn n).1 Q (forward_n n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) ζ.1 Q forward) →
        Tendsto (fun n =>
          let difference := (backward_n n).toMeasure.toSignedMeasure - backward.toMeasure.toSignedMeasure
          difference.totalVariation univ) atTop (𝓝 0) ∧
        Tendsto (fun n =>
          let difference := (forward_n n).toMeasure.toSignedMeasure - forward.toMeasure.toSignedMeasure
          difference.totalVariation univ) atTop (𝓝 0) := by
  -- Use the variation estimate, partition convergence and field bounds on one event.
  filter_upwards [m2mPolymer_totalVariation_div_two_le_ae_provider Ω P W hW Z hZ,
    Provider.measureToMeasurePartitionFunction_tendsto_of_tendstoVaguely Ω P W hW Z hZ,
    isRnField_poly_bounds_ae Ω P W hW Z hZ] with ω htv hpart hg
  intro s t β h μn ζn μ ζ hmoment
  let (ν : ↥icm) : IsFiniteMeasureOnCompacts ν.1 :=
    isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl ν.2)
  dsimp only
  intro hμ hζ x y backward_n forward_n backward forward hbn hb hfn hf
  obtain ⟨a, ha, hζbound, hμbound⟩ := hmoment
  have hd : 0 < t-s := sub_pos.mpr h
  let c : ℝ := 1 / (2 * (t-s))
  have hc : 0 < c := by dsimp [c]; positivity
  -- Reserve a positive exponent b strictly between the moment exponent and heat decay.
  obtain ⟨b, hmb, hbc⟩ := exists_between (max_lt ha hc)
  have hab : a < b := (le_max_left _ _).trans_lt hmb
  have hb₀ : 0 < b := (le_max_right _ _).trans_lt hmb
  obtain ⟨C, hC, hfield⟩ := hg (|s|+|t|+1) (|β|+1) (by positivity) (by positivity)
  have hs : s ∈ Icc (-(|s|+|t|+1)) (|s|+|t|+1) :=
    abs_le.mp (by linarith [abs_nonneg t])
  have ht : t ∈ Icc (-(|s|+|t|+1)) (|s|+|t|+1) :=
    abs_le.mp (by linarith [abs_nonneg s])
  have hβ : β ∈ Icc (-(|β|+1)) (|β|+1) := abs_le.mp (by linarith)
  let H : ℝ := (Real.sqrt (2 * Real.pi * (t-s)))⁻¹
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let D : ℝ := H*C
  have hD : 0 ≤ D := mul_nonneg hH hC.le
  -- Combine the quartic field bound with the fixed-gap heat bound.
  have hkernel (v u : ℝ) : 0 ≤ greenFunction (Z ω) β s u t v h ∧
      greenFunction (Z ω) β s u t v h ≤
        D * ((1+|v|^(4:ℝ)+|u|^(4:ℝ)) * Real.exp (-(c*(v-u)^2))) := by
    have hz := hfield s u t v β h.le hs ht hβ
    have hz₀ : 0 ≤ normalizedGreen (Z ω) β s u t v h.le := by
      exact (show 0 < C⁻¹ * (1+|v|^(4:ℝ)+|u|^(4:ℝ))⁻¹ by positivity).le.trans hz.1
    have hh₀ : 0 ≤ heat (t-s) (v-u) := by
      rw [heat, indicator_of_mem (mem_Ioi.mpr hd), mul_one]
      positivity
    refine ⟨mul_nonneg hh₀ hz₀, ?_⟩
    calc
      greenFunction (Z ω) β s u t v h ≤
          (H * Real.exp (-(c*(v-u)^2))) * (C*(1+|v|^(4:ℝ)+|u|^(4:ℝ))) :=
        mul_le_mul (heat_le_gaussian_weight_of_gap hd le_rfl le_rfl (v-u)) hz.2
          hz₀ (mul_nonneg hH (Real.exp_pos _).le)
      _ = _ := by dsimp [D]; ring
  let fback : ℝ → ℝ := fun u => greenFunction (Z ω) β s u t x h
  let fforw : ℝ → ℝ := fun u => greenFunction (Z ω) β s y t u h
  have hcont := continuous_greenFunction_strict_parameters (Z ω)
  have hcb : Continuous fback := hcont.comp
    (show Continuous (fun u : ℝ =>
      (⟨(β, s, u, t, x), h⟩ : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1})) from
      Continuous.subtype_mk (by fun_prop) _)
  have hcf : Continuous fforw := hcont.comp
    (show Continuous (fun u : ℝ =>
      (⟨(β, s, y, t, u), h⟩ : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1})) from
      Continuous.subtype_mk (by fun_prop) _)
  -- Each orientation has vanishing Green-weighted formal variation.
  obtain ⟨_, _, hJb⟩ := DiracTVLimit.weighted_limit μn μ a b c D x
    hab hb₀ hbc hc hD hμbound hμ fback hcb (fun u => ⟨(hkernel x u).1, by
      simpa only [add_right_comm (1 : ℝ), sub_sq_comm] using (hkernel x u).2⟩)
  obtain ⟨_, _, hJf⟩ := DiracTVLimit.weighted_limit ζn ζ a b c D y
    hab hb₀ hbc hc hD hζbound hζ fforw hcf (fun u => hkernel u y)
  have hpartb (ν : Measure ℝ) : measureToMeasurePartitionFunction (Z ω) β s t h ν (Measure.dirac x) =
      ∫⁻ u, ENNReal.ofReal (fback u) ∂ν := by
    simp only [measureToMeasurePartitionFunction, superposition, lintegral_dirac, fback, greenFunction, normalizedGreen]
  have hpartf (ν : Measure ℝ) : measureToMeasurePartitionFunction (Z ω) β s t h (Measure.dirac y) ν =
      ∫⁻ u, ENNReal.ofReal (fforw u) ∂ν := by
    simp only [measureToMeasurePartitionFunction, superposition, lintegral_dirac, fforw, greenFunction, normalizedGreen]
  simp_rw [← hpartb] at hJb
  simp_rw [← hpartf] at hJf
  obtain ⟨Qb, hQb⟩ := hb
  obtain ⟨Qf, hQf⟩ := hf
  have hAb₀ := hQb.2.2.1.ne'
  have hAbtop := hQb.2.2.2.1.ne
  have hAf₀ := hQf.2.2.1.ne'
  have hAftop := hQf.2.2.2.1.ne
  -- Formal variation convergence gives ordinary vague boundary convergence.
  have hμv := DiracTVLimit.tendstoVaguely_of_formalTV μn μ hμ
  have hζv := DiracTVLimit.tendstoVaguely_of_formalTV ζn ζ hζ
  -- Strict slack supplies the joint quartic moment for each fixed Dirac endpoint.
  have hmb := DiracTVLimit.dirac_moment_bound μn a b x hab hb₀ hμbound
  have hmf := DiracTVLimit.dirac_moment_bound ζn a b y hab hb₀ hζbound
  have hmb' : (⨆ n, ∫⁻ v, ∫⁻ u, ENNReal.ofReal
      ((1 + |v| ^ (4 : ℝ) + |u| ^ (4 : ℝ)) * Real.exp (-(b * (v-u)^2)))
      ∂(μn n).1 ∂Measure.dirac x) < ∞ := by
    simpa only [lintegral_dirac, add_right_comm (1 : ℝ), sub_sq_comm] using hmb
  have hmf' : (⨆ n, ∫⁻ v, ∫⁻ u, ENNReal.ofReal
      ((1 + |v| ^ (4 : ℝ) + |u| ^ (4 : ℝ)) * Real.exp (-(b * (v-u)^2)))
      ∂Measure.dirac y ∂(ζn n).1) < ∞ := by
    simpa only [lintegral_dirac] using hmf
  -- Invoke prop:conv:part at constant times and temperature, as in prop:conv:TV.
  obtain ⟨hAbn, hAbfin, hAbreal⟩ := hpart s t β h (fun _ => s) (fun _ => t)
    (fun _ => β) (fun _ => h) (fun n => (μn n).1) (fun _ => Measure.dirac x)
    μ.1 (Measure.dirac x) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (fun n => (Provider.dirac_endpoints_mem_icmm x x (μn n).1 (μn n).1 (μn n).2 (μn n).2 4).1)
    ⟨b, hbc, hmb'⟩ (tendstoVaguely_dirac tendsto_const_nhds) hμv
  obtain ⟨hAfn, hAffin, hAfreal⟩ := hpart s t β h (fun _ => s) (fun _ => t)
    (fun _ => β) (fun _ => h) (fun _ => Measure.dirac y) (fun n => (ζn n).1)
    (Measure.dirac y) ζ.1 tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (fun n => (Provider.dirac_endpoints_mem_icmm y y (ζn n).1 (ζn n).1 (ζn n).2 (ζn n).2 4).2)
    ⟨b, hbc, hmf'⟩ hζv (tendstoVaguely_dirac tendsto_const_nhds)
  have hAb := (ENNReal.tendsto_toReal_iff (fun n => (hAbn n).ne) hAbfin.ne).mp hAbreal
  have hAf := (ENNReal.tendsto_toReal_iff (fun n => (hAfn n).ne) hAffin.ne).mp hAfreal
  -- Apply the finite four-term inequality to the backward orientation.
  constructor
  · apply DiracTVLimit.four_term_limit
      (V := fun n => ((backward_n n).toMeasure.toSignedMeasure -
        backward.toMeasure.toSignedMeasure).totalVariation univ)
      (a₁₁ := fun _ => measureToMeasurePartitionFunction (Z ω) β s t h μ.1 (Measure.dirac x))
      (a₁₂ := fun _ => measureToMeasurePartitionFunction (Z ω) β s t h μ.1 (Measure.dirac x))
      (a₂₂ := fun n => measureToMeasurePartitionFunction (Z ω) β s t h (μn n).1 (Measure.dirac x))
      (J₁ := fun _ => 0)
      (J₂ := fun n => measureToMeasurePartitionFunction (Z ω) β s t h (formalTV (μn n).1 μ.1) (Measure.dirac x))
      (A := measureToMeasurePartitionFunction (Z ω) β s t h μ.1 (Measure.dirac x))
      hAb₀ hAbtop tendsto_const_nhds tendsto_const_nhds hAb tendsto_const_nhds hJb
    intro n
    obtain ⟨Qn, hQn⟩ := hbn n
    have he := (htv β s t h μ.1 (Measure.dirac x) (μn n).1 (Measure.dirac x)
      hQb.1 hQn.1 backward (backward_n n) ⟨Qb, hQb⟩ ⟨Qn, hQn⟩).2
    rw [ite_eq_right hAbtop] at he
    have hzero : measureToMeasurePartitionFunction (Z ω) β s t h μ.1
        (formalTV (Measure.dirac x) (Measure.dirac x)) = 0 := by
      rw [DiracTVLimit.formalTV_self, measureToMeasurePartitionFunction, lintegral_zero_measure]
    rw [hzero] at he
    rw [← SignedMeasure.totalVariation_neg, neg_sub] at he
    exact he
  -- Apply the same finite estimate to the forward orientation.
  · apply DiracTVLimit.four_term_limit
      (V := fun n => ((forward_n n).toMeasure.toSignedMeasure -
        forward.toMeasure.toSignedMeasure).totalVariation univ)
      (a₁₁ := fun _ => measureToMeasurePartitionFunction (Z ω) β s t h (Measure.dirac y) ζ.1)
      (a₁₂ := fun n => measureToMeasurePartitionFunction (Z ω) β s t h (Measure.dirac y) (ζn n).1)
      (a₂₂ := fun n => measureToMeasurePartitionFunction (Z ω) β s t h (Measure.dirac y) (ζn n).1)
      (J₁ := fun n => measureToMeasurePartitionFunction (Z ω) β s t h (Measure.dirac y) (formalTV (ζn n).1 ζ.1))
      (J₂ := fun _ => 0)
      (A := measureToMeasurePartitionFunction (Z ω) β s t h (Measure.dirac y) ζ.1)
      hAf₀ hAftop tendsto_const_nhds hAf hAf hJf tendsto_const_nhds
    intro n
    obtain ⟨Qn, hQn⟩ := hfn n
    have he := (htv β s t h (Measure.dirac y) ζ.1 (Measure.dirac y) (ζn n).1
      hQf.1 hQn.1 forward (forward_n n) ⟨Qf, hQf⟩ ⟨Qn, hQn⟩).2
    rw [ite_eq_right hQn.2.2.2.1.ne] at he
    have hzero : measureToMeasurePartitionFunction (Z ω) β s t h
        (formalTV (Measure.dirac y) (Measure.dirac y)) (ζn n).1 = 0 := by
      simp only [DiracTVLimit.formalTV_self, measureToMeasurePartitionFunction, superposition, lintegral_zero_measure,
        lintegral_const, zero_mul]
    rw [hzero] at he
    rw [← SignedMeasure.totalVariation_neg, neg_sub] at he
    exact he

end GreensCDRP
end
