module

public import PathLaws.Brownian.DriftedLaws
public import PathLaws.Frozen.KH.StationaryOCYBurke.RF
public import PathLaws.Frozen.KH.StationaryOCYBurke.RL
public import PathLaws.Frozen.KH.StationaryOCYBurke.RUniformError
public import PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Mixed free-energy moments at zero temperature

R, `FE_blpp`: the polynomial envelope supplies all integrability clauses;
Cauchy–Schwarz and the second and fourth uniform error moments give the limit.
The temperature bound, measurability, and uniform moment limit are explicit
dependencies for the parallel proof campaign.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

private theorem memLp_two_of_envelope {n : ℕ} {α : ℝ}
    (P : Measure (Model α n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (f : Model α n → ℝ) (hf : AEMeasurable f P)
    (C : ℝ)
    (hb : ∀ (M : Model α n) (A : ℝ), 1 ≤ A →
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      |f M| ≤ C * (1 + A ^ 4)) :
    MemLp f 2 P := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  let E := fun M : Model α n => (polynomialBrownianEnvelope θ M.val).toReal
  obtain ⟨hfin, hmom⟩ :=
    polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB
  have hiE : Integrable (fun M => E M ^ 8) P := by
    simpa only [Real.rpow_natCast] using hmom (8 : ℕ) (by positivity)
  have hg : Integrable (fun M => (2 * C ^ 2) * (1 + E M ^ 8)) P :=
    ((integrable_const 1).add hiE).const_mul _
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  apply hg.mono' (hf.pow_const 2).aestronglyMeasurable
  filter_upwards [hfin] with M hM
  obtain ⟨hE, henv⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
  have hbound := hb M (E M) hE henv
  have hs : f M ^ 2 ≤ (C * (1 + E M ^ 4)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hpoly : (C * (1 + E M ^ 4)) ^ 2 ≤
      (2 * C ^ 2) * (1 + E M ^ 8) := by
    nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (E M ^ 4 - 1))]
  exact hs.trans hpoly

private theorem integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hf0 : ∀ᵐ ω ∂P, 0 ≤ f ω) (hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω) :
    (∫ ω, f ω * g ω ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf0 hg0
      (by simpa only [ENNReal.ofReal_ofNat] using hf)
      (by simpa only [ENNReal.ofReal_ofNat] using hg)

/-- Mixed second free-energy moments converge to last-passage moments;
R, `FE_blpp`, using its second and fourth uniform error moments. -/
theorem free_energy_mixed_second_moments_zero_temperature_of_deps
    (hbound : ∀ (n : ℕ+) (α : ℝ) (J : Set ℝ) (_ : IsCompact J)
      (b : ℝ) (_ : 0 < b),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (M : R.Model α n.val) (A : ℝ), 1 ≤ A →
          (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
          ∀ β : PositiveReal, b ≤ β.val →
            ∀ u ∈ J, |R.F M β u| + |R.L M u| ≤ C * (1 + A ^ 4))
    (hmeas : ∀ (n : ℕ+) (α : ℝ)
      (P : Measure (R.Model α n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (J : Set ℝ) (_ : IsCompact J),
      (∀ β u, AEMeasurable (fun M => R.F M β u) P) ∧
      (∀ u, AEMeasurable (fun M => R.L M u) P) ∧
      ∀ (β : PositiveReal) (p : ℝ), 0 < p →
        AEMeasurable (fun M => R.uniformError M β 0 J ^ p) P)
    (hlp : ∀ (n : ℕ+) (α : ℝ)
      (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
      (J : Set ℝ) (_ : IsCompact J) (_ : OrdConnected J) (p : ℝ) (_ : 0 < p),
      (∀ β : PositiveReal,
        AEMeasurable (fun M => uniformError M β 0 J ^ p) P ∧
          (∫⁻ M, uniformError M β 0 J ^ p ∂P) < ∞) ∧
        Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β 0 J ^ p ∂P)
          zeroTemperatureLimit (𝓝 0))
    (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P) (u v : ℝ) :
    (∀ β : PositiveReal, Integrable (fun M => F M β u * F M β v) P) ∧
      Integrable (fun M => L M u * L M v) P ∧
      Filter.Tendsto (fun β : PositiveReal => ∫ M, F M β u * F M β v ∂P)
        zeroTemperatureLimit (𝓝 (∫ M, L M u * L M v ∂P)) := by
  let J := Icc (min u v) (max u v)
  have hu : u ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hv : v ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨hFm, hLm, _⟩ := hmeas n α P hB J isCompact_Icc

  -- The source's polynomial envelope proves square integrability at every temperature.
  have hF2 (β : PositiveReal) (z : ℝ) (hz : z ∈ J) :
      MemLp (fun M => F M β z) 2 P := by
    obtain ⟨C, _, hb⟩ := hbound n α J isCompact_Icc β.val β.property
    exact memLp_two_of_envelope P hB _ (hFm β z) C
      (fun M A hA henv => (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hb M A hA henv β le_rfl z hz))
  have hL2 (z : ℝ) (hz : z ∈ J) : MemLp (fun M => L M z) 2 P := by
    obtain ⟨C, _, hb⟩ := hbound n α J isCompact_Icc 1 zero_lt_one
    exact memLp_two_of_envelope P hB _ (hLm z) C
      (fun M A hA henv => (le_add_of_nonneg_left (abs_nonneg _)).trans
        (hb M A hA henv ⟨1, zero_lt_one⟩ le_rfl z hz))
  have hprodF (β : PositiveReal) : Integrable (fun M => F M β u * F M β v) P :=
    (hF2 β u hu).integrable_mul (hF2 β v hv)
  have hprodL : Integrable (fun M => L M u * L M v) P :=
    (hL2 u hu).integrable_mul (hL2 v hv)
  refine ⟨hprodF, hprodL, ?_⟩

  -- Convert the extended uniform errors to real variables, retaining their moments.
  let D := fun (β : PositiveReal) (M : Model α n.val) => (uniformError M β 0 J).toReal
  have hmoment (p : ℕ) (hp : 0 < p) :
      (∀ β, Integrable (fun M => D β M ^ p) P) ∧
      Tendsto (fun β => ∫ M, D β M ^ p ∂P) zeroTemperatureLimit (𝓝 0) := by
    obtain ⟨hi, ht⟩ := hlp n α P hB hind J isCompact_Icc ordConnected_Icc p
      (Nat.cast_pos.mpr hp)
    have heq (β : PositiveReal) :
        (∫ M, D β M ^ p ∂P) = (∫⁻ M, uniformError M β 0 J ^ (p : ℝ) ∂P).toReal := by
      simpa only [D, ENNReal.rpow_natCast, ENNReal.toReal_pow] using
        integral_toReal (hi β).1 (ae_lt_top' (hi β).1 (hi β).2.ne)
    refine ⟨fun β => ?_, ?_⟩
    · simpa only [D, ENNReal.rpow_natCast, ENNReal.toReal_pow] using
        integrable_toReal_of_lintegral_ne_top (hi β).1 (hi β).2.ne
    · exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp ht).congr
        (fun β => (heq β).symm)
  have hD2 := hmoment 2 (by decide)
  have hD4 := hmoment 4 (by decide)
  have hDm (β : PositiveReal) : AEStronglyMeasurable (D β) P := by
    have hm := (hlp n α P hB hind J isCompact_Icc ordConnected_Icc 1 zero_lt_one).1 β
    simpa only [D, ENNReal.rpow_one] using hm.1.ennreal_toReal.aestronglyMeasurable
  have hDlp (β : PositiveReal) : MemLp (D β) 2 P :=
    (memLp_two_iff_integrable_sq (hDm β)).2 (hD2.1 β)
  have hDsqlp (β : PositiveReal) : MemLp (fun M => D β M ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (hDm β |>.pow 2)).2
      (by simpa only [Pi.pow_apply, ← pow_mul] using hD4.1 β)

  -- Both marked errors are bounded by the same compact uniform error.
  have herror (β : PositiveReal) : ∀ᵐ M ∂P,
      |F M β u - L M u| ≤ D β M ∧ |F M β v - L M v| ≤ D β M := by
    have hp := (hlp n α P hB hind J isCompact_Icc ordConnected_Icc 1 zero_lt_one).1 β
    have hfin : ∀ᵐ M ∂P, uniformError M β 0 J ≠ ∞ := by
      simpa only [ENNReal.rpow_one, lt_top_iff_ne_top] using ae_lt_top' hp.1 hp.2.ne
    filter_upwards [hfin] with M hM
    have hz (z : ℝ) (hz : z ∈ J) : |F M β z - L M z| ≤ D β M := by
      have he : ENNReal.ofReal |F M β z - L M z| ≤ uniformError M β 0 J :=
        le_iSup (fun x : J => ENNReal.ofReal
          |StationaryOCY.F (atTemperature M β) x.val 0 -
            StationaryOCY.L (atZero M) x.val 0|) ⟨z, hz⟩
      simpa only [D, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono hM he
    exact ⟨hz u hu, hz v hv⟩

  let B := fun M : Model α n.val => |L M u| + |L M v|
  have hBlp : MemLp B 2 P := (hL2 u hu).norm.add (hL2 v hv).norm
  have hB0 (M) : 0 ≤ B M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdom (β : PositiveReal) : ∀ᵐ M ∂P,
      ‖F M β u * F M β v - L M u * L M v‖ ≤ D β M ^ 2 + D β M * B M := by
    filter_upwards [herror β] with M hM
    have hD0 : 0 ≤ D β M := ENNReal.toReal_nonneg
    have hid : F M β u * F M β v - L M u * L M v =
        (F M β u - L M u) * (F M β v - L M v) +
          (F M β u - L M u) * L M v + L M u * (F M β v - L M v) := by ring
    rw [Real.norm_eq_abs, hid]
    calc
      _ ≤ |(F M β u - L M u) * (F M β v - L M v)| +
          |(F M β u - L M u) * L M v| + |L M u * (F M β v - L M v)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ D β M * D β M + D β M * |L M v| + |L M u| * D β M := by
        simp only [abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul hM.1 hM.2 (abs_nonneg _) hD0)
          (mul_le_mul_of_nonneg_right hM.1 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hM.2 (abs_nonneg _))
      _ = _ := by dsimp only [B]; ring

  -- Cauchy–Schwarz uses the fourth error moment for D² and the second for D B.
  have hcs (β : PositiveReal) :
      |(∫ M, F M β u * F M β v ∂P) - ∫ M, L M u * L M v ∂P| ≤
        Real.sqrt (∫ M, D β M ^ 4 ∂P) +
          Real.sqrt (∫ M, D β M ^ 2 ∂P) * Real.sqrt (∫ M, B M ^ 2 ∂P) := by
    have hsq := integral_mul_le_sqrt (hDsqlp β) (memLp_const (1 : ℝ))
      (Eventually.of_forall fun M => sq_nonneg (D β M))
      (Eventually.of_forall fun _ => zero_le_one)
    have hsq' : (∫ M, D β M ^ 2 ∂P) ≤ Real.sqrt (∫ M, D β M ^ 4 ∂P) := by
      simpa only [mul_one, ← pow_mul, one_pow, integral_const, probReal_univ,
        smul_eq_mul, mul_one, Real.sqrt_one] using hsq
    have hcross := integral_mul_le_sqrt (hDlp β) hBlp
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall hB0)
    rw [← integral_sub (hprodF β) hprodL, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ M, ‖F M β u * F M β v - L M u * L M v‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ M, D β M ^ 2 + D β M * B M ∂P :=
        integral_mono_ae ((hprodF β).sub hprodL).norm
          ((hD2.1 β).add ((hDlp β).integrable_mul hBlp)) (hdom β)
      _ = (∫ M, D β M ^ 2 ∂P) + ∫ M, D β M * B M ∂P :=
        integral_add (hD2.1 β) ((hDlp β).integrable_mul hBlp)
      _ ≤ _ := add_le_add hsq' hcross
  have ht : Tendsto (fun β => Real.sqrt (∫ M, D β M ^ 4 ∂P) +
      Real.sqrt (∫ M, D β M ^ 2 ∂P) * Real.sqrt (∫ M, B M ^ 2 ∂P))
      zeroTemperatureLimit (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul, add_zero] using
      hD4.2.sqrt.add (hD2.2.sqrt.mul_const (Real.sqrt (∫ M, B M ^ 2 ∂P)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hcs ht)

end PathLaws.StationaryOCY.R
