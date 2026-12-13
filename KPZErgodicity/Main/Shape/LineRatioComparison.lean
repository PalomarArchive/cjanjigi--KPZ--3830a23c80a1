module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- The deterministic cone integration step in `pr:buslim(b)` (KM-E12):
integrating a pointwise cone on a measurable source set and controlling both
complement masses controls the ratio of the full integrals. -/
theorem integral_ratio_bounds_of_complement
    (s : Set α) (f g : α → ℝ) (l u εN εD D : ℝ)
    (hs : MeasurableSet s) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hD : 0 < D)
    (hDval : ∫ x, g x ∂μ = D)
    (hcone : ∀ x ∈ s, l * g x ≤ f x ∧ f x ≤ u * g x)
    (hN : ∫ x in sᶜ, f x ∂μ ≤ εN * D)
    (hG : ∫ x in sᶜ, g x ∂μ ≤ εD * D) :
    (1 - εD) * l ≤ (∫ x, f x ∂μ) / D ∧
      (∫ x, f x ∂μ) / D ≤ u + εN := by
  -- Split each full integral into its source-set and complement contributions.
  have hfs := integral_add_compl hs hf
  have hgs := integral_add_compl hs hg
  -- Integrate the lower central cone bound on the measurable source set.
  have hconeL : l * (∫ x in s, g x ∂μ) ≤ ∫ x in s, f x ∂μ := by
    calc
      l * (∫ x in s, g x ∂μ) = ∫ x in s, l * g x ∂μ := by rw [integral_const_mul]
      _ ≤ ∫ x in s, f x ∂μ :=
        setIntegral_mono_on (hg.const_mul l).integrableOn hf.integrableOn hs
          (fun x hx => (hcone x hx).1)
  -- Integrate the upper central cone bound on the measurable source set.
  have hconeU : (∫ x in s, f x ∂μ) ≤ u * (∫ x in s, g x ∂μ) := by
    calc
      (∫ x in s, f x ∂μ) ≤ ∫ x in s, u * g x ∂μ :=
        setIntegral_mono_on hf.integrableOn (hg.const_mul u).integrableOn hs
          (fun x hx => (hcone x hx).2)
      _ = u * (∫ x in s, g x ∂μ) := by rw [integral_const_mul]
  have hcompN : 0 ≤ ∫ x in sᶜ, f x ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae (ae_of_all _ hfn))
  have hcompG : 0 ≤ ∫ x in sᶜ, g x ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae (ae_of_all _ hgn))
  constructor
  · apply (le_div_iff₀ hD).2
    -- The split identifies the central denominator with the total minus its complement.
    have hsplit : (∫ x in s, g x ∂μ) + (∫ x in sᶜ, g x ∂μ) = D := by
      rw [← hDval]
      exact hgs
    have hcentral : (1 - εD) * D ≤ ∫ x in s, g x ∂μ := by
      nlinarith only [hsplit, hG]
    have hweighted : l * ((1 - εD) * D) ≤ l * (∫ x in s, g x ∂μ) :=
      mul_le_mul_of_nonneg_left hcentral hl
    have hbound : l * (∫ x in s, g x ∂μ) ≤ ∫ x in s, f x ∂μ := hconeL
    rw [← hfs]
    nlinarith only [hweighted, hbound, hN, hcompN, hl, hD]
  · apply (div_le_iff₀ hD).2
    -- Nonnegativity of the denominator complement bounds the central mass by D.
    have hsplit : (∫ x in s, g x ∂μ) + (∫ x in sᶜ, g x ∂μ) = D := by
      rw [← hDval]
      exact hgs
    have hcentral : (∫ x in s, g x ∂μ) ≤ D := by
      nlinarith only [hsplit, hcompG]
    have hweighted : u * (∫ x in s, g x ∂μ) ≤ u * D :=
      mul_le_mul_of_nonneg_left hcentral hu
    have hbound : (∫ x in s, f x ∂μ) ≤ u * (∫ x in s, g x ∂μ) := hconeU
    rw [← hfs]
    nlinarith only [hweighted, hbound, hN, hu, hD]

/-- The additive ratio estimate in `pr:buslim(b)` (KM-E12): an error on a
measurable source set and separate numerator and denominator complement masses
give an error bound for the full ratio. -/
theorem abs_integral_ratio_sub_le_of_complement
    (s : Set α) (f g : α → ℝ) (q ε εN εD D : ℝ)
    (hs : MeasurableSet s) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (hεN : 0 ≤ εN) (hεD : 0 ≤ εD)
    (hD : 0 < D) (hDval : ∫ x, g x ∂μ = D)
    (hlocal : ∀ x ∈ s, |f x - q * g x| ≤ ε * g x)
    (hN : ∫ x in sᶜ, f x ∂μ ≤ εN * D)
    (hG : ∫ x in sᶜ, g x ∂μ ≤ εD * D) :
    |(∫ x, f x ∂μ) / D - q| ≤ ε + εN + q * εD := by
  -- Apply the comparison once with the lower and upper local cone slopes.
  have hcomparison := integral_ratio_bounds_of_complement μ s f g (max 0 (q - ε)) (q + ε) εN εD D hs hf hg hfn hgn
      (le_max_left _ _) (by positivity) hD hDval
      (fun x hx => by
        have he := abs_le.mp (hlocal x hx)
        constructor
        -- The local absolute error supplies both pointwise cone inequalities.
        · by_cases hle : q - ε ≤ 0
          · have hmax : max 0 (q - ε) = 0 := max_eq_left hle
            rw [hmax]
            simpa using hfn x
          · rw [max_eq_right (le_of_not_ge hle)]
            nlinarith only [he.1, hgn x]
        · nlinarith only [he.2, hgn x]) hN hG
  have htop : (∫ x, f x ∂μ) / D ≤ q + ε + εN := by
    exact le_trans hcomparison.2 (by linarith)
  have hbottom : q - ε - q * εD ≤ (∫ x, f x ∂μ) / D := by
    -- When the denominator loss is below one, retain the positive-part lower slope.
    by_cases hsmall : εD < 1
    · have hfactor : 0 ≤ 1 - εD := by linarith
      have hmaxmul : (q - ε) * (1 - εD) ≤ max 0 (q - ε) * (1 - εD) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 (q - ε)) hfactor
      have hlow := hcomparison.1
      nlinarith only [hmaxmul, hlow, hq, hε, hεD]
    · have hratio_nonneg : 0 ≤ (∫ x, f x ∂μ) / D := by
        exact div_nonneg (integral_nonneg_of_ae (ae_of_all _ hfn)) (le_of_lt hD)
      -- A larger denominator loss makes the desired lower error bound nonpositive.
      have hlarge : q - ε - q * εD ≤ 0 := by
        nlinarith only [hsmall, hq, hε, hεD]
      exact le_trans hlarge hratio_nonneg
  rw [abs_le]
  constructor
  · linarith
  · have htop' : (∫ x, f x ∂μ) / D - q ≤ ε + εN + q * εD := by
      nlinarith only [htop, hq, hεD]
    exact htop'

end KPZErgodicity
