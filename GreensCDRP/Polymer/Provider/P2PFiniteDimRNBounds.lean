module

public import GreensCDRP.Continuity.RnQuadraticGrowth
public import GreensCDRP.Polymer.GridProjection
public import GreensCDRP.Polymer.Provider.P2PFiniteDimRNBoundsAux
public import GreensCDRP.Polymer.HeatGridConvolution

/-! Conditional provider for the finite-grid comparison in `lem:rndbd`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `lem:rndbd`. The finite-grid density relative to the heat bridge has the stated two-sided quartic-product bounds. -/
theorem p2pFiniteDim_rnDeriv_bounds_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B : ℝ, 1 < T → 1 < B → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
        τ 0 ∈ Set.Icc (-T) T → τ (Fin.last (k + 1)) ∈ Set.Icc (-T) T →
      ∀ (y x β : ℝ), β ∈ Set.Icc (-B) B →
        ∃ hden hstep,
          let Q := p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep
          let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
          Q ≪ BB ∧ ∀ᵐ w ∂BB,
            let z : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
            let ratio :=
              (∏ i : Fin (k + 1),
                Z ω (⟨(τ i.castSucc, z i.castSucc, τ i.succ, z i.succ),
                  (hτ Fin.castSucc_lt_succ).le⟩, β)) /
              Z ω (⟨(τ 0, y, τ (Fin.last (k + 1)), x),
                hτ.monotone (Fin.zero_le _)⟩, β)
            let weight := ∏ i : Fin (k + 1),
              (1 + |z i.succ| ^ (4 : ℝ) + |z i.castSucc| ^ (4 : ℝ))
            let r := Q.rnDeriv BB w
            0 < ratio ∧ r = ENNReal.ofReal ratio ∧ r < ∞ ∧
              C⁻¹ * weight⁻¹ ≤ r.toReal ∧ r.toReal ≤ C * weight := by
  classical
  -- Amended D3/POL-02: diagonal anchoring and the common-exponent seminorm
  -- give the quadratic event before choosing parameters (`lem:rndbd`).
  filter_upwards [rnField_quadratic_bounds_ae Ω P W hW Z hZ] with ω hω
  intro T B hT hB k
  obtain ⟨c, hc, hbounds⟩ := hω T B (by linarith) (by linarith)
  refine ⟨c ^ (k + 2) * 3 ^ (k + 1), mul_pos (pow_pos hc _) (by positivity), ?_⟩
  intro τ hτ hs ht y x β hβ
  have htime (i : Fin (k + 2)) : τ i ∈ Icc (-T) T :=
    ⟨hs.1.trans (hτ.monotone (Fin.zero_le i)),
      (hτ.monotone (Fin.le_last i)).trans ht.2⟩
  -- The positive lower D3 bound supplies the literal density guards.
  have hdenbounds := hbounds (τ 0) y (τ (Fin.last (k + 1))) x β
    (hτ.monotone (Fin.zero_le _)) hs ht hβ
  have hden : 0 < Z ω (⟨(τ 0, y, τ (Fin.last (k + 1)), x),
      hτ.monotone (Fin.zero_le _)⟩, β) :=
    lt_of_lt_of_le (by positivity) hdenbounds.1
  have hstep (w : Fin k → ℝ) (i : Fin (k + 1)) :
      let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
      0 < Z ω (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β) := by
    let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
    have hb := hbounds (τ i.castSucc) (q i.castSucc)
      (τ i.succ) (q i.succ) β
      (hτ Fin.castSucc_lt_succ).le (htime _) (htime _) hβ
    exact lt_of_lt_of_le (by positivity) hb.1
  -- Heat convolution and the exact projection contract give finite reference mass.
  let : IsProbabilityMeasure
      (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)) :=
    (fullGrid_map_subgrid (m := 0) 1 0 y x (by intro s y t x h; exact zero_lt_one)
      heat_chapmanKolmogorov τ hτ).1
  refine ⟨hden, hstep, ?_⟩
  have hid := grid_rnDeriv_eq_ratio (Z ω) β y x τ hτ hden hstep
  refine ⟨hid.1, ?_⟩
  filter_upwards [hid.2] with w hw
  let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
  let a (i : Fin (k + 1)) := Z ω (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
    (hτ Fin.castSucc_lt_succ).le⟩, β)
  let d := Z ω (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β)
  have ha (i) : 0 < a i := hstep w i
  have he (i : Fin (k + 1)) := hbounds (τ i.castSucc) (q i.castSucc) (τ i.succ) (q i.succ) β
    (hτ Fin.castSucc_lt_succ).le (htime _) (htime _) hβ
  -- Convert each positive lower bound to its reciprocal upper bound.
  have hrecip (v E : ℝ) (hv : 0 < v) (hE : 0 < E)
      (hl : c⁻¹ * E⁻¹ ≤ v) : v⁻¹ ≤ c * E :=
    (inv_le_comm₀ (mul_pos hc hE) hv).mp
      (by simpa only [mul_inv_rev, mul_comm] using hl)
  have hai (i) : (a i)⁻¹ ≤ c *
      (1 + |q i.succ| ^ (2 : ℝ) + |q i.castSucc| ^ (2 : ℝ)) :=
    hrecip _ _ (ha i) (by positivity) (he i).1
  have hdi : d⁻¹ ≤ c * (1 + |x| ^ (2 : ℝ) + |y| ^ (2 : ℝ)) :=
    hrecip _ _ hden (by positivity) hdenbounds.1
  have hq0 : q 0 = y := by simp only [q, Fin.cons_zero]
  have hql : q (Fin.last (k + 1)) = x := by simp [q]
  -- Absorb both endpoint weights and square the quadratic edge products.
  have hquartic := grid_ratio_quartic_bounds q a c d hc hden ha
    (fun i => (he i).2) hai
    (by simpa only [hq0, hql] using hdenbounds.2)
    (by simpa only [hq0, hql] using hdi)
  dsimp only at hw ⊢
  refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_, ?_⟩
  · rw [hw.2.2.2]
    exact hquartic.1
  · rw [hw.2.2.2]
    exact hquartic.2

end GreensCDRP

end
