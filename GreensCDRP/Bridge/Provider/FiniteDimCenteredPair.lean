module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
import GreensCDRP.Bridge.Provider.AffineBridgeRepresentation
import GreensCDRP.Bridge.Provider.FiniteDimCenteredPairAux
import PathLaws.Brownian.Existence.OneSided
import PathLaws.Brownian.Provider.BridgeEndpoints
import PathLaws.Brownian.Provider.CenteredBridgeLaw

/-! Finite-grid centering for `lem:BBest`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set PathLaws
open scoped NNReal

/-- Subtracting the endpoint interpolant gives the zero-endpoint finite pair law
in `lem:BBest`. -/
theorem brownianBridgeFiniteDim_map_centered_pair_eq_zero_endpoint_pair_provider :
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ)
      (y x : ℝ) (i j : Fin (k + 2)), i < j →
      let s := τ 0
      let t := τ (Fin.last (k + 1))
      let mean := fun u : ℝ => (t - u) / (t - s) * y + (u - s) / (t - s) * x
      let z := fun (w : Fin k → ℝ) => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
      let z0 := fun (w : Fin k → ℝ) => (Fin.cons 0 (Fin.snoc w 0) : Fin (k + 2) → ℝ)
      let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
      let BB0 := p2pFiniteDimLaw 1 0 0 0 τ hτ (by simp) (by intro w i; simp)
      BB.map (fun w => (z w i - mean (τ i), z w j - mean (τ j))) =
        BB0.map (fun w => (z0 w i, z0 w j)) := by
  intro k τ hτ y x i j _hij
  let s := τ 0
  let t := τ (Fin.last (k + 1))
  have h : s < t := hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
  let σ (l : Fin (k + 2)) : Icc s t :=
    ⟨τ l, hτ.monotone (Fin.zero_le l), hτ.monotone (Fin.le_last l)⟩
  have hσ : StrictMono σ := hτ
  let eval (z : Path s t) (l : Fin k) := z (σ l.succ.castSucc)
  let pair (z : Path s t) := (z (σ i), z (σ j))
  let mean (u : ℝ) := (t - u) / (t - s) * y + (u - s) / (t - s) * x
  let F (z : Fin k → ℝ) :=
    (pinnedCoordinates y x z i - mean (τ i), pinnedCoordinates y x z j - mean (τ j))
  let F₀ (z : Fin k → ℝ) := (pinnedCoordinates 0 0 z i, pinnedCoordinates 0 0 z j)
  have hEval : Measurable eval := Measurable.of_eval fun l => ContinuousMap.measurable_eval _
  have hPair : Measurable pair :=
    (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _)
  have hF : Measurable F :=
    (((measurable_pi_apply i).comp (measurable_pinnedCoordinates y x)).sub_const _).prodMk
      (((measurable_pi_apply j).comp (measurable_pinnedCoordinates y x)).sub_const _)
  have hF₀ : Measurable F₀ :=
    ((measurable_pi_apply i).comp (measurable_pinnedCoordinates 0 0)).prodMk
      ((measurable_pi_apply j).comp (measurable_pinnedCoordinates 0 0))
  obtain ⟨W, hBM, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
  let P (a b : ℝ) : Measure (Path s t) := brownianBridgeLaw h a b W
  -- Read both finite marginals from the affine bridge laws on continuous paths.
  have hgrid (a b : ℝ) :
      (P a b).map eval = p2pFiniteDimLaw 1 0 a b τ hτ (by simp) (by intro w l; simp) := by
    obtain ⟨_, _, hm⟩ :=
      isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature_provider W hBM s a t b h k σ hσ rfl rfl
    exact hm
  have hPins (a b : ℝ) :
      ∀ᵐ z ∂P a b, z ⟨s, le_rfl, h.le⟩ = a ∧ z ⟨t, h.le, le_rfl⟩ = b :=
    PathLaws.Provider.brownianBridgeLaw_endpoints_ae W hBM h a b
  -- At the pins as well as the interior, subtracting the interpolant agrees with path centering.
  have hFPair : F ∘ eval =ᵐ[P y x] pair ∘ centeredPath h := by
    filter_upwards [hPins y x] with z hz
    have hp := pinnedCoordinates_eval h σ rfl rfl y x z hz.1 hz.2
    change F (eval z) = pair (centeredPath h z)
    dsimp only [F, pair, centeredPath, ContinuousMap.coe_mk]
    rw [hp i, hp j, hz.1, hz.2]
  have hF₀Pair : F₀ ∘ eval =ᵐ[P 0 0] pair := by
    filter_upwards [hPins 0 0] with z hz
    have hp := pinnedCoordinates_eval h σ rfl rfl 0 0 z hz.1 hz.2
    exact Prod.ext (hp i) (hp j)
  have hcenter : (P y x).map (centeredPath h) = P 0 0 :=
    congrArg ProbabilityMeasure.toMeasure (map_centeredPath_brownianBridgeLaw_provider W hBM h y x)
  change (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w l; simp)).map F =
    (p2pFiniteDimLaw 1 0 0 0 τ hτ (by simp) (by intro w l; simp)).map F₀
  rw [← hgrid y x, ← hgrid 0 0, Measure.map_map hF hEval, Measure.map_map hF₀ hEval,
    Measure.map_congr hFPair, Measure.map_congr hF₀Pair,
    ← Measure.map_map hPair (measurable_centeredPath h), hcenter]

end GreensCDRP

end
