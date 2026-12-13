module

public import GreensCDRP.Polymer.GridProjection
public import GreensCDRP.Bridge.Provider.FiniteDimIncrementLawAux
public import Mathlib.Tactic.FinCases
public import GreensCDRP.Bridge.Provider.AffineBridgeRepresentation
public import GreensCDRP.Polymer.EndpointGridMarginal
public import PathLaws.Brownian.Provider.BridgeEndpoints

/-!
# CDRP finite-grid Brownian bridge increments

The heat-grid calculation of `lem:BBest`, including the endpoint cases of L18.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set PathLaws
open scoped ENNReal NNReal

/-- The bridge increment variance in `lem:BBest` is nonnegative, including the
two-endpoint case in L18. -/
theorem bridge_increment_variance_nonneg {k : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ) (i j : Fin (k + 2)) (hij : i < j) :
    0 ≤ (τ j - τ i) * (τ (Fin.last (k + 1)) - τ 0 - (τ j - τ i)) /
      (τ (Fin.last (k + 1)) - τ 0) := by
  have hd : 0 < τ j - τ i := sub_pos.mpr (hτ hij)
  have hleft : τ 0 ≤ τ i := hτ.monotone (Fin.zero_le i)
  have hright : τ j ≤ τ (Fin.last (k + 1)) := hτ.monotone (Fin.le_last j)
  have htotal : 0 < τ (Fin.last (k + 1)) - τ 0 :=
    sub_pos.mpr (hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))
  exact div_nonneg (mul_nonneg hd.le (by linarith only [hleft, hright])) htotal.le

private theorem bridge_increment_subgrid {k m : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ) (y x : ℝ) (ι : Fin (m + 2) ↪o Fin (k + 2))
    (hproj :
      ((p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))).map
          (fun q => q ∘ ι) =
      (p2pFiniteDimLaw 1 0 y x (τ ∘ ι) (hτ.comp ι.strictMono)
        (by simp) (by intro w i; simp)).map
          (fun w : Fin m → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ)))
    (a b : Fin (m + 2)) :
    (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (fun w => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) (ι b) -
          (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) (ι a)) =
      (p2pFiniteDimLaw 1 0 y x (τ ∘ ι) (hτ.comp ι.strictMono)
        (by simp) (by intro w i; simp)).map
          (fun w => (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) b -
            (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) a) := by
  have htest : Measurable (fun q : Fin (m + 2) → ℝ => q b - q a) := by fun_prop
  have hrestrict : Measurable (fun q : Fin (k + 2) → ℝ => q ∘ ι) := by fun_prop
  have hpad : Measurable
      (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) :=
    measurable_pinnedCoordinates y x
  have hsmallpad : Measurable
      (fun w : Fin m → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ)) :=
    measurable_pinnedCoordinates y x
  have hmap := congrArg (fun μ => μ.map (fun q : Fin (m + 2) → ℝ => q b - q a)) hproj
  rw [Measure.map_map htest hrestrict,
    Measure.map_map (htest.comp hrestrict) hpad,
    Measure.map_map htest hsmallpad] at hmap
  exact hmap

/-- `lem:BBest / L18`. A heat-grid bridge increment is Gaussian, including deterministic endpoint increments. -/
theorem brownianBridgeFiniteDim_map_increment_eq_gaussianReal_provider :
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ)
      (i j : Fin (k + 2)), i < j →
      let L := τ (Fin.last (k + 1)) - τ 0
      let d := τ j - τ i
      let variance := d * (L - d) / L
      let z := fun (w : Fin k → ℝ) => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
      let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
      0 ≤ variance ∧
        BB.map (fun w => z w j - z w i) =
          gaussianReal (d / L * (x - y)) variance.toNNReal := by
  intro k τ hτ y x i j hij
  dsimp only
  refine ⟨bridge_increment_variance_nonneg τ hτ i j hij, ?_⟩
  have hp : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen (1 : NormalizedGreenFunction) 0 s y t x h.le := by
    intro s y t x h
    simp [normalizedGreen]
  have hgrid := fullGrid_map_subgrid (m := 0) 1 0 y x hp heat_chapmanKolmogorov τ hτ
  have : IsProbabilityMeasure
      (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)) := hgrid.1
  have hL : τ (Fin.last (k + 1)) - τ 0 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
  -- First project to the observations and the two pinned endpoints.
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = Fin.last (k + 1)
    · subst j
      -- Both endpoints are deterministic, and the Gaussian variance is zero.
      simp [Fin.cons_last, hL, gaussianReal_zero_var]
    · have hjlast : j < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last j) hj
      let ι : Fin 3 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono ![0, j, Fin.last (k + 1)]
        (Fin.strictMono_iff_lt_succ.mpr (by
          intro a
          fin_cases a
          · simpa using hij
          · simpa using hjlast))
      have hproj := (fullGrid_map_subgrid (m := 1) 1 0 y x hp
        heat_chapmanKolmogorov τ hτ).2 ι (by rfl) (by rfl)
      have hinc := bridge_increment_subgrid τ hτ y x ι hproj 0 1
      have hsmall := bridge_one_left_increment (τ ∘ ι) (hτ.comp ι.strictMono) y x
      have hgap : τ (Fin.last (k + 1)) - τ 0 - (τ j - τ 0) =
          τ (Fin.last (k + 1)) - τ j := by ring
      simpa [ι, Function.comp_def, hgap] using hinc.trans hsmall
  · have hizero : 0 < i := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)
    by_cases hj : j = Fin.last (k + 1)
    · subst j
      let ι : Fin 3 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono ![0, i, Fin.last (k + 1)]
        (Fin.strictMono_iff_lt_succ.mpr (by
          intro a
          fin_cases a
          · simpa using hizero
          · simpa using hij))
      have hproj := (fullGrid_map_subgrid (m := 1) 1 0 y x hp
        heat_chapmanKolmogorov τ hτ).2 ι (by rfl) (by rfl)
      have hinc := bridge_increment_subgrid τ hτ y x ι hproj 1 2
      have hsmall := bridge_one_right_increment (τ ∘ ι) (hτ.comp ι.strictMono) y x
      have hgap : τ (Fin.last (k + 1)) - τ 0 - (τ (Fin.last (k + 1)) - τ i) =
          τ i - τ 0 := by ring
      simpa [ι, Function.comp_def, hgap] using hinc.trans hsmall
    · have hjlast : j < Fin.last (k + 1) := lt_of_le_of_ne (Fin.le_last j) hj
      let ι : Fin 4 ↪o Fin (k + 2) := OrderEmbedding.ofStrictMono ![0, i, j, Fin.last (k + 1)]
        (Fin.strictMono_iff_lt_succ.mpr (by
          intro a
          fin_cases a
          · simpa using hizero
          · simpa using hij
          · simpa using hjlast))
      have hproj := (fullGrid_map_subgrid (m := 2) 1 0 y x hp
        heat_chapmanKolmogorov τ hτ).2 ι (by rfl) (by rfl)
      have hinc := bridge_increment_subgrid τ hτ y x ι hproj 1 2
      have hsmall := bridge_two_increment (τ ∘ ι) (hτ.comp ι.strictMono) y x
      have hgap : τ i - τ 0 + (τ (Fin.last (k + 1)) - τ j) =
          τ (Fin.last (k + 1)) - τ 0 - (τ j - τ i) := by ring
      simpa [ι, Function.comp_def, hgap] using hinc.trans hsmall

/-- In `lem:BBest`, the affine bridge has the full heat-grid law, including
the pinned endpoints of L18 and grids with no interior observations. -/
theorem brownianBridgeFiniteDim_fullGrid_law
    (P_BM : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hBM : IsBrownianReal (fun u w => w u) (P_BM : Measure C(ℝ≥0, ℝ)))
    {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ) :
    let s := τ 0
    let t := τ (Fin.last (k + 1))
    let h : s < t := hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
    let σ (i : Fin (k + 2)) : Icc s t :=
      ⟨τ i, hτ.monotone (Fin.zero_le i), hτ.monotone (Fin.le_last i)⟩
    (brownianBridgeLaw h y x P_BM : Measure (Path s t)).map (pathGrid σ) =
      (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (pinnedCoordinates y x) := by
  dsimp only
  let s := τ 0
  let t := τ (Fin.last (k + 1))
  have h : s < t := hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
  let σ (i : Fin (k + 2)) : Icc s t :=
    ⟨τ i, hτ.monotone (Fin.zero_le i), hτ.monotone (Fin.le_last i)⟩
  let Q := brownianBridgeLaw h y x P_BM
  -- Read the interior marginal from the accepted affine identification.
  have hQ := isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature_provider P_BM hBM s y t x h
  have hpins := PathLaws.Provider.brownianBridgeLaw_endpoints_ae P_BM hBM h y x
  have heval (u : Icc s t) : Measurable (fun X : Path s t => X u) :=
    ContinuousMap.measurable_eval u
  have hleft : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (heval _) measurable_const)).1
      (hpins.mono fun _ hz => hz.1)
  have hright : Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (heval _) measurable_const)).1
      (hpins.mono fun _ hz => hz.2)
  -- Adjoin the pins to the same interior law.
  obtain ⟨_, _, hfull⟩ := pathMarginal_eq_fullGrid_local 1 0 s y t x h Q hQ
    ⟨hleft, hright⟩ σ (show StrictMono σ from hτ) rfl rfl
  exact hfull

end GreensCDRP

end
