module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Polymer.GridCoordinates

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

/-- In `eq:p2pdef` (T15), pinning the two endpoints gives the full-grid law
using only the positivity witnesses on this grid. -/
theorem pathMarginal_eq_fullGrid_local
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (Q : PathLaw s t) (hQ : IsP2PPolymer z β s y t x h Q)
    (hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hleft : τ 0 = ⟨s, le_rfl, h.le⟩)
    (hright : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩) :
    ∃ hden hstep, pathMarginal Q τ =
      (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ) hden hstep).map
        (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
  -- Read the local witnesses together with the interior marginal.
  obtain ⟨hden, hstep, hinterior⟩ := hQ k τ hτ
    (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
  refine ⟨hden, hstep, ?_⟩
  have heval (u : ↥(Icc s t)) : Measurable (fun X : Path s t => X u) :=
    ContinuousMap.measurable_eval u
  have hinterior_meas : Measurable (fun X : Path s t =>
      fun i : Fin k => X (τ i.succ.castSucc)) :=
    Measurable.of_eval (fun _ => heval _)
  have hpad := measurable_pinnedCoordinates (k := k) y x
  -- The pinned endpoint events hold together almost everywhere.
  have hyl : ∀ᵐ X ∂Q.toMeasure, X ⟨s, le_rfl, h.le⟩ = y :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (heval _) measurable_const)).2 hpins.1
  have hxr : ∀ᵐ X ∂Q.toMeasure, X ⟨t, h.le, le_rfl⟩ = x :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (heval _) measurable_const)).2 hpins.2
  have htuple : pathGrid τ =ᵐ[Q.toMeasure]
      (fun X => pinnedCoordinates y x (fun i : Fin k => X (τ i.succ.castSucc))) := by
    filter_upwards [hyl, hxr] with X hyl hxr
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [pinnedCoordinates, pathGrid, hleft, Fin.cons_zero] using hyl
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [pinnedCoordinates, pathGrid, Fin.succ_last, hright, Fin.cons_last, Fin.snoc_last] using hxr
      · simp only [pinnedCoordinates, pathGrid, Fin.cons_succ, Fin.snoc_castSucc, Fin.castSucc_succ]
  -- Pad the interior pushforward; the empty interior needs no separate argument.
  unfold pathMarginal
  calc
    _ = _ := Measure.map_congr htuple
    _ = ((Q.toMeasure.map (fun X => fun i : Fin k => X (τ i.succ.castSucc))).map
        (fun w => Fin.cons y (Fin.snoc w x))) :=
      (Measure.map_map hpad hinterior_meas).symm
    _ = _ := congrArg (fun μ : Measure (Fin k → ℝ) =>
      μ.map (fun w => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ))) hinterior

/-- In `eq:p2pdef` (with T15), adjoining the pinned endpoints to the interior
marginal gives the law of the full grid, including an empty interior. -/
theorem pathMarginal_eq_fullGrid_provider
    (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (hp : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen z β s y t x h.le)
    (Q : PathLaw s t) (hQ : IsP2PPolymer z β s y t x h Q)
    (hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hleft : τ 0 = ⟨s, le_rfl, h.le⟩)
    (hright : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩) :
    pathMarginal Q τ =
      (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ)
        (hp _ _ _ _ (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
        (fun w i => hp _ _ _ _ (hτ Fin.castSucc_lt_succ))).map
        (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
  -- The local marginal is independent of the chosen positivity proofs.
  obtain ⟨hden, hstep, hfull⟩ :=
    pathMarginal_eq_fullGrid_local z β s y t x h Q hQ hpins τ hτ hleft hright
  exact hfull

end GreensCDRP

end
