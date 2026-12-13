module

public import GreensCDRP.Polymer.GridProjection
public import GreensCDRP.Polymer.EndpointGridMarginal
public import GreensCDRP.Polymer.GridScheffeAux
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer

/-! Finite-dimensional continuity in `prop:polyexist(iv)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal

namespace GreensCDRP

/-- Characterized pinned laws have continuously varying finite marginals,
as used for continuity in `prop:polyexist:cmeas`. -/
theorem tendsto_p2p_pathMarginal : ∀ (z : NormalizedGreenFunction) (s t : ℝ) (h : s < t) (p : ℕ → ℝ × ℝ × ℝ) (l : ℝ × ℝ × ℝ),
    Tendsto p atTop (𝓝 l) → (∀ β, (∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)) → (∀ β, (∀ (s y r t x : ℝ) (hsr : s < r) (hrt : r < t), let g := fun a => greenFunction z β r a t x hrt * greenFunction z β s y r a hsr; Integrable g volume ∧ greenFunction z β s y t x (hsr.trans hrt) = ∫ a, g a)) →
    ∀ (Q : ℕ → PathLaw s t) (R : PathLaw s t),
      (∀ n, IsP2PPolymer z (p n).2.2 s (p n).2.1 t (p n).1 h (Q n) ∧
        ((Q n).toMeasure {X | X ⟨s, le_rfl, h.le⟩ = (p n).2.1} = 1 ∧ (Q n).toMeasure {X | X ⟨t, h.le, le_rfl⟩ = (p n).1} = 1)) →
      IsP2PPolymer z l.2.2 s l.2.1 t l.1 h R → (R.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = l.2.1} = 1 ∧ R.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = l.1} = 1) →
      ∀ F : Finset ↥(Icc s t), Tendsto (fun n => (Q n).map (fun f (u : F) => f u))
        atTop (𝓝 (R.map (fun f (u : F) => f u))) := by
  intro z s t h p l hpl hp hCK Q R hQ hR hpinsR F
  -- Sort the requested times after adjoining both endpoints, including when F is empty.
  let left : ↥(Icc s t) := ⟨s, le_rfl, h.le⟩
  let right : ↥(Icc s t) := ⟨t, h.le, le_rfl⟩
  let G : Finset ↥(Icc s t) := insert left (insert right F)
  have hleftG : left ∈ G := Finset.mem_insert_self _ _
  have hrightG : right ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 2 ≤ G.card := by
    exact Finset.one_lt_card.mpr ⟨left, hleftG, right, hrightG,
      fun he => h.ne (congrArg Subtype.val he)⟩
  let k := G.card - 2
  have hk : G.card = k + 2 := by dsimp only [k]; omega
  let e : Fin (k + 2) ≃o G := G.orderIsoOfFin hk
  let τ : Fin (k + 2) → ↥(Icc s t) := fun i => (e i).1
  have hτ : StrictMono τ := fun _ _ hij => e.strictMono hij
  have hleft : τ 0 = left := by
    apply le_antisymm
    · have hm := e.monotone (Fin.zero_le (e.symm ⟨left, hleftG⟩))
      rw [e.apply_symm_apply] at hm
      exact Subtype.coe_le_coe.mpr hm
    · exact (τ 0).2.1
  have hright : τ (Fin.last (k + 1)) = right := by
    apply le_antisymm
    · exact (τ (Fin.last (k + 1))).2.2
    · have hm := e.monotone (Fin.le_last (e.symm ⟨right, hrightG⟩))
      rw [e.apply_symm_apply] at hm
      exact Subtype.coe_le_coe.mpr hm
  -- The shared grid-normalization interface supplies mass one for Scheffé.
  have hmass (β y x : ℝ) : IsProbabilityMeasure
      (p2pFiniteDimLaw z β y x (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ)
        (hp β _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
        (fun _w _i => hp β _ _ _ _ (hτ Fin.castSucc_lt_succ))) :=
    (GreensCDRP.fullGrid_map_subgrid (m := 0) z β y x (hp β) (hCK β)
      (Subtype.val ∘ τ) ((Subtype.strictMono_coe _).comp hτ)).1
  have hfull := tendsto_p2p_fullGrid_of_mass_one z (Subtype.val ∘ τ)
    ((Subtype.strictMono_coe _).comp hτ) hp hmass p l hpl
  have hmapn (n : ℕ) : (Q n).map (pathGrid τ) =
      ProbabilityMeasure.map (⟨p2pFiniteDimLaw z (p n).2.2 (p n).2.1 (p n).1 (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ)
        (hp _ _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
        (fun _w _i => hp _ _ _ _ _ (hτ Fin.castSucc_lt_succ)), hmass _ _ _⟩ :
        ProbabilityMeasure (Fin k → ℝ))
          (fun w => (Fin.cons (p n).2.1 (Fin.snoc w (p n).1) : Fin (k + 2) → ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact GreensCDRP.pathMarginal_eq_fullGrid_provider z _ _ _ _ _ h (hp _)
      (Q n) (hQ n).1 (hQ n).2 τ hτ hleft hright
  have hmapR : R.map (pathGrid τ) =
      ProbabilityMeasure.map (⟨p2pFiniteDimLaw z l.2.2 l.2.1 l.1 (Subtype.val ∘ τ)
        ((Subtype.strictMono_coe _).comp hτ)
        (hp _ _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
        (fun _w _i => hp _ _ _ _ _ (hτ Fin.castSucc_lt_succ)), hmass _ _ _⟩ :
        ProbabilityMeasure (Fin k → ℝ))
          (fun w => (Fin.cons l.2.1 (Fin.snoc w l.1) : Fin (k + 2) → ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact GreensCDRP.pathMarginal_eq_fullGrid_provider z _ _ _ _ _ h (hp _)
      R hR hpinsR τ hτ hleft hright
  have hgrid : Tendsto (fun n => (Q n).map (pathGrid τ))
      atTop (𝓝 (R.map (pathGrid τ))) := by
    simp_rw [hmapn, hmapR]
    exact hfull
  -- Project the sorted full grid to the original finite set.
  let pick (u : F) : Fin (k + 2) := e.symm ⟨u.1,
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩
  let project (v : Fin (k + 2) → ℝ) (u : F) := v (pick u)
  have hproject : Continuous project := continuous_pi (fun _ => continuous_apply _)
  have hpathGrid : Continuous (pathGrid τ) :=
    continuous_pi (fun i => continuous_eval_const (τ i))
  have hproject_map (M : PathLaw s t) :
      (M.map (pathGrid τ)).map project = M.map (fun f (u : F) => f u) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (M.toMeasure.map (pathGrid τ)).map project = _
    rw [Measure.map_map hproject.measurable hpathGrid.measurable]
    congr 1
    funext X u
    change X ((e (e.symm _)).1) = X u.1
    rw [e.apply_symm_apply]
  have hlimit := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hgrid hproject
  simpa only [hproject_map] using hlimit

end GreensCDRP
