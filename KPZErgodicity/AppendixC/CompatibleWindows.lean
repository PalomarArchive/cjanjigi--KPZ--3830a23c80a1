module

public import KPZErgodicity.AppendixC.FieldCarriers

/-! Compatible future windows and their continuous gluing in `pr:bfP3`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open scoped Topology

/-- `pr:bfP3`: adjacent restrictions agree in a compatible family of future windows. -/
abbrev CompatibleWindows :=
  {p : ∀ n : ℕ, GammaS (-(n : ℝ)) //
    ∀ n, restrictST
      (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by
        simp only [Nat.cast_add, Nat.cast_one]; linarith)
      (p (n + 1)) = p n}

/-- `pr:bfP3`: the adjacent compatibility equations define a closed set. -/
theorem compatible_isClosed :
    IsClosed {p : ∀ n : ℕ, GammaS (-(n : ℝ)) |
      ∀ n, restrictST
        (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by
          simp only [Nat.cast_add, Nat.cast_one]; linarith)
        (p (n + 1)) = p n} := by
  -- Each equation is the equalizer of two continuous coordinate maps.
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  exact isClosed_eq
    ((continuous_restrictST _ _ _).comp (continuous_apply (n + 1)))
    (continuous_apply n)

/-- `pr:bfP3`: the restrictions of a global field form a compatible family. -/
def compatibleRestriction (p : Gamma) : CompatibleWindows :=
  ⟨fun n => restrictS (-(n : ℝ)) p, fun _ => rfl⟩

private theorem exists_window (s t : ℝ) :
    ∃ n : ℕ, -(n : ℝ) ≤ s ∧ -(n : ℝ) ≤ t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-s) (-t))
  exact ⟨n, by linarith [le_max_left (-s) (-t)],
    by linarith [le_max_right (-s) (-t)]⟩

/-- `pr:bfP3`: future-window restrictions determine the global field uniquely. -/
theorem compatibleRestriction_injective : Function.Injective compatibleRestriction := by
  intro p q h
  have hcoord (n : ℕ) : restrictS (-(n : ℝ)) p = restrictS (-(n : ℝ)) q :=
    congrArg (fun r : CompatibleWindows => r.1 n) h
  -- Every strict-time parameter lies in a future Green window.
  apply Prod.ext
  · ext r
    obtain ⟨n, hn, _⟩ := exists_window r.1.1 r.1.2.2.1
    exact congrArg (fun z : GammaS (-(n : ℝ)) => z.1 ⟨r.1, hn, r.2⟩) (hcoord n)
  -- Both time coordinates of a cocycle parameter lie in one future window.
  · ext r
    obtain ⟨n, hs, ht⟩ := exists_window r.1 r.2.2.1
    exact congrArg (fun z : GammaS (-(n : ℝ)) => z.2 ⟨r, hs, ht⟩) (hcoord n)

private theorem compatible_restrict (p : CompatibleWindows) {n m : ℕ} (h : n ≤ m) :
    restrictST (show -(m : ℝ) ≤ -(n : ℝ) by exact neg_le_neg (Nat.cast_le.mpr h))
      (p.1 m) = p.1 n := by
  induction m, h using Nat.le_induction with
  | base =>
    apply Prod.ext <;> ext r <;> rfl
  | succ m h ih =>
    rw [← ih, ← p.2 m]
    rfl

private theorem compatible_U (p : CompatibleWindows) (n m : ℕ)
    (r : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hn : -(n : ℝ) ≤ r.1.1) (hm : -(m : ℝ) ≤ r.1.1) :
    (p.1 n).1 ⟨r.1, hn, r.2⟩ = (p.1 m).1 ⟨r.1, hm, r.2⟩ := by
  rcases le_total n m with h | h
  · exact (congrArg (fun z : GammaS (-(n : ℝ)) => z.1 ⟨r.1, hn, r.2⟩)
      (compatible_restrict p h)).symm
  · exact congrArg (fun z : GammaS (-(m : ℝ)) => z.1 ⟨r.1, hm, r.2⟩)
      (compatible_restrict p h)

private theorem compatible_R (p : CompatibleWindows) (n m : ℕ) (r : ℝ × ℝ × ℝ × ℝ)
    (hns : -(n : ℝ) ≤ r.1) (hnt : -(n : ℝ) ≤ r.2.2.1)
    (hms : -(m : ℝ) ≤ r.1) (hmt : -(m : ℝ) ≤ r.2.2.1) :
    (p.1 n).2 ⟨r, hns, hnt⟩ = (p.1 m).2 ⟨r, hms, hmt⟩ := by
  rcases le_total n m with h | h
  · exact (congrArg (fun z : GammaS (-(n : ℝ)) => z.2 ⟨r, hns, hnt⟩)
      (compatible_restrict p h)).symm
  · exact congrArg (fun z : GammaS (-(m : ℝ)) => z.2 ⟨r, hms, hmt⟩)
      (compatible_restrict p h)

private def greenCover (n : ℕ) : Set (CompatibleWindows × ↥GreensCDRP.strictTimeOrderedQuadruples) :=
  {z | -(n : ℝ) ≤ z.2.1.1}

private def cocycleCover (n : ℕ) : Set (CompatibleWindows × (ℝ × ℝ × ℝ × ℝ)) :=
  {z | -(n : ℝ) ≤ z.2.1 ∧ -(n : ℝ) ≤ z.2.2.2.1}

private def greenLocal (n : ℕ) : C(greenCover n, ℝ) where
  toFun z := (z.1.1.1 n).1 ⟨z.1.2.1, z.2, z.1.2.2⟩
  continuous_toFun := by
    have hf : Continuous (fun z : greenCover n => (z.1.1.1 n).1) :=
      continuous_fst.comp ((continuous_apply n).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
    have hx : Continuous (fun z : greenCover n =>
        (⟨z.1.2.1, z.2, z.1.2.2⟩ : US (-(n : ℝ)))) := by fun_prop
    exact continuous_eval.comp (hf.prodMk hx)

private def cocycleLocal (n : ℕ) : C(cocycleCover n, ℝ) where
  toFun z := (z.1.1.1 n).2 ⟨z.1.2, z.2⟩
  continuous_toFun := by
    have hf : Continuous (fun z : cocycleCover n => (z.1.1.1 n).2) :=
      continuous_snd.comp ((continuous_apply n).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
    have hx : Continuous (fun z : cocycleCover n =>
        (⟨z.1.2, z.2⟩ : RS (-(n : ℝ)))) := by fun_prop
    exact continuous_eval.comp (hf.prodMk hx)

private theorem greenCover_nhds (z : CompatibleWindows × ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ n, greenCover n ∈ nhds z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-z.2.1.1)
  have hlt : -(n : ℝ) < z.2.1.1 := by linarith
  exact ⟨n, Filter.mem_of_superset
    (IsOpen.mem_nhds (isOpen_lt continuous_const
      (show Continuous (fun z : CompatibleWindows × ↥GreensCDRP.strictTimeOrderedQuadruples => z.2.1.1) by fun_prop)) hlt)
    (fun _ h => le_of_lt h)⟩

private theorem cocycleCover_nhds (z : CompatibleWindows × (ℝ × ℝ × ℝ × ℝ)) :
    ∃ n, cocycleCover n ∈ nhds z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-z.2.1) (-z.2.2.2.1))
  have hs : -(n : ℝ) < z.2.1 := by linarith [le_max_left (-z.2.1) (-z.2.2.2.1)]
  have ht : -(n : ℝ) < z.2.2.2.1 := by linarith [le_max_right (-z.2.1) (-z.2.2.2.1)]
  exact ⟨n, Filter.mem_of_superset
    (IsOpen.mem_nhds ((isOpen_lt continuous_const
      (show Continuous (fun z : CompatibleWindows × (ℝ × ℝ × ℝ × ℝ) => z.2.1) by fun_prop)).inter
      (isOpen_lt continuous_const
      (show Continuous (fun z : CompatibleWindows × (ℝ × ℝ × ℝ × ℝ) => z.2.2.2.1) by fun_prop))) ⟨hs, ht⟩)
    (fun _ h => ⟨h.1.le, h.2.le⟩)⟩

private noncomputable def greenGlue : C(CompatibleWindows × ↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) :=
  ContinuousMap.liftCover greenCover greenLocal
    (fun n m z hn hm => compatible_U z.1 n m z.2 hn hm) greenCover_nhds

private noncomputable def cocycleGlue : C(CompatibleWindows × (ℝ × ℝ × ℝ × ℝ), ℝ) :=
  ContinuousMap.liftCover cocycleCover cocycleLocal
    (fun n m z hn hm => compatible_R z.1 n m z.2 hn.1 hn.2 hm.1 hm.2) cocycleCover_nhds

private noncomputable def glue (p : CompatibleWindows) : Gamma :=
  (greenGlue.curry p, cocycleGlue.curry p)

private theorem glue_restrict (p : CompatibleWindows) (n : ℕ) :
    restrictS (-(n : ℝ)) (glue p) = p.1 n := by
  apply Prod.ext
  · ext r
    exact ContinuousMap.liftCover_coe (S := greenCover) (φ := greenLocal)
      (hφ := fun n m z hn hm => compatible_U z.1 n m z.2 hn hm)
      (hS := greenCover_nhds) (⟨(p, ⟨r.1, r.2.2⟩), r.2.1⟩ : greenCover n)
  · ext r
    exact ContinuousMap.liftCover_coe (S := cocycleCover) (φ := cocycleLocal)
      (hφ := fun n m z hn hm => compatible_R z.1 n m z.2 hn.1 hn.2 hm.1 hm.2)
      (hS := cocycleCover_nhds) (⟨(p, r.1), r.2⟩ : cocycleCover n)

/-- `pr:bfP3`: compatible future windows glue uniquely, with the compact-open topology. -/
theorem compatible_windows_homeomorph :
    ∃ e : Gamma ≃ₜ CompatibleWindows,
      ∀ p n, (e p).1 n = restrictS (-(n : ℝ)) p := by
  -- Gluing on neighborhoods gives a jointly continuous field and hence a continuous inverse.
  have hglue : Continuous glue :=
    (greenGlue.curry.continuous).prodMk cocycleGlue.curry.continuous
  have hright (p : CompatibleWindows) : compatibleRestriction (glue p) = p := by
    apply Subtype.ext
    funext n
    exact glue_restrict p n
  -- Coordinate restrictions are continuous and determine the original global field.
  have hleft (p : Gamma) : glue (compatibleRestriction p) = p :=
    compatibleRestriction_injective (hright (compatibleRestriction p))
  have hrestrict : Continuous compatibleRestriction := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => continuous_restrictS _
  refine ⟨{
    toFun := compatibleRestriction
    invFun := glue
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hrestrict
    continuous_invFun := hglue
  }, ?_⟩
  intro p n
  rfl

end KPZErgodicity.AppendixCExtension
