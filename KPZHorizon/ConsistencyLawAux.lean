module

public import KPZHorizon.Consistency
public import KPZHorizon.MultilineInvariant
public import Mathlib.Probability.HasLaw

@[expose] public section

/-! # Law adapters for finite queue consistency

H, `lem:OCY_consis` and `eqn:marg`: independent input blocks and the
common drift shift needed to use Appendix A's positive-drift theorem.
-/

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

namespace KPZHorizon

/-- H, proof of `lem:OCY_consis`: disjoint finite blocks of independent
paths are independent as whole path vectors. -/
theorem independent_path_blocks {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N p q : ℕ} (X : Ω → Fin N → PinnedPath)
    (mX : ∀ j, Measurable (fun ω => X ω j))
    (hX : iIndepFun (fun j ω => X ω j) P)
    (e : Fin p → Fin N) (f : Fin q → Fin N)
    (hef : ∀ j k, e j ≠ f k) :
    IndepFun (fun ω j => X ω (e j)) (fun ω k => X ω (f k)) P := by
  classical
  let S := Finset.univ.image e
  let T := Finset.univ.image f
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy
    exact hef j k hk.symm
  have hi := hX.indepFun_finset S T hST mX
  exact hi.comp
    (Measurable.of_eval fun j => measurable_pi_apply
      (⟨e j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩ : S))
    (Measurable.of_eval fun k => measurable_pi_apply
      (⟨f k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩ : T))

/-- H, `diff` and `Rscaling`: a common drift addition commutes with every
step of the full multiline update, including the final residual. -/
theorem multiline_update_addDrift (β : PositiveTemperature) (α : ℝ) {n : ℕ}
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (C : Fin (n + 1) → PinnedPath) (Z : Fin n → PinnedPath)
    (h : is_multiline_update β B Y C Z) :
    is_multiline_update β (tTransformPinned unitTemperature α B)
      (tTransformPaths unitTemperature α Y)
      (tTransformPaths unitTemperature α C)
      (tTransformPaths unitTemperature α Z) := by
  refine ⟨congrArg (tTransformPinned unitTemperature α) h.1, fun j => ?_⟩
  exact ⟨by simpa only [temperatureProduct_unit, tTransformPaths] using
      is_r_tTransform_provider β unitTemperature α _ _ _ (h.2 j).1,
    by simpa only [temperatureProduct_unit, tTransformPaths] using
      is_d_tTransform_provider β unitTemperature α _ _ _ (h.2 j).2⟩

/-- H, proof of lem:OCY_consis: Appendix A's positive-drift law extends
to arbitrary real ordered drifts by a common drift addition and cancellation
(KH-E60). -/
theorem multiline_real_law
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (lam : OrderedDrifts n) (ha : a < lam.1 ⟨0, hn⟩)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν)
    (B : Ω → PinnedPath) (Y : Ω → Fin n → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : HasLaw Y ν P) (hInd : IndepFun B Y P)
    (C : Ω → Fin (n + 1) → PinnedPath) (Z : Ω → Fin n → PinnedPath)
    (mZ : Measurable Z)
    (hupdate : ∀ᵐ ω ∂P, is_multiline_update β (B ω) (Y ω) (C ω) (Z ω)) :
    HasLaw Z ν P := by
  -- Shift the smallest retained drift to one, preserving the driver gap.
  let α := 1 - lam.1 ⟨0, hn⟩
  let S := tTransformPaths unitTemperature α (n := n)
  have mS : Measurable S := (tTransform_measurable_provider unitTemperature α n).2.2
  have mB := (tTransform_measurable_provider unitTemperature α 0).2.1
  have hpos (j : Fin n) : 0 < (tTransformDrifts unitTemperature α lam).1 j := by
    have hj := lam.2.monotone (show (⟨0, hn⟩ : Fin n) ≤ j from Nat.zero_le _)
    change 0 < 1 * lam.1 j + α
    dsimp only [α]
    linarith only [hj]
  have hgap : a + α < (tTransformDrifts unitTemperature α lam).1 ⟨0, hn⟩ := by
    change a + α < 1 * lam.1 ⟨0, hn⟩ + α
    linarith only [ha]
  have hBS : is_two_sided_brownian_with_drift
      (fun ω => (tTransformPinned unitTemperature α (B ω)).1) P 1 (a + α) := by
    simpa only [unitTemperature, one_mul, tTransformPinned] using
      brownian_tTransform P (fun ω => (B ω).1) a hB unitTemperature α
  have hYS : HasLaw (S ∘ Y) (ν.map S) P :=
    (hasLaw_map mS.aemeasurable).comp hY
  obtain ⟨C', Z', h', hlaw⟩ := multiline_invariant_distribution_provider P β n hn
    (a + α) (tTransformDrifts unitTemperature α lam) hpos hgap (ν.map S)
    (is_nu_tTransform unitTemperature α lam ν hν)
    (tTransformPinned unitTemperature α ∘ B) (S ∘ Y) hBS hYS
    (hInd.comp mB mS)
  -- The shifted realization is the same update by deterministic uniqueness.
  have he : (S ∘ Z) =ᵐ[P] Z' := by
    filter_upwards [hupdate, h'] with ω hω hω'
    exact congrArg Prod.snd (multiline_update_unique β _ _ _ _ _ _
      (multiline_update_addDrift β α _ _ _ _ hω) hω')
  have hZS := hlaw.congr he
  -- Cancel the injective common-drift transformation on measures.
  have hinj : Function.Injective S := by
    intro V W h
    funext j
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    have hx := congrArg (fun V : Fin n → PinnedPath => V j x) h
    change 1⁻¹ * V j (1 ^ 2 * x) + α * x =
      1⁻¹ * W j (1 ^ 2 * x) + α * x at hx
    simpa only [inv_one, one_pow, one_mul, add_left_inj] using hx
  refine ⟨mZ.aemeasurable, (mS.measurableEmbedding hinj).map_injective ?_⟩
  exact (Measure.map_map mS mZ).trans hZS.map_eq

/-- H, proof of `lem:OCY_consis`: the product input on its actual ordered
slope subtype still has independent pinned coordinates. -/
theorem nu_subtype_independent {n : ℕ} (lam : OrderedDrifts n)
    (ν : Measure (ySpaceReal n)) (hν : is_nu lam (ν.map Subtype.val)) :
    iIndepFun (fun j (Y : ySpaceReal n) => Y.1 j) ν := by
  let : IsProbabilityMeasure (ν.map Subtype.val) := hν.1
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  have h := (indep_map_iff ν Subtype.val measurable_subtype_coe
    (fun j (Y : Fin n → PinnedPath) => (Y j).1)
    (fun j => measurable_subtype_coe.comp (measurable_pi_apply j))).mp hν.2.1
  simpa only [iIndepFun_iff_iIndep, Subtype.instMeasurableSpace,
    MeasurableSpace.comap_comp, Function.comp_def] using h

/-- H, Appendix A and the proof of lem:OCY_consis: the measurable full
multiline update drops its driver and preserves the remaining product law. -/
theorem multiline_ordered_law
    (β : PositiveTemperature) (n : ℕ) (lam : OrderedDrifts (n + 1))
    (ν : Measure (ySpaceReal (n + 1))) (hν : is_nu lam (ν.map Subtype.val))
    (G : ySpaceReal (n + 1) → (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath))
    (mG : Measurable G)
    (hG : ∀ Y, is_multiline_update β (Y.1 0) (fun j => Y.1 j.succ)
      (G Y).1 (G Y).2) :
    (ν.map (fun Y => (G Y).2)) = ν.map (fun Y j => Y.1 j.succ) := by
  let V : ySpaceReal (n + 1) → Fin n → PinnedPath := fun Y j => Y.1 j.succ
  have mV : Measurable V := Measurable.of_eval fun j =>
    (measurable_pi_apply j.succ).comp measurable_subtype_coe
  have mZ : Measurable (fun Y => (G Y).2) := measurable_snd.comp mG
  cases n with
  | zero =>
      -- The empty suffix has its unique empty-product law.
      congr 1
      funext Y j
      exact Fin.elim0 j
  | succ n =>
      let : IsProbabilityMeasure (ν.map Subtype.val) := hν.1
      let : IsProbabilityMeasure ν :=
        Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
      have htail : is_nu (subvectorDrifts lam (Fin.succOrderEmb (n + 1))) (ν.map V) := by
        have h := is_nu_pathSubvector lam _ hν (Fin.succOrderEmb (n + 1))
        rw [Measure.map_map (measurable_pathSubvector _) measurable_subtype_coe] at h
        exact h
      have hB := (brownian_map_iff ν Subtype.val measurable_subtype_coe
        (fun Y : Fin (n + 2) → PinnedPath => (Y 0).1)
        (measurable_subtype_coe.comp (measurable_pi_apply 0)) 1 (lam.1 0)).mp (hν.2.2 0)
      have hblocks := independent_path_blocks ν Subtype.val
        (fun j => (measurable_pi_apply j).comp measurable_subtype_coe)
        (nu_subtype_independent lam ν hν) (fun _ : Fin 1 => (0 : Fin (n + 2)))
        (Fin.succ : Fin (n + 1) → Fin (n + 2)) (by intro j k h; exact Fin.succ_ne_zero k h.symm)
      have hInd : IndepFun (fun Y : ySpaceReal (n + 2) => Y.1 0) V ν :=
        hblocks.comp (measurable_pi_apply 0) measurable_id
      exact (multiline_real_law ν β (n + 1)
        (by omega) (lam.1 0) (subvectorDrifts lam (Fin.succOrderEmb (n + 1)))
        (lam.2 (by change (0 : ℕ) < 1; omega)) (ν.map V) htail
        (fun Y => Y.1 0) V hB (hasLaw_map mV.aemeasurable) hInd
        (fun Y => (G Y).1) (fun Y => (G Y).2) mZ
        (Filter.Eventually.of_forall hG)).map_eq

end KPZHorizon
