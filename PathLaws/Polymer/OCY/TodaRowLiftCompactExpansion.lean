module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactDrift

@[expose] public section

/-! # Compact-uniform Toda test-function expansion

The deterministic estimate builds on `toda_row_lift_compact_drift_remainder`.
-/

open Set Filter
open scoped NNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

private theorem continuous_toda_initial_drift (n : ℕ) :
    Continuous (fun z : TodaState (n + 1) × TodaState n =>
      (Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) -
        Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i))) := by
  have hb (i : Fin (n + 1)) : Continuous (fun z : TodaState (n + 1) × TodaState n =>
      Real.exp (z.1 i.succ - z.2 i)) :=
    (((continuous_apply i.succ).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).rexp
  apply continuous_pi
  intro j
  have hs : Continuous (fun z : TodaState (n + 1) × TodaState n =>
      (Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) j) := by
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using
        (continuous_const : Continuous (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
    | cast i => simpa only [Fin.snoc_castSucc] using hb i
  have hc : Continuous (fun z : TodaState (n + 1) × TodaState n =>
      (Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i)) : TodaState (n + 1)) j) := by
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (continuous_const : Continuous (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
    | succ i => simpa only [Fin.cons_succ] using hb i
  exact hs.sub hc

private theorem compact_continuous_control {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (S : Set E) (hS : IsCompact S)
    (g : E → F) (hg : Continuous g) (η : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ S, ∀ v, ‖v‖ < r → ‖g (z + v) - g z‖ < η := by
  let U : Set (E × E) := {q | ‖g (q.1 + q.2) - g q.1‖ < η}
  have hU : IsOpen U := isOpen_lt
    ((hg.comp (continuous_fst.add continuous_snd)).sub (hg.comp continuous_fst)).norm
    continuous_const
  have htube : U ∈ (𝓝ˢ S) ×ˢ 𝓝 (0 : E) :=
    hS.mem_nhdsSet_prod_of_forall (fun z hz => by
      rw [← nhds_prod_eq]
      apply hU.mem_nhds
      change ‖g (z + 0) - g z‖ < η
      simpa using hη)
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp htube
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r, hr, ?_⟩
  intro z hz v hv
  change (z, v) ∈ U
  apply hVW ⟨subset_of_mem_nhdsSet hV hz, hball ?_⟩
  simpa [dist_eq_norm] using hv

private theorem test_function_segment_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : Differentiable ℝ f)
    (z x y : E) (r η : ℝ) (hx : x ∈ Metric.ball z r)
    (hy : y ∈ Metric.ball z r)
    (hder : ∀ q ∈ Metric.ball z r, ‖fderiv ℝ f q - fderiv ℝ f z‖ ≤ η) :
    ‖f y - f x - fderiv ℝ f z (y - x)‖ ≤ η * ‖y - x‖ := by
  let L := fderiv ℝ f z
  let g : E → ℝ := fun q => f q - L q
  have hg (q : E) : HasFDerivAt g (fderiv ℝ f q - L) q :=
    (hf q).hasFDerivAt.sub L.hasFDerivAt
  have h := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun q hq => (hg q).hasFDerivWithinAt) hder hx hy
  simp only [g, L, map_sub] at h ⊢
  have he : f y - (fderiv ℝ f z) y - (f x - (fderiv ℝ f z) x) =
      f y - f x - ((fderiv ℝ f z) y - (fderiv ℝ f z) x) := by ring
  rw [he] at h
  exact h

private theorem test_function_transfer_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : Differentiable ℝ f)
    (z x y d : E) (t r η K M κ : ℝ)
    (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hx : x ∈ Metric.ball z r) (hy : y ∈ Metric.ball z r)
    (hder : ∀ q ∈ Metric.ball z r, ‖fderiv ℝ f q - fderiv ℝ f z‖ ≤ η)
    (hM : ‖fderiv ℝ f z‖ ≤ M) (hK : ‖d‖ ≤ K)
    (hrem : ‖y - x - t • d‖ ≤ κ * t) :
    ‖f y - f x - t * fderiv ℝ f z d‖ ≤ (η * (K + κ) + M * κ) * t := by
  have hdiff : ‖y - x‖ ≤ (K + κ) * t := by
    have h := norm_add_le (y - x - t • d) (t • d)
    rw [sub_add_cancel] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h
    nlinarith [mul_le_mul_of_nonneg_left hK ht]
  have hseg := test_function_segment_bound f hf z x y r η hx hy hder
  have hlin := (fderiv ℝ f z).le_opNorm (y - x - t • d)
  have hlinbound : ‖fderiv ℝ f z (y - x - t • d)‖ ≤ M * (κ * t) := by
    exact hlin.trans (mul_le_mul hM hrem (norm_nonneg _) (le_trans (norm_nonneg _) hM))
  have ht1 := mul_le_mul_of_nonneg_left hdiff hη
  have ht2 := norm_add_le (f y - f x - fderiv ℝ f z (y - x))
    (fderiv ℝ f z (y - x - t • d))
  simp only [map_sub, map_smul, smul_eq_mul] at hlinbound ht2
  have he : f y - f x - fderiv ℝ f z (y - x) +
      (fderiv ℝ f z (y - x) - t * fderiv ℝ f z d) =
      f y - f x - t * fderiv ℝ f z d := by ring
  simp only [map_sub] at he hseg
  rw [he] at ht2
  nlinarith

/-- Compact-uniform test-function correction from `toda_row_lift_compact_drift_remainder`. -/
theorem toda_row_lift_compact_test_drift_expansion (n : ℕ)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ 1 f)
    (ε : ℝ) (hε : 0 < ε) :
    let A := C(Iic (1 : ℝ≥0), TodaState n)
    let B := C(Iic (1 : ℝ≥0), ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (z : TodaState (n + 1) × TodaState n) (a : A) =>
      (⟨fun u => WithLp.toLp 2 (z.2 + a u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_const.add a.continuous)⟩ :
        C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1))))
    let D := fun (a : A) (w : B) (u : Iic (1 : ℝ≥0)) =>
      (Fin.snoc (fun i => a u i - a ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1))
    let b := fun (z : TodaState (n + 1) × TodaState n) (i : Fin (n + 1)) =>
      Real.exp (z.1 i.succ - z.2 i)
    let d := fun z => (Fin.snoc (b z) 0 : TodaState (n + 1)) - Fin.cons 0 (b z)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ S, ∀ (a : A) (w : B) (u : Iic (1 : ℝ≥0)),
        ‖a‖ ≤ δ → ‖w‖ ≤ δ → (u.1 : ℝ) ≤ δ →
        |f (F 1 z.1 (p z a) w u, z.2 + a u) -
          f (z.1 + D a w u, z.2 + a u) -
          (u.1 : ℝ) * fderiv ℝ f z (d z, 0)| ≤ ε * (u.1 : ℝ) := by
  classical
  intro A B F p D b d
  -- Compact control supplies bounds even when the initial set is empty.
  have hd : Continuous d := continuous_toda_initial_drift n
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  obtain ⟨K₀, hK₀⟩ := hS.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf'.continuousOn
  let K := max K₀ 0 + 1
  let M := max M₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hKb (z) (hz : z ∈ S) : ‖d z‖ ≤ K :=
    (hK₀ z hz).trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  have hMb (z) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ M :=
    (hM₀ z hz).trans (by dsimp [M]; linarith [le_max_left M₀ 0])
  let κ := ε / (4 * M)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let η := ε / (4 * (K + κ))
  have hη : 0 < η := by dsimp [η]; positivity
  have hbudget : η * (K + κ) + M * κ ≤ ε := by
    dsimp [η, κ]
    have hm : M ≠ 0 := ne_of_gt hM
    have hk : K + ε / (4 * M) ≠ 0 := by positivity
    field_simp
    nlinarith
  -- The derivative varies little in a uniform tube around the starts.
  obtain ⟨r, hr, hrder⟩ := compact_continuous_control S hS (fderiv ℝ f) hf' η hη
  obtain ⟨ρ, hρ, hρdrift⟩ := toda_row_lift_compact_drift_remainder n S hS κ hκ
  let δ := min ρ (r / (4 * (K + κ + 1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro z hz a w u ha hw hu
  have ht : 0 ≤ (u.1 : ℝ) := u.1.coe_nonneg
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδr : δ ≤ r / (4 * (K + κ + 1)) := min_le_right _ _
  have hrem := hρdrift z hz a w u (ha.trans hδρ) (hw.trans hδρ) (hu.trans hδρ)
  -- The affine endpoint and the actual endpoint lie in the derivative tube.
  have ha_u : ‖a u‖ ≤ δ := (a.norm_coe_le_norm u).trans ha
  have ha_0 : ‖a ⟨0, zero_le_one⟩‖ ≤ δ := (a.norm_coe_le_norm _).trans ha
  have hw_u : ‖w u‖ ≤ δ := (w.norm_coe_le_norm u).trans hw
  have hw_0 : ‖w ⟨0, zero_le_one⟩‖ ≤ δ := (w.norm_coe_le_norm _).trans hw
  have hD : ‖D a w u‖ ≤ 2 * δ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    cases j using Fin.lastCases with
    | last =>
      simp only [D, Fin.snoc_last]
      exact (norm_sub_le _ _).trans (by linarith)
    | cast i =>
      simp only [D, Fin.snoc_castSucc]
      exact (norm_sub_le _ _).trans (by
        have h1 := (norm_le_pi_norm (a u) i).trans ha_u
        have h2 := (norm_le_pi_norm (a ⟨0, zero_le_one⟩) i).trans ha_0
        linarith)
  have hdiff : ‖F 1 z.1 (p z a) w u - (z.1 + D a w u)‖ ≤ (K + κ) * (u.1 : ℝ) := by
    have hh := norm_add_le
      (F 1 z.1 (p z a) w u - (z.1 + D a w u) - (u.1 : ℝ) • d z)
      ((u.1 : ℝ) • d z)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hh
    nlinarith [mul_le_mul_of_nonneg_left (hKb z hz) ht]
  have hsmall : (K + κ + 3) * δ < r := by
    have hp : 0 < 4 * (K + κ + 1) := by positivity
    have hh := (le_div_iff₀ hp).mp hδr
    nlinarith
  let x := (z.1 + D a w u, z.2 + a u)
  let y := (F 1 z.1 (p z a) w u, z.2 + a u)
  have hx : x ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have he : x - z = (D a w u, a u) := by simp [x, Prod.ext_iff]
    rw [he, Prod.norm_def]
    exact (max_le hD (by linarith)).trans_lt (by nlinarith)
  have hy : y ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hh := norm_add_le (y - x) (x - z)
    rw [sub_add_sub_cancel] at hh
    have hxy : ‖y - x‖ ≤ (K + κ) * (u.1 : ℝ) := by
      simpa only [y, x, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg _)] using hdiff
    have hxz : ‖x - z‖ ≤ 2 * δ := by
      have he : x - z = (D a w u, a u) := by simp [x, Prod.ext_iff]
      rw [he, Prod.norm_def]
      exact max_le hD (by linarith)
    exact (hh.trans (add_le_add hxy hxz)).trans_lt (by nlinarith)
  have hder (q : TodaState (n + 1) × TodaState n) (hq : q ∈ Metric.ball z r) :
      ‖fderiv ℝ f q - fderiv ℝ f z‖ ≤ η := by
    have hq' : ‖q - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hh := hrder z hz (q - z) hq'
    simpa only [add_sub_cancel] using hh.le
  have hrem' : ‖y - x - (u.1 : ℝ) • (d z, 0)‖ ≤ κ * (u.1 : ℝ) := by
    simpa only [y, x, Prod.mk_sub_mk, Prod.smul_mk, smul_zero, sub_self,
      Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using hrem
  -- Apply the segment estimate and spend the chosen error budget.
  have hfinal := test_function_transfer_bound f (hf.differentiable (by norm_num)) z x y
    (d z, 0) (u.1 : ℝ) r η K M κ ht hη.le hx hy hder (hMb z hz)
    (by simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using hKb z hz)
    hrem'
  have := hfinal.trans (mul_le_mul_of_nonneg_right hbudget ht)
  simpa only [x, y, Real.norm_eq_abs] using this

end PathLaws.Polymer.OCY
