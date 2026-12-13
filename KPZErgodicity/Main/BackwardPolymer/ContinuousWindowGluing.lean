module

public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw
public import PathLaws.Convergence.CompactBoxPathGluing
import PathLaws.Extension.Provider.KolmogorovExtension
import Mathlib

/-! Continuous half-line window gluing for `sem-pol.a`. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace KPZErgodicity

private def cut (t : ℝ) (n : ℕ) : ℝ := t - (n + 1 : ℕ)

private theorem cut_lt (t : ℝ) (n : ℕ) : cut t n < t := by
  simp only [cut, Nat.cast_add, Nat.cast_one]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private theorem cut_antitone (t : ℝ) {n m : ℕ} (h : n ≤ m) : cut t m ≤ cut t n := by
  simp only [cut, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) ≤ m := Nat.cast_le.mpr h
  linarith

private def windowCoordinates (t : ℝ) (F : Finset ℕ) :
    GreensCDRP.Path (cut t (F.sup id)) t → ∀ i : F, GreensCDRP.Path (cut t i) t :=
  fun p i => GreensCDRP.restrictPath (cut_antitone t (Finset.le_sup (f := id) i.2)) le_rfl p

private theorem restriction_continuous {s u t : ℝ} (h : s ≤ u) :
    Continuous (GreensCDRP.restrictPath (t := t) h le_rfl) := by
  exact ContinuousMap.continuous_precomp ⟨_, continuous_subtype_val.subtype_mk _⟩

private theorem windowCoordinates_measurable (t : ℝ) (F : Finset ℕ) :
    Measurable (windowCoordinates t F) :=
  Measurable.of_eval fun i => (restriction_continuous (cut_antitone t
    (Finset.le_sup (f := id) i.2))).measurable


private theorem projective_windows (t : ℝ)
    (L : ∀ r : ℝ, r < t → GreensCDRP.PathLaw r t)
    (hcons : ∀ (r s : ℝ) (hr : r < t) (hs : s < t) (hrs : r ≤ s),
      Measure.map (GreensCDRP.restrictPath hrs le_rfl) (L r hr).toMeasure =
        (L s hs).toMeasure) :
    ∃ μ : Measure (∀ n : ℕ, GreensCDRP.Path (cut t n) t), IsProbabilityMeasure μ ∧
      IsProjectiveLimit μ (fun F : Finset ℕ =>
        Measure.map (windowCoordinates t F) (L (cut t (F.sup id)) (cut_lt t _)).toMeasure) := by
  classical
  let P : ∀ F : Finset ℕ, Measure (∀ i : F, GreensCDRP.Path (cut t i) t) :=
    fun F => Measure.map (windowCoordinates t F) (L (cut t (F.sup id)) (cut_lt t _)).toMeasure
  let (F : Finset ℕ) : IsProbabilityMeasure (P F) := by
    dsimp [P]
    infer_instance
  -- A larger finite set is obtained by restriction from its largest window.
  have hP : IsProjectiveMeasureFamily (α := fun n : ℕ => GreensCDRP.Path (cut t n) t) P := by
    intro I J hJI
    have hle : cut t (I.sup id) ≤ cut t (J.sup id) := cut_antitone t (Finset.sup_mono hJI)
    change Measure.map (windowCoordinates t J) (L _ _).toMeasure =
      Measure.map (Finset.restrict₂ (π := fun n : ℕ => GreensCDRP.Path (cut t n) t) hJI) (Measure.map (windowCoordinates t I) (L _ _).toMeasure)
    rw [← hcons _ _ (cut_lt t _) (cut_lt t _) hle]
    rw [Measure.map_map (windowCoordinates_measurable t J)
      (restriction_continuous hle).measurable,
      Measure.map_map (Finset.measurable_restrict₂
        (X := fun n : ℕ => GreensCDRP.Path (cut t n) t) hJI)
        (windowCoordinates_measurable t I)]
    rfl
  -- Kolmogorov extension supplies the joint law of all exhaustion windows.
  obtain ⟨μ, hμ, _⟩ := PathLaws.existsUnique_projective_limit_probability_measure_provider
    ℕ (fun n => GreensCDRP.Path (cut t n) t) P hP
  exact ⟨μ, hμ⟩


private theorem projective_windows_compatible (t : ℝ)
    (L : ∀ r : ℝ, r < t → GreensCDRP.PathLaw r t)
    (μ : Measure (∀ n : ℕ, GreensCDRP.Path (cut t n) t))
    (hμ : IsProjectiveLimit μ (fun F : Finset ℕ =>
      Measure.map (windowCoordinates t F) (L (cut t (F.sup id)) (cut_lt t _)).toMeasure)) :
    ∀ᵐ p ∂μ, ∀ n, GreensCDRP.restrictPath
      (cut_antitone t (Nat.le_succ n)) le_rfl (p (n + 1)) = p n := by
  classical
  apply ae_all_iff.mpr
  intro n
  let F : Finset ℕ := {n, n + 1}
  let : ∀ i : F, BorelSpace (GreensCDRP.Path (cut t i) t) := fun _ => inferInstance
  let : ∀ i : F, SecondCountableTopology (GreensCDRP.Path (cut t i) t) := fun _ => inferInstance
  let : BorelSpace (∀ i : F, GreensCDRP.Path (cut t i) t) := Pi.borelSpace
  have hn : n ∈ F := by simp [F]
  have hn' : n + 1 ∈ F := by simp [F]
  let E : Set (∀ i : F, GreensCDRP.Path (cut t i) t) :=
    {p | GreensCDRP.restrictPath (cut_antitone t (Nat.le_succ n)) le_rfl
      (p ⟨n + 1, hn'⟩) = p ⟨n, hn⟩}
  have hE : MeasurableSet E :=
    (isClosed_eq ((restriction_continuous (cut_antitone t (Nat.le_succ n))).comp
      (continuous_apply (⟨n + 1, hn'⟩ : F))) (continuous_apply (⟨n, hn⟩ : F))).measurableSet
  -- The two-window marginal is supported on compatible restrictions.
  have hfull : ∀ᵐ p ∂Measure.map (windowCoordinates t F)
      (L (cut t (F.sup id)) (cut_lt t _)).toMeasure, p ∈ E := by
    apply (ae_map_iff (windowCoordinates_measurable t F).aemeasurable hE).mpr
    exact ae_of_all _ fun _ => rfl
  have hm := hμ F
  dsimp only at hm
  rw [← hm] at hfull
  exact (ae_map_iff (by fun_prop) hE).mp hfull


private theorem restrict_all (t : ℝ)
    (p : ∀ n : ℕ, GreensCDRP.Path (cut t n) t)
    (hp : ∀ n, GreensCDRP.restrictPath (cut_antitone t (Nat.le_succ n)) le_rfl
      (p (n + 1)) = p n) {n m : ℕ} (h : n ≤ m) :
    GreensCDRP.restrictPath (cut_antitone t h) le_rfl (p m) = p n := by
  -- Compose adjacent restrictions along the exhaustion.
  induction m, h using Nat.le_induction with
  | base => ext x; rfl
  | succ m hm ih =>
    rw [← ih, ← hp m]
    rfl

private def cover (t : ℝ) (n : ℕ) : Set (Set.Iic t) :=
  {x | cut t n ≤ x.1}

private def localWindow (t : ℝ) (n : ℕ) (p : GreensCDRP.Path (cut t n) t) :
    C(cover t n, ℝ) :=
  p.comp ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩,
    by fun_prop⟩

private theorem localWindow_continuous (t : ℝ) (n : ℕ) :
    Continuous (localWindow t n) := by
  change Continuous (fun p : GreensCDRP.Path (cut t n) t => p.comp
    (⟨fun x : cover t n => ⟨x.1.1, x.2, x.1.2⟩, by fun_prop⟩ :
      C(cover t n, Set.Icc (cut t n) t)))
  exact ContinuousMap.continuous_precomp _

private theorem cover_interior (t : ℝ) (x : Set.Iic t) :
    ∃ n, x ∈ interior (cover t n) := by
  -- Strict inequality at the left endpoint gives a relative neighbourhood,
  -- including at the terminal time t.
  obtain ⟨n, hn⟩ := exists_nat_gt (t - x.1)
  have hx : cut t n < x.1 := by
    simp only [cut, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact Filter.mem_of_superset
    ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hx)
    (fun _ hy => hy.le)

private theorem cover_compact (t : ℝ) (n : ℕ) : IsCompact (cover t n) := by
  -- Each relative window is homeomorphic to the corresponding closed interval.
  have hc : IsCompact ((Subtype.val : Set.Iic t → ℝ) ⁻¹' Set.Icc (cut t n) t) := by
    exact isClosed_Iic.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  convert hc using 1
  ext x
  simp only [cover, mem_ofPred_eq, mem_preimage, mem_Icc]
  exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩


private abbrev WindowFamily (t : ℝ) :=
  {p : ∀ n : ℕ, GreensCDRP.Path (cut t n) t // ∀ n,
    GreensCDRP.restrictPath (cut_antitone t (Nat.le_succ n)) le_rfl (p (n + 1)) = p n}

private theorem windowFamily_closed (t : ℝ) : IsClosed
    {p : ∀ n : ℕ, GreensCDRP.Path (cut t n) t | ∀ n,
      GreensCDRP.restrictPath (cut_antitone t (Nat.le_succ n)) le_rfl (p (n + 1)) = p n} := by
  -- Adjacent compatibility is a countable intersection of closed equalizers.
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq
    ((restriction_continuous (cut_antitone t (Nat.le_succ n))).comp (continuous_apply (n + 1)))
    (continuous_apply n)

private def coverWindows (t : ℝ) (p : WindowFamily t) :
    {f : ∀ n, C(cover t n, ℝ) // PathLaws.Compatible (cover t) f} := by
  refine ⟨fun n => localWindow t n (p.1 n), ?_⟩
  -- On overlaps, compare both paths inside the larger exhaustion window.
  intro n m x hn hm
  rcases le_total n m with h | h
  · have he := restrict_all t p.1 p.2 h
    exact (congrArg (fun q : GreensCDRP.Path (cut t n) t => q ⟨x.1, hn, x.2⟩) he).symm
  · have he := restrict_all t p.1 p.2 h
    exact congrArg (fun q : GreensCDRP.Path (cut t m) t => q ⟨x.1, hm, x.2⟩) he

private theorem coverWindows_continuous (t : ℝ) : Continuous (coverWindows t) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (localWindow_continuous t n).comp
    ((continuous_apply n).comp continuous_subtype_val)

private noncomputable def glued (t : ℝ) (p : WindowFamily t) : BackwardPolymerPath t :=
  PathLaws.glue (cover t) (cover_interior t) (coverWindows t p)

private theorem glued_continuous (t : ℝ) : Continuous (glued t) :=
  (PathLaws.continuous_glue (cover t) (cover_interior t) (cover_compact t)).comp
    (coverWindows_continuous t)

private theorem glued_window (t : ℝ) (p : WindowFamily t) (n : ℕ) :
    backwardPolymerWindow (cut t n) t (glued t p) = p.1 n := by
  -- The compact-cover gluing map recovers each local path on the whole window.
  ext x
  have h := congrArg (fun f : C(cover t n, ℝ) => f ⟨⟨x.1, x.2.2⟩, x.2.1⟩)
    (PathLaws.glue_restrict (cover t) (cover_interior t) (coverWindows t p) n)
  exact h


private theorem exists_cut_le (t r : ℝ) : ∃ n, cut t n ≤ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
  refine ⟨n, ?_⟩
  simp only [cut, Nat.cast_add, Nat.cast_one]
  linarith

private theorem backwardWindow_continuous (r t : ℝ) :
    Continuous (backwardPolymerWindow r t) := by
  exact ContinuousMap.continuous_precomp ⟨_, continuous_subtype_val.subtype_mk _⟩

private def restrictions (t : ℝ) (p : BackwardPolymerPath t) :
    ∀ n, GreensCDRP.Path (cut t n) t := fun n => backwardPolymerWindow (cut t n) t p

private theorem restrictions_continuous (t : ℝ) : Continuous (restrictions t) :=
  continuous_pi fun n => backwardWindow_continuous (cut t n) t

private theorem restrictions_injective (t : ℝ) : Function.Injective (restrictions t) := by
  intro p q hpq
  ext x
  obtain ⟨n, hn⟩ := exists_cut_le t x.1
  exact congrArg (fun z : GreensCDRP.Path (cut t n) t => z ⟨x.1, hn, x.2⟩)
    (congrFun hpq n)

/-- Consistent probability laws on all compact windows determine a unique probability
law on continuous paths over the half-line, as used in `sem-pol.a`. -/
theorem existsUnique_backwardPolymerLaw_of_consistent_windows (t : ℝ)
    (L : ∀ r : ℝ, r < t → GreensCDRP.PathLaw r t)
    (hcons : ∀ (r s : ℝ) (hr : r < t) (hs : s < t) (hrs : r ≤ s),
      Measure.map (GreensCDRP.restrictPath hrs le_rfl) (L r hr).toMeasure =
        (L s hs).toMeasure) :
    ∃! Q : BackwardPolymerLaw t, ∀ (r : ℝ) (hr : r < t),
      backwardPolymerWindowLaw r t Q = L r hr := by
  classical
  obtain ⟨μ, hμprob, hμ⟩ := projective_windows t L hcons
  let : IsProbabilityMeasure μ := hμprob
  have hcompat := projective_windows_compatible t L μ hμ
  let C : Set (∀ n : ℕ, GreensCDRP.Path (cut t n) t) :=
    {p | ∀ n, GreensCDRP.restrictPath (cut_antitone t (Nat.le_succ n)) le_rfl
      (p (n + 1)) = p n}
  have hC : MeasurableSet C := (windowFamily_closed t).measurableSet
  -- The projective law is carried by the measurable compatible-family subtype.
  let ν : Measure (WindowFamily t) := Measure.comap Subtype.val μ
  have hν : Measure.map (Subtype.val : WindowFamily t → _) ν = μ := by
    exact ((MeasurableEmbedding.subtype_coe hC).map_comap μ).trans
      (Measure.restrict_eq_self_of_ae_mem (by
        filter_upwards [hcompat] with p hp
        exact ⟨⟨p, hp⟩, rfl⟩))
  have hνprob : IsProbabilityMeasure ν :=
    (MeasurableEmbedding.subtype_coe hC).isProbabilityMeasure_comap (by
      filter_upwards [hcompat] with p hp
      exact ⟨⟨p, hp⟩, rfl⟩)
  let : IsProbabilityMeasure ν := hνprob
  let Qm : Measure (BackwardPolymerPath t) := Measure.map (glued t) ν
  have hQprob : IsProbabilityMeasure Qm := by dsimp [Qm]; infer_instance
  let Q : BackwardPolymerLaw t := ⟨Qm, hQprob⟩
  -- Gluing pushes the compatible-family law to the half-line; restricting the glued path recovers the original family.
  have hRQ : Measure.map (restrictions t) Qm = μ := by
    rw [show Qm = Measure.map (glued t) ν from rfl,
      Measure.map_map (restrictions_continuous t).measurable (glued_continuous t).measurable]
    have heq : restrictions t ∘ glued t = (Subtype.val : WindowFamily t → _) := by
      funext p n
      exact glued_window t p n
    rw [heq, hν]
  -- Each singleton projective marginal is the corresponding exhaustion law.
  have hQwindow (n : ℕ) : Measure.map (backwardPolymerWindow (cut t n) t) Qm =
      (L (cut t n) (cut_lt t n)).toMeasure := by
    have hm := hμ ({n} : Finset ℕ)
    dsimp only at hm
    have heval : Measurable (fun p : ∀ i : ({n} : Finset ℕ),
        GreensCDRP.Path (cut t i) t => p ⟨n, by simp⟩) := measurable_pi_apply _
    have hm' := congrArg (Measure.map (fun p : ∀ i : ({n} : Finset ℕ),
      GreensCDRP.Path (cut t i) t => p ⟨n, by simp⟩)) hm
    rw [Measure.map_map heval (by fun_prop)] at hm'
    change Measure.map (fun p => p n) μ = _ at hm'
    rw [← hRQ, Measure.map_map (measurable_pi_apply n) (restrictions_continuous t).measurable] at hm'
    change Measure.map (backwardPolymerWindow (cut t n) t) Qm = _ at hm'
    rw [hm']
    rw [Measure.map_map heval (windowCoordinates_measurable t _)]
    exact hcons _ _ (cut_lt t _) (cut_lt t _) (cut_antitone t
      (Finset.le_sup (f := id) (by simp : n ∈ ({n} : Finset ℕ))))
  -- Restrict a sufficiently early exhaustion window to any requested window.
  have hQall (r : ℝ) (hr : r < t) : backwardPolymerWindowLaw r t Q = L r hr := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map]
    obtain ⟨n, hn⟩ := exists_cut_le t r
    rw [← hcons _ _ (cut_lt t n) hr hn, ← hQwindow n]
    rw [Measure.map_map (restriction_continuous hn).measurable
      (backwardWindow_continuous _ _).measurable]
    rfl
  refine ⟨Q, hQall, ?_⟩
  intro Q' hQ'
  -- Finite restrictions are determined by a single containing window.
  have hlim (P : BackwardPolymerLaw t)
      (hP : ∀ r hr, backwardPolymerWindowLaw r t P = L r hr) :
      IsProjectiveLimit (Measure.map (restrictions t) P.toMeasure)
        (fun F : Finset ℕ => Measure.map (windowCoordinates t F)
          (L (cut t (F.sup id)) (cut_lt t _)).toMeasure) := by
    intro F
    rw [Measure.map_map (by fun_prop) (restrictions_continuous t).measurable]
    change Measure.map (F.restrict ∘ restrictions t) P.toMeasure = _
    rw [show F.restrict ∘ restrictions t = windowCoordinates t F ∘
      backwardPolymerWindow (cut t (F.sup id)) t by rfl,
      ← Measure.map_map (windowCoordinates_measurable t F) (backwardWindow_continuous _ _).measurable]
    have h := congrArg ProbabilityMeasure.toMeasure (hP (cut t (F.sup id)) (cut_lt t (F.sup id)))
    simpa only [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map] using congrArg
      (Measure.map (windowCoordinates t F)) h
  have hmap : Measure.map (restrictions t) Q'.toMeasure = Measure.map (restrictions t) Q.toMeasure :=
    (hlim Q' hQ').unique (hlim Q hQall)
  apply ProbabilityMeasure.toMeasure_injective
  -- The gluing map is a measurable left inverse to the compatible restrictions.
  let R : BackwardPolymerPath t → WindowFamily t := fun p =>
    ⟨restrictions t p, fun _ => rfl⟩
  have hR : Measurable R := (restrictions_continuous t).measurable.subtype_mk
  have hleft : glued t ∘ R = id := by
    funext p
    apply restrictions_injective t
    funext n
    exact glued_window t (R p) n
  have hfamily : Measure.map R Q'.toMeasure = Measure.map R Q.toMeasure := by
    apply (MeasurableEmbedding.subtype_coe hC).map_injective
    change Measure.map (Subtype.val : WindowFamily t → ∀ n, GreensCDRP.Path (cut t n) t)
      (Measure.map R Q'.toMeasure) = Measure.map (Subtype.val : WindowFamily t → ∀ n, GreensCDRP.Path (cut t n) t)
      (Measure.map R Q.toMeasure)
    have hv : Measurable (Subtype.val : WindowFamily t → ∀ n, GreensCDRP.Path (cut t n) t) := measurable_subtype_coe
    rw [Measure.map_map hv hR, Measure.map_map hv hR]
    exact hmap
  have h := congrArg (Measure.map (glued t)) hfamily
  rw [Measure.map_map (glued_continuous t).measurable hR,
    Measure.map_map (glued_continuous t).measurable hR, hleft,
    Measure.map_id, Measure.map_id] at h
  exact h

end KPZErgodicity
