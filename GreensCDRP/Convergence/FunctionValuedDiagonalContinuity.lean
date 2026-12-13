module

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.TerminalMeasureEvolution
public import Mathlib.Topology.Constructions
import GreensCDRP.Convergence.InitialDataContinuity
import GreensCDRP.Convergence.LocallyUniformOutput
import GreensCDRP.Topology.Provider.CICMTopologyMetric
import GreensCDRP.Topology.Provider.CICMTopologyPolish
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.Topology.CICM.Analysis
import GreensCDRP.Topology.CICM.Coordinates
import Mathlib.Tactic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Function-valued joint continuity at the time diagonal

For arXiv:2208.11255v3, `thm:jcont`(iii), lines 1562–1567. The measure coordinates
come from (i), the strict-gap function coordinates from (ii), and the compact-uniform
initial limit from `prop:IC`(vi). The internal assembly lemma takes those three inputs.
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped ENNReal

private abbrev ClosedTimes := {q : ℝ × ℝ // q.1 ≤ q.2}
private abbrev StrictTimes := {q : ℝ × ℝ // q.1 < q.2}
private abbrev ClosedData := ℝ × ↥cicm × ClosedTimes
private abbrev StrictData := ℝ × ↥cicm × StrictTimes
private noncomputable abbrev closedTopology : TopologicalSpace ClosedData :=
  @instTopologicalSpaceProd ℝ (↥cicm × ClosedTimes) inferInstance
    (@instTopologicalSpaceProd ↥cicm ClosedTimes cicmTopology inferInstance)
private noncomputable abbrev strictTopology : TopologicalSpace StrictData :=
  @instTopologicalSpaceProd ℝ (↥cicm × StrictTimes) inferInstance
    (@instTopologicalSpaceProd ↥cicm StrictTimes cicmTopology inferInstance)

/-- The density of a finite readout recovers its extended nonnegative value. -/
private theorem withDensity_eq_of_finite_readout {k : ℝ → ℝ≥0∞} {g : ↥cicm}
    (hk : ∀ x, k x < ∞) (hg : g.1 = fun x => (k x).toReal) :
    volume.withDensity (fun x => ENNReal.ofReal (g.1 x)) = volume.withDensity k := by
  congr 1
  funext x
  rw [hg, ENNReal.ofReal_toReal (hk x).ne]

/-- At the diagonal, use the initial profile at equal-time indices and the uniform
initial-limit estimate at positive-gap indices. -/
private theorem tendsto_locallyUniform_at_diagonal
    {fn gn : ℕ → ↥cicm} {f : ↥cicm} {βn sn tn : ℕ → ℝ} {β t : ℝ}
    (hf : Tendsto fn atTop (@nhds _ cicmTopology f))
    (hβ : Tendsto βn atTop (𝓝 β)) (hs : Tendsto sn atTop (𝓝 t))
    (ht : Tendsto tn atTop (𝓝 t))
    (hEqual : ∀ n, ¬ sn n < tn n → gn n = fn n)
    (hLimit : ∀ B K T : ℝ, 0 < B → 0 < K → 0 < T →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ n : ℕ, sn n < tn n → cicmDistance f (fn n) < δ →
          sn n ∈ Icc (-T) T → tn n ∈ Icc (-T) T → tn n - sn n < δ →
          ∀ x ∈ Icc (-K) K, βn n ∈ Icc (-B) B → |(gn n).1 x - f.1 x| < ε)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => (gn n).1) f.1 atTop K := by
  obtain ⟨m, hm⟩ := exists_nat_subset_Icc_succ hK
  let R : ℝ := m + 1
  let B := |β| + 1
  let T := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hβB : Icc (-B) B ∈ 𝓝 β :=
    Icc_mem_nhds (by dsimp [B]; linarith [neg_abs_le β]) (by dsimp [B]; linarith [le_abs_self β])
  have htT : Icc (-T) T ∈ 𝓝 t :=
    Icc_mem_nhds (by dsimp [T]; linarith [neg_abs_le t]) (by dsimp [T]; linarith [le_abs_self t])
  obtain ⟨M, hM, hMTop⟩ := GreensCDRP.Provider.cicm_distance_metrizes.2
  have hfDist : Tendsto (fun n => cicmDistance f (fn n)) atTop (𝓝 0) := by
    have hfM : Tendsto fn atTop (@nhds _ M.toUniformSpace.toTopologicalSpace f) := hMTop.symm ▸ hf
    let _ : MetricSpace ↥cicm := M
    let _ : TopologicalSpace ↥cicm := M.toUniformSpace.toTopologicalSpace
    have hDist : Tendsto (fun n => dist f (fn n)) atTop (𝓝 (dist f f)) :=
      (tendsto_const_nhds (x := f)).dist hfM
    simpa only [dist_self, hM] using hDist
  let _ : TopologicalSpace ↥cicm := cicmTopology
  let value (g : ↥cicm) : C(ℝ, ℝ) := ⟨g.1, g.2.1⟩
  have hv : Continuous value :=
    continuous_iff_le_induced.mpr cicmTopology_le_induced_val
  have hfUniform := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hv.continuousAt.tendsto.comp hf) K hK
  have hGap : Tendsto (fun n => tn n - sn n) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub hs
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hEstimate⟩ := hLimit B R T hB hR hT ε hε
  filter_upwards [hβ.eventually hβB, hs.eventually htT, ht.eventually htT,
    hfDist.eventually (gt_mem_nhds hδ), hGap.eventually (gt_mem_nhds hδ),
    Metric.tendstoUniformlyOn_iff.mp hfUniform ε hε] with n hnβ hns hnt hnd hng hnf
  intro x hx
  by_cases hlt : sn n < tn n
  · rw [dist_comm, Real.dist_eq]
    exact hEstimate n hlt hnd hns hnt hng x (hm hx) hnβ
  · rw [hEqual n hlt]
    exact hnf x hx

/-- Glue a strict-time function witness to its input at the diagonal. The continuous
measure witness supplies the Gaussian integrals of the resulting function witness. -/
private theorem continuous_cicm_of_diagonal_tests
    {F : ClosedData → ↥cicm} {V : StrictData → ↥cicm}
    (hV : Continuous[strictTopology, cicmTopology] V)
    (hStrict : ∀ q : ClosedData, ∀ h : q.2.2.1.1 < q.2.2.1.2,
      F q = V (q.1, q.2.1, ⟨q.2.2.1, h⟩))
    (hEqual : ∀ q : ClosedData, ¬ q.2.2.1.1 < q.2.2.1.2 → F q = q.2.1)
    (hLimit : ∀ B K T : ℝ, 0 < B → 0 < K → 0 < T → ∀ f : ↥cicm,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ q : ClosedData, q.2.2.1.1 < q.2.2.1.2 → cicmDistance f q.2.1 < δ →
          q.2.2.1.1 ∈ Icc (-T) T → q.2.2.1.2 ∈ Icc (-T) T →
          q.2.2.1.2 - q.2.2.1.1 < δ →
          ∀ x ∈ Icc (-K) K, q.1 ∈ Icc (-B) B → |(F q).1 x - f.1 x| < ε)
    (hGaussian : ∀ a : ℝ, 0 < a →
      Continuous[closedTopology, inferInstance]
        (fun q : ClosedData => ∫ x, Real.exp (-(a * x ^ 2)) * (F q).1 x)) :
    Continuous[closedTopology, cicmTopology] F := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  let _ : PolishSpace ↥cicm := GreensCDRP.Provider.cicm_topology_polish.2
  let s (q : ClosedData) := q.2.2.1.1
  let t (q : ClosedData) := q.2.2.1.2
  have hpair : Continuous (fun q : ClosedData => q.2.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hs : Continuous s := continuous_fst.comp hpair
  have ht : Continuous t := continuous_snd.comp hpair
  let U := {q : ClosedData | s q < t q}
  have hU : IsOpen U := isOpen_lt hs ht
  let toStrict (q : U) : StrictData := (q.1.1, q.1.2.1, ⟨q.1.2.2.1, q.2⟩)
  have htoStrict : Continuous toStrict := by
    have hβ : Continuous (fun q : ClosedData => q.1) := continuous_fst
    have hf : Continuous (fun q : ClosedData => q.2.1) := continuous_fst.comp continuous_snd
    exact (hβ.comp continuous_subtype_val).prodMk
      ((hf.comp continuous_subtype_val).prodMk
        ((hpair.comp continuous_subtype_val).subtype_mk fun q => q.2))
  have hFU : ContinuousOn F U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : U.domRestrict F = V ∘ toStrict := funext fun q => hStrict q.1 q.2
    rw [heq]
    exact hV.comp htoStrict
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q ∈ U
  · exact (hFU q hq).continuousAt (hU.mem_nhds hq)
  · have heq : s q = t q := le_antisymm q.2.2.2 (le_of_not_gt hq)
    have hFq : F q = q.2.1 := hEqual q hq
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro qn hqn
    apply tendsto_cicm_of_locallyUniform_and_gaussian
    · rw [hFq]
      have hf : Tendsto (fun n => (qn n).2.1) atTop (𝓝 q.2.1) :=
        (continuous_fst.comp continuous_snd :
          Continuous (fun q : ClosedData => q.2.1)).continuousAt.tendsto.comp hqn
      have hβ : Tendsto (fun n => (qn n).1) atTop (𝓝 q.1) :=
        (continuous_fst : Continuous (fun q : ClosedData => q.1)).continuousAt.tendsto.comp hqn
      have hsn : Tendsto (s ∘ qn) atTop (𝓝 (t q)) := heq ▸ hs.continuousAt.tendsto.comp hqn
      have htn : Tendsto (t ∘ qn) atTop (𝓝 (t q)) := ht.continuousAt.tendsto.comp hqn
      apply tendsto_locallyUniform_at_diagonal hf hβ hsn htn (fun n => hEqual (qn n))
      intro B K T hB hK hT ε hε
      obtain ⟨δ, hδ, hEstimate⟩ := hLimit B K T hB hK hT q.2.1 ε hε
      exact ⟨δ, hδ, fun n => hEstimate (qn n)⟩
    · intro a ha
      exact (hGaussian a ha).continuousAt.tendsto.comp hqn

/-- The test against the evolved density measure is the Gaussian CICM coordinate. -/
private theorem continuous_gaussian_of_continuous_measure
    {F : ClosedData → ↥cicm} {M : ClosedData → ↥icm}
    (hM : Continuous[closedTopology, TopologicalSpace.induced
      (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology] M)
    (hDensity : ∀ q, (M q).1 = volume.withDensity (fun x => ENNReal.ofReal ((F q).1 x)))
    (a : ℝ) (ha : 0 < a) :
    Continuous[closedTopology, inferInstance]
      (fun q : ClosedData => ∫ x, Real.exp (-(a * x ^ 2)) * (F q).1 x) := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  apply continuous_iff_continuousAt.mpr
  intro q
  let _ : TopologicalSpace ↥icm := TopologicalSpace.induced
    (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology
  have ht := (tendsto_icm_subspace_iff.mp (hM.continuousAt (x := q)).tendsto).2 a ha
  have hIntegral (p : ClosedData) :
      (∫ x, Real.exp (-(a * x ^ 2)) ∂(M p).1) =
        ∫ x, Real.exp (-(a * x ^ 2)) * (F p).1 x := by
    rw [hDensity p]
    exact integral_withDensity_ofReal (F p).2.1 (fun x => ((F p).2.2.1 x).le) _
  simp_rw [hIntegral] at ht
  exact ht

/-- Internal assembly of the exact function clause from both measure clauses and IC(vi). -/
theorem cicm_joint_continuity_of_measure_clauses (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) :
    let tM : TopologicalSpace ↥icm := (TopologicalSpace.induced
      (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology);
        (∀ (μ : ↥icm) (s t x β : ℝ) (h : s < t),
          0 < superposition z β s t x h μ.1 ∧
          superposition z β s t x h μ.1 < ∞ ∧
          0 < terminalSuperposition z β s t x h μ.1 ∧
          terminalSuperposition z β s t x h μ.1 < ∞) →
        (∃ F G : (ℝ × ↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥icm,
          (∀ q, (F q).1 = initialMeasureEvolution z q.1 q.2.1.1 q.2.2 ∧
            (G q).1 = terminalMeasureEvolution z q.1 q.2.1.1 q.2.2) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 ≤ q.2}) tM
            inferInstance)) tM F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 ≤ q.2}) tM
            inferInstance)) tM G) →
        (∃ F G : (ℝ × ↥icm × ({q : ℝ × ℝ // q.1 < q.2})) → ↥cicm,
          (∀ q, (F q).1 =
              (fun x => (superposition z q.1 q.2.2.1.1 q.2.2.1.2 x
                q.2.2.2 q.2.1.1).toReal) ∧
            (G q).1 =
              (fun y => (terminalSuperposition z q.1 q.2.2.1.1 q.2.2.1.2 y
                q.2.2.2 q.2.1.1).toReal)) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 < q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 < q.2}) tM
            inferInstance)) cicmTopology F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 < q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 < q.2}) tM
            inferInstance)) cicmTopology G) →
        (∀ B K T : ℝ, 0 < B → 0 < K → 0 < T → ∀ f : ↥cicm,
          ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ (g : ↥cicm) (s t x β : ℝ) (h : s < t),
              cicmDistance f g < δ → s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
              t - s < δ → x ∈ Set.Icc (-K) K → β ∈ Set.Icc (-B) B →
              |(terminalSuperposition z β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε ∧
              |(superposition z β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε) →
        (∃ F G : (ℝ × ↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥cicm,
          (∀ (β : ℝ) (f : ↥cicm) (s t : ℝ) (h : s < t),
            (F (β, f, ⟨(s, t), h.le⟩)).1 =
                (fun x => (superposition z β s t x h
                  (volume.withDensity (fun y => ENNReal.ofReal (f.1 y)))).toReal) ∧
              (G (β, f, ⟨(s, t), h.le⟩)).1 =
                (fun y => (terminalSuperposition z β s t y h
                  (volume.withDensity (fun x => ENNReal.ofReal (f.1 x)))).toReal)) ∧
          (∀ (β : ℝ) (f : ↥cicm) (t : ℝ),
            (F (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1 ∧
              (G (β, f, ⟨(t, t), le_refl t⟩)).1 = f.1) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥cicm ({q : ℝ × ℝ // q.1 ≤ q.2}) cicmTopology
            inferInstance)) cicmTopology F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥cicm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥cicm ({q : ℝ × ℝ // q.1 ≤ q.2}) cicmTopology
            inferInstance)) cicmTopology G) := by
  intro tM hPositive hMeasure hStrictMeasure hInitial
  let _ : TopologicalSpace ↥icm := tM
  let _ : TopologicalSpace ↥cicm := cicmTopology
  obtain ⟨M, N, hMeasureEq, hM, hN⟩ := hMeasure
  obtain ⟨S, T, hStrictEq, hS, hT⟩ := hStrictMeasure
  let toMeasure (f : ↥cicm) : ↥icm :=
    ⟨volume.withDensity (fun x => ENNReal.ofReal (f.1 x)), withDensity_cicm_mem_icm f⟩
  have hToMeasure : Continuous toMeasure := continuous_withDensity_cicm
  let closedInput (q : ClosedData) : ℝ × ↥icm × ClosedTimes :=
    (q.1, toMeasure q.2.1, q.2.2)
  let strictInput (q : StrictData) : ℝ × ↥icm × StrictTimes :=
    (q.1, toMeasure q.2.1, q.2.2)
  have hClosedInput : Continuous closedInput :=
    continuous_fst.prodMk ((hToMeasure.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have hStrictInput : Continuous strictInput :=
    continuous_fst.prodMk ((hToMeasure.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  let F (q : ClosedData) : ↥cicm :=
    if h : q.2.2.1.1 < q.2.2.1.2 then S (strictInput (q.1, q.2.1, ⟨q.2.2.1, h⟩))
    else q.2.1
  let G (q : ClosedData) : ↥cicm :=
    if h : q.2.2.1.1 < q.2.2.1.2 then T (strictInput (q.1, q.2.1, ⟨q.2.2.1, h⟩))
    else q.2.1
  have hFStrict (q : ClosedData) (h : q.2.2.1.1 < q.2.2.1.2) :
      F q = S (strictInput (q.1, q.2.1, ⟨q.2.2.1, h⟩)) := dite_eq_left h
  have hGStrict (q : ClosedData) (h : q.2.2.1.1 < q.2.2.1.2) :
      G q = T (strictInput (q.1, q.2.1, ⟨q.2.2.1, h⟩)) := dite_eq_left h
  have hFEqual (q : ClosedData) (h : ¬ q.2.2.1.1 < q.2.2.1.2) : F q = q.2.1 :=
    dite_eq_right h
  have hGEqual (q : ClosedData) (h : ¬ q.2.2.1.1 < q.2.2.1.2) : G q = q.2.1 :=
    dite_eq_right h
  have hFRead (q : ClosedData) (h : q.2.2.1.1 < q.2.2.1.2) :
      (F q).1 = fun x => (superposition z q.1 q.2.2.1.1 q.2.2.1.2 x h (toMeasure q.2.1).1).toReal := by
    rw [hFStrict q h]
    exact (hStrictEq (strictInput (q.1, q.2.1, ⟨q.2.2.1, h⟩))).1
  have hGRead (q : ClosedData) (h : q.2.2.1.1 < q.2.2.1.2) :
      (G q).1 = fun x =>
        (terminalSuperposition z q.1 q.2.2.1.1 q.2.2.1.2 x h (toMeasure q.2.1).1).toReal := by
    rw [hGStrict q h]
    exact (hStrictEq (strictInput (q.1, q.2.1, ⟨q.2.2.1, h⟩))).2
  have hFDensity (q : ClosedData) :
      (M (closedInput q)).1 = volume.withDensity (fun x => ENNReal.ofReal ((F q).1 x)) := by
    rw [(hMeasureEq (closedInput q)).1]
    change initialMeasureEvolution z q.1 (toMeasure q.2.1).1 q.2.2 = _
    by_cases h : q.2.2.1.1 < q.2.2.1.2
    · rw [initialMeasureEvolution, dite_eq_left h]
      exact (withDensity_eq_of_finite_readout
        (fun x => (hPositive (toMeasure q.2.1) _ _ x q.1 h).2.1) (hFRead q h)).symm
    · rw [initialMeasureEvolution, dite_eq_right h, hFEqual q h]
  have hGDensity (q : ClosedData) :
      (N (closedInput q)).1 = volume.withDensity (fun x => ENNReal.ofReal ((G q).1 x)) := by
    rw [(hMeasureEq (closedInput q)).2]
    change terminalMeasureEvolution z q.1 (toMeasure q.2.1).1 q.2.2 = _
    by_cases h : q.2.2.1.1 < q.2.2.1.2
    · rw [terminalMeasureEvolution, dite_eq_left h]
      exact (withDensity_eq_of_finite_readout
        (fun x => (hPositive (toMeasure q.2.1) _ _ x q.1 h).2.2.2) (hGRead q h)).symm
    · rw [terminalMeasureEvolution, dite_eq_right h, hGEqual q h]
  refine ⟨F, G, ?_, ?_, ?_, ?_⟩
  · intro β f s t h
    exact ⟨hFRead (β, f, ⟨(s, t), h.le⟩) h, hGRead (β, f, ⟨(s, t), h.le⟩) h⟩
  · intro β f t
    exact ⟨congrArg Subtype.val (hFEqual (β, f, ⟨(t, t), le_rfl⟩) (lt_irrefl t)),
      congrArg Subtype.val (hGEqual (β, f, ⟨(t, t), le_rfl⟩) (lt_irrefl t))⟩
  · refine continuous_cicm_of_diagonal_tests (hS.comp hStrictInput) hFStrict hFEqual ?_
      (continuous_gaussian_of_continuous_measure (hM.comp hClosedInput) hFDensity)
    intro B K T hB hK hT f ε hε
    obtain ⟨δ, hδ, hLimit⟩ := hInitial B K T hB hK hT f ε hε
    refine ⟨δ, hδ, fun q hq hdist hs ht hgap x hx hβ => ?_⟩
    rw [hFRead q hq]
    exact (hLimit q.2.1 _ _ x q.1 hq hdist hs ht hgap hx hβ).2
  · refine continuous_cicm_of_diagonal_tests (hT.comp hStrictInput) hGStrict hGEqual ?_
      (continuous_gaussian_of_continuous_measure (hN.comp hClosedInput) hGDensity)
    intro B K T hB hK hT f ε hε
    obtain ⟨δ, hδ, hLimit⟩ := hInitial B K T hB hK hT f ε hε
    refine ⟨δ, hδ, fun q hq hdist hs ht hgap x hx hβ => ?_⟩
    rw [hGRead q hq]
    exact (hLimit q.2.1 _ _ x q.1 hq hdist hs ht hgap hx hβ).1

end GreensCDRP

end
