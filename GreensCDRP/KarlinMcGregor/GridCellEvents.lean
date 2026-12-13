module

public import GreensCDRP.KarlinMcGregor.GridCellEventsAux
public import GreensCDRP.KarlinMcGregor.CenteredCellOscillation
public import GreensCDRP.Polymer.OneSidedConditioning
import GreensCDRP.Polymer.Provider.M2MExistsUnique
import GreensCDRP.Polymer.Provider.P2PExistsUnique
import GreensCDRP.Polymer.Provider.P2PMarkov
import GreensCDRP.Setting.Provider.ICMMDirac

/-! Conditional multiplication of the short-cell bounds in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- In `prop:KMG`, conditioning on each cell while retaining the grid and all
other cells multiplies the short-cell oscillation bounds. -/
theorem p2p_grid_cell_oscillation
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t β K ε : ℝ) (h : s < t), 0 < K → 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) (τ : Fin (n + 1) → ↥(Icc s t))
        (hτ : StrictMono τ), (∀ i : Fin n, (τ i.succ).1 - (τ i.castSucc).1 < ρ) →
        ∀ (x y : ℝ) (Q : PathLaw s t), IsP2PPolymer (Z ω) β s y t x h Q →
        ∀ A : Set (Fin (n + 1) → ℝ), MeasurableSet A →
          A ⊆ Set.pi Set.univ (fun _ => Icc (-K) K) →
          let E := {X : Path s t | pathGrid τ X ∈ A}
          let G := {X : Path s t | ∀ i : Fin n,
            ∀ p q : ↥(Icc (τ i.castSucc).1 (τ i.succ).1),
              |(PathLaws.centeredPath
                (show (τ i.castSucc).1 < (τ i.succ).1 from hτ Fin.castSucc_lt_succ)
                (restrictPath (τ i.castSucc).2.1 (τ i.succ).2.2 X)) p -
               (PathLaws.centeredPath
                (show (τ i.castSucc).1 < (τ i.succ).1 from hτ Fin.castSucc_lt_succ)
                (restrictPath (τ i.castSucc).2.1 (τ i.succ).2.2 X)) q| < ε}
          (1 / 2 : ℝ≥0∞) ^ n * Q.toMeasure E ≤ Q.toMeasure (E ∩ G) := by
  classical
  -- Put all short-cell and conditioning results on one environment event.
  filter_upwards [p2p_centered_cell_oscillation Ω P W hW Z hZ,
    m2mPolymer_condExp_prefix_ae Ω P W hW Z hZ,
    m2mPolymer_condExp_suffix_ae Ω P W hW Z hZ,
    existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    p2pPolymer_condExp_segment_ae_provider Ω P W hW Z hZ,
    existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ]
    with ω hosc hprefix hsuffix hex hpins hmarkov hmix
  intro s t β K ε h hK hε
  let T := |s| + |t| + 2
  let B := |β| + 2
  have hT : 1 < T := by dsimp [T]; linarith only [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp [B]; linarith only [abs_nonneg β]
  have hβ : β ∈ Icc (-B) B := by
    constructor <;> dsimp [B] <;> linarith only [le_abs_self β, neg_abs_le β]
  have htime (a : ℝ) (ha : a ∈ Icc s t) : a ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;>
      linarith only [ha.1, ha.2, neg_abs_le s, le_abs_self t, abs_nonneg s, abs_nonneg t]
  obtain ⟨ρ, hρ, hshort⟩ := hosc T B K ε hT hB hK hε
  -- A smaller mesh also excludes a cell equal to the whole outer interval.
  refine ⟨min ρ (t - s), lt_min hρ (sub_pos.mpr h), ?_⟩
  intro n τ hτ hmesh x y Q hQ A hA hAK
  dsimp only
  have hp := hpins β s y t x h Q hQ
  have hpinae : ∀ᵐ X ∂Q.toMeasure,
      X ⟨s, le_rfl, h.le⟩ = y ∧ X ⟨t, h.le, le_rfl⟩ = x := by
    have hl : ∀ᵐ X ∂Q.toMeasure, X ⟨s, le_rfl, h.le⟩ = y :=
      (mem_ae_iff_prob_eq_one
        (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr hp.1
    have hr : ∀ᵐ X ∂Q.toMeasure, X ⟨t, h.le, le_rfl⟩ = x :=
      (mem_ae_iff_prob_eq_one
        (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr hp.2
    exact hl.and hr
  -- Two Dirac boundaries identify the mixture used by the one-sided cut laws.
  have hdirac (w : ℝ) : Measure.dirac w ∈ icm := by
    refine ⟨Measure.dirac_ne_zero, ?_⟩
    intro a _
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  have hasM (a b v w : ℝ) (hab : a < b) (R : PathLaw a b)
      (hR : IsP2PPolymer (Z ω) β a v b w hab R) :
      ∃ H, IsM2MPolymer (Z ω) β a b hab (Measure.dirac v) (Measure.dirac w) H R := by
    choose H hH using fun v w => (hex a v b w β hab).exists
    have hPair : (Measure.dirac v, Measure.dirac w) ∈ icmm 4 :=
      (Provider.dirac_endpoints_mem_icmm v w (Measure.dirac w) (Measure.dirac v)
        (hdirac w) (hdirac v) 4).2
    obtain ⟨M, hM, -⟩ := hmix β a b hab (Measure.dirac v) (Measure.dirac w) hPair H hH
    have heq : M = R := (eq_p2p_of_isM2MPolymer_dirac hM).trans
      ((hex a v b w β hab).unique (hH v w) hR)
    exact ⟨H, heq ▸ hM⟩
  -- Integrating an indicator expresses the short-cell bound in real form.
  have hhalf (a b : ℝ) (hab : a < b) (ha : a ∈ Icc s t) (hb : b ∈ Icc s t)
      (hmesh : b - a < ρ) (v w : ℝ) (hv : v ∈ Icc (-K) K) (hw : w ∈ Icc (-K) K)
      (R : PathLaw a b) (hR : IsP2PPolymer (Z ω) β a v b w hab R) :
      (1 / 2 : ℝ) ≤ pathExpectation R ((centeredCellEvent hab ε).indicator (fun _ => (1 : ℝ))) :=
    half_le_pathExpectation_indicator R _ (measurableSet_centeredCellEvent hab ε)
      (hshort β a b w v hab hβ (htime a ha) (htime b hb) hw hv hmesh R hR) |>.2
  have hone (a b : ℝ) (hsa : s ≤ a) (hbt : b ≤ t) (hab : a < b)
      (hmsh : b - a < min ρ (t - s)) (E : Set (Path s t))
      (hE : ∀ m : MeasurableSpace (Path s t),
        (∀ r : ↥(Icc s t), (r.1 ≤ a ∧ s < a) ∨ (b ≤ r.1 ∧ b < t) →
          @Measurable _ _ m inferInstance (fun X : Path s t => X r)) →
        @MeasurableSet _ m E)
      (hEK : ∀ᵐ X ∂Q.toMeasure, X ∈ E →
        X ⟨a, hsa, (hab.le.trans hbt)⟩ ∈ Icc (-K) K ∧
        X ⟨b, hsa.trans hab.le, hbt⟩ ∈ Icc (-K) K) :
      (1 / 2 : ℝ≥0∞) * Q.toMeasure E ≤
        Q.toMeasure (E ∩ (restrictPath hsa hbt ⁻¹' centeredCellEvent hab ε)) := by
    let ambient : MeasurableSpace (Path s t) := inferInstance
    let F : Path a b → ℝ := (centeredCellEvent hab ε).indicator (fun _ => 1)
    have hFm : Measurable F := measurable_const.indicator (measurableSet_centeredCellEvent hab ε)
    have hFb : ∃ C : ℝ, ∀ X, |F X| ≤ C := by
      refine ⟨1, fun X => ?_⟩
      by_cases hX : X ∈ centeredCellEvent hab ε <;>
        simp only [F, Set.indicator_apply, hX, ite_true, ite_false] <;> norm_num
    have hG : MeasurableSet (restrictPath hsa hbt ⁻¹' centeredCellEvent hab ε) :=
      (measurableSet_centeredCellEvent hab ε).preimage (measurable_restrictPath hsa hbt)
    have hbound := hhalf a b hab ⟨hsa, hab.le.trans hbt⟩ ⟨hsa.trans hab.le, hbt⟩
      (hmsh.trans_le (min_le_left _ _))
    have hnotfull : ¬ (s = a ∧ b = t) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge (min_le_right _ _)) hmsh
    by_cases hleft : s = a
    · subst a
      -- At the initial cell, C8 conditions on the future at the right cut.
      have hbt' : b < t := lt_of_le_of_ne hbt (fun hright => hnotfull ⟨rfl, hright⟩)
      choose R hR using fun w => (hex s y b w β hab).exists
      let r : ↥(Icc s t) := ⟨b, hab.le, hbt⟩
      let m := ⨆ v : {v : ↥(Icc s t) // r ≤ v},
        (borel ℝ).comap (fun X : Path s t => X v.1)
      let : MeasurableSpace (Path s t) := ambient
      have hm : m ≤ ambient :=
        iSup_le fun _ => (ContinuousMap.measurable_eval _).comap_le
      have hEm : @MeasurableSet _ m E := hE m (by
        intro v hv
        rcases hv with ⟨_, hbad⟩ | ⟨hv, _⟩
        · exact False.elim ((lt_irrefl s) hbad)
        · exact Measurable.of_comap_le (le_iSup
            (fun q : {v : ↥(Icc s t) // r ≤ v} =>
              (borel ℝ).comap (fun X : Path s t => X q.1)) ⟨v, hv⟩))
      have hc := hprefix β s b t hab hbt' ⟨Measure.dirac y, hdirac y⟩
        ⟨Measure.dirac x, hdirac x⟩ Q (hasM s t y x h Q hQ) R
        (fun w => hasM s b y w hab (R w) (hR w)) F hFm hFb
      have hc' : condExp m Q.toMeasure
          ((restrictPath le_rfl hbt ⁻¹' centeredCellEvent hab ε).indicator (fun _ => (1 : ℝ)))
          =ᵐ[Q.toMeasure] (fun X => pathExpectation (R (X r)) F) := by
        exact hc.2.2.2.2
      apply half_mul_measure_le_inter_of_condExp Q m hm E _ hEm hG _ hc'
      filter_upwards [hpinae, hEK] with X hpin hEX
      intro hXE
      obtain ⟨hv, hw⟩ := hEX hXE
      rw [hpin.1] at hv
      exact hbound y (X r) hv hw (R (X r)) (hR (X r))
    · have hsa' : s < a := lt_of_le_of_ne hsa hleft
      by_cases hright : b = t
      · subst b
        -- At the terminal cell, C8 conditions on the past at the left cut.
        choose R hR using fun v => (hex a v t x β hab).exists
        let r : ↥(Icc s t) := ⟨a, hsa, hab.le⟩
        let m := ⨆ v : {v : ↥(Icc s t) // v ≤ r},
          (borel ℝ).comap (fun X : Path s t => X v.1)
        let : MeasurableSpace (Path s t) := ambient
        have hm : m ≤ ambient :=
          iSup_le fun _ => (ContinuousMap.measurable_eval _).comap_le
        have hEm : @MeasurableSet _ m E := hE m (by
          intro v hv
          rcases hv with ⟨hv, _⟩ | ⟨_, hbad⟩
          · exact Measurable.of_comap_le (le_iSup
              (fun q : {v : ↥(Icc s t) // v ≤ r} =>
                (borel ℝ).comap (fun X : Path s t => X q.1)) ⟨v, hv⟩)
          · exact False.elim ((lt_irrefl t) hbad))
        have hc := hsuffix β s a t hsa' hab ⟨Measure.dirac y, hdirac y⟩
          ⟨Measure.dirac x, hdirac x⟩ Q (hasM s t y x h Q hQ) R
          (fun v => hasM a t v x hab (R v) (hR v)) F hFm hFb
        have hc' : condExp m Q.toMeasure
            ((restrictPath hsa le_rfl ⁻¹' centeredCellEvent hab ε).indicator (fun _ => (1 : ℝ)))
            =ᵐ[Q.toMeasure] (fun X => pathExpectation (R (X r)) F) := by
          exact hc.2.2.2.2
        apply half_mul_measure_le_inter_of_condExp Q m hm E _ hEm hG _ hc'
        filter_upwards [hpinae, hEK] with X hpin hEX
        intro hXE
        obtain ⟨hv, hw⟩ := hEX hXE
        rw [hpin.2] at hw
        exact hbound (X r) x hv hw (R (X r)) (hR (X r))
      · have hbt' : b < t := lt_of_le_of_ne hbt hright
        -- On an interior cell, condition on the two closed outside intervals.
        choose R hR using fun v w => (hex a v b w β hab).exists
        let m := outsidePathSigma hsa' hab hbt'
        let : MeasurableSpace (Path s t) := ambient
        have hm := outsidePathSigma_le hsa' hab hbt'
        have hEm : @MeasurableSet _ m E := hE m (by
          intro r hr
          exact measurable_outsidePathSigma_eval hsa' hab hbt' r
            (hr.elim (fun hr => Or.inl hr.1) (fun hr => Or.inr hr.1)))
        have hc := hmarkov β s y a b t x hsa' hab hbt' Q hQ R hR F hFm hFb
        have hc' : condExp m Q.toMeasure
            ((restrictPath hsa hbt ⁻¹' centeredCellEvent hab ε).indicator (fun _ => (1 : ℝ)))
            =ᵐ[Q.toMeasure] (fun X => pathExpectation
              (R (X ⟨a, hsa, hab.le.trans hbt⟩) (X ⟨b, hsa.trans hab.le, hbt⟩)) F) := by
          exact hc.2.2.2.2
        apply half_mul_measure_le_inter_of_condExp Q m hm E _ hEm hG _ hc'
        filter_upwards [hEK] with X hEX
        intro hXE
        obtain ⟨hv, hw⟩ := hEX hXE
        exact hbound _ _ hv hw _ (hR _ _)
  -- Keep the grid and all already selected cells as the outside event.
  let E := {X : Path s t | pinnedPathGrid τ y x X ∈ A}
  let C : Fin n → Set (Path s t) := fun i =>
    restrictPath (τ i.castSucc).2.1 (τ i.succ).2.2 ⁻¹'
      centeredCellEvent (show (τ i.castSucc).1 < (τ i.succ).1 from
        hτ Fin.castSucc_lt_succ) ε
  have hprod : (1 / 2 : ℝ≥0∞) ^ n * Q.toMeasure E ≤
      Q.toMeasure (E ∩ {X | ∀ i, X ∈ C i}) := by
    apply pow_half_mul_measure_le_cells
    intro i S hi
    apply hone (τ i.castSucc).1 (τ i.succ).1 (τ i.castSucc).2.1 (τ i.succ).2.2
      (hτ Fin.castSucc_lt_succ) (hmesh i)
    · intro m heval
      exact measurableSet_grid_other_cells τ hτ i y x m heval A hA S hi
    · filter_upwards [hpinae] with X hpin
      intro hXE
      have heq := pinnedPathGrid_eq h τ y x X hpin.1 hpin.2
      have hgrid : pathGrid τ X ∈ A := by rw [← heq]; exact hXE.1
      exact ⟨hAK hgrid i.castSucc (mem_univ _), hAK hgrid i.succ (mem_univ _)⟩
  -- Restore the original grid event using the two pins, without changing its mass.
  have hEeq : E =ᵐ[Q.toMeasure] {X : Path s t | pathGrid τ X ∈ A} := by
    filter_upwards [hpinae] with X hpin
    change (pinnedPathGrid τ y x X ∈ A) = (pathGrid τ X ∈ A)
    rw [pinnedPathGrid_eq h τ y x X hpin.1 hpin.2]
  have hEGeq : (E ∩ {X | ∀ i, X ∈ C i}) =ᵐ[Q.toMeasure]
      ({X : Path s t | pathGrid τ X ∈ A} ∩ {X | ∀ i, X ∈ C i}) := by
    filter_upwards [hEeq] with X hX
    exact congrArg (fun p => p ∧ ∀ i, X ∈ C i) hX
  rw [measure_congr hEeq, measure_congr hEGeq] at hprod
  exact hprod

end GreensCDRP

end
