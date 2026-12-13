module

public import GreensCDRP.KarlinMcGregor.ForwardIdentityAux
public import GreensCDRP.KarlinMcGregor.BoundaryDomains
public import GreensCDRP.KarlinMcGregor.TransitionMarginals
public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.HasFinitePositiveBackwardBoundaryValues
public import GreensCDRP.Frozen.Assumptions.WeylChamber
public import GreensCDRP.Frozen.KMG.IsCoordinatewiseOrdered
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Polymer.OneSidedConditioning
public import GreensCDRP.Polymer.Provider.P2PExistsUnique
public import GreensCDRP.Polymer.Provider.M2MDiracEndpoints
public import GreensCDRP.Polymer.Provider.M2MBoundaryContinuity
public import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.Polymer.Provider.M2MExistsUnique

/-! The forward no-collision identity in `prop:KMG`(i). -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal Topology

universe u

/-- In `prop:KMG`(i), the probability of prescribed coordinates at `r` and no
collision on `[s,r]` equals the determinant integral, by `eq:KMGmgsig` and
`eq:KMGmg1`–`eq:KMGmg2`. -/
theorem kmg_forward_identity_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n → ∀ (s t : ℝ), s < t →
      ∀ (r : ℝ) (hr : r ∈ Ioo s t) (β : ℝ) (B : Fin n → Set ℝ),
      MeasurableSet (Set.pi univ B) → IsCoordinatewiseOrdered B →
      ∀ (ζ : ↥icm) (y : Fin n → ℝ), y ∈ weylChamber n →
      ∃ hd : HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hr.1 hr.2 ζ,
        IntegrableOn
          (kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hd y)
          (Set.pi univ B) ∧
        ∀ Q : Fin n → PathLaw s t,
          (∀ i, ∃ R, IsM2MPolymer (Z ω) β s t (hr.1.trans hr.2)
            (Measure.dirac (y i)) ζ.1 R (Q i)) →
          ((kmgIndependentLaw Q)
            (kmgForwardNoncollisionEvent ⟨r, hr.1.le, hr.2.le⟩ B)).toReal =
            ∫ w in Set.pi univ B,
              kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hd y w := by
  classical
  filter_upwards [kmg_domains_ae Ω P W hW Z hZ,
    kmg_forward_marginal Ω P W hW Z hZ,
    existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ,
    existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    m2mPolymer_dirac_endpoints_ae_provider Ω P W hW Z hZ,
    continuous_m2mPolymer_integral_eval_boundary_ae_provider Ω P W hW Z hZ,
    m2mPolymer_condExp_suffix_ae Ω P W hW Z hZ] with ω hdom hmarg hmix hp2p hpins hcont hcut
  -- Choose characterized laws only after intersecting the parameter-uniform events.
  have hex (β a b : ℝ) (hab : a < b) (μ ζ : Measure ℝ)
      (hpair : (μ, ζ) ∈ icmm 4) :
      ∃ M : PathLaw a b, ∃ H, IsM2MPolymer (Z ω) β a b hab μ ζ H M := by
    choose H hH using fun y x => (hp2p a y b x β hab).exists
    obtain ⟨M, hM, _⟩ := hmix β a b hab μ ζ hpair H hH
    exact ⟨M, H, hM⟩
  have hpin (β a b : ℝ) (hab : a < b) (ζ : ↥icm) (y : ℝ)
      (Q : PathLaw a b)
      (hQ : ∃ H, IsM2MPolymer (Z ω) β a b hab (Measure.dirac y) ζ.1 H Q) :
      ∀ᵐ X ∂Q.toMeasure, X ⟨a, le_rfl, hab.le⟩ = y := by
    obtain ⟨R, hR⟩ := hex β a b hab ζ.1 (Measure.dirac 0)
      (Provider.dirac_endpoints_mem_icmm 0 0 ζ.1 ζ.1 ζ.2 ζ.2 4).1
    exact (mem_ae_iff_prob_eq_one
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mpr
      (hpins β a b 0 y hab ζ ζ Q R hQ hR).1
  intro n _hn s t _hst r hr β B hB horder ζ y hy
  let hd := (hdom β s r t hr.1 hr.2 ζ ζ).1
  let D := {p : ℝ × ℝ × ℝ // p.2.1 ≤ r ∧ p.2.1 < t}
  choose R hR using fun p : D => hex p.1.1 p.1.2.1 t p.2.2
    (Measure.dirac p.1.2.2) ζ.1
    (Provider.dirac_endpoints_mem_icmm p.1.2.2 0 ζ.1 ζ.1 ζ.2 ζ.2 4).2
  let d (u : Icc s r) (x : ℝ) : D :=
    ⟨(β, u.1, x), u.2.2, u.2.2.trans_lt hr.2⟩
  let k := fun i => kmgForwardKernel (Z ω) β s r t hr.1 hr.2 ζ hd (y i)
  have hformula (Q : Fin n → PathLaw s t)
      (hQ : ∀ i, ∃ H, IsM2MPolymer (Z ω) β s t (hr.1.trans hr.2)
        (Measure.dirac (y i)) ζ.1 H (Q i)) :
      IntegrableOn (kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hd y)
        (univ.pi B) ∧
      ((kmgIndependentLaw Q) (kmgForwardNoncollisionEvent ⟨r, hr.1.le, hr.2.le⟩ B)).toReal =
        ∫ w in univ.pi B, kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hd y w := by
    let p := restrictPath (s := s) (u := s) (v := r) (t := t) le_rfl hr.2.le
    have hp : Measurable p := measurable_restrictPath le_rfl hr.2.le
    let Qr : Fin n → PathLaw s r := fun i => (Q i).map p
    have hQrpin (i : Fin n) : ∀ᵐ X ∂(Qr i).toMeasure,
        X ⟨s, le_rfl, hr.1.le⟩ = y i :=
      (ae_map_iff hp.aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mpr
        (hpin β s t (hr.1.trans hr.2) ζ (y i) (Q i) (hQ i))
    have hk (i : Fin n) := hmarg β s r t (y i) hr.1 hr.2 ζ hd (Q i) (hQ i)
    -- Suffix predictions are continuous even at the observation boundary.
    have hpred (φ : Fin n → ℝ → ℝ)
        (hφ : ∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j))
        (_hφorder : ∀ i j, i < j → ∀ x ∈ tsupport (φ i),
          ∀ z ∈ tsupport (φ j), x < z) :
        ∃ g : Fin n → Icc s r → ℝ → ℝ,
          (∀ j, Continuous (fun p : Icc s r × ℝ => g j p.1 p.2)) ∧
          (∀ j, ∃ C : ℝ, ∀ u x, |g j u x| ≤ C) ∧
          (∀ j x, g j ⟨r, hr.1.le, le_rfl⟩ x = φ j x) ∧
          (∀ i j (u : Icc s r),
            condExp (kmgPathPast u) (Qr i).toMeasure
              (fun X => φ j (X ⟨r, hr.1.le, le_rfl⟩)) =ᵐ[(Qr i).toMeasure]
              fun X => g j u (X u)) ∧
          (∀ i j, g j ⟨s, le_rfl, hr.1.le⟩ (y i) = ∫ x, φ j x * k i x) := by
      let f : Fin n → ℝ →ᵇ ℝ := fun j => ofCompactSupport (φ j) (hφ j).1 (hφ j).2
      let g := fun j (u : Icc s r) x =>
        ∫ X, φ j (X ⟨r, u.2.2, hr.2.le⟩) ∂(R (d u x)).toMeasure
      have hgc (j : Fin n) : Continuous (fun q : Icc s r × ℝ => g j q.1 q.2) := by
        have hh := ((hcont r ζ ζ (φ j) (hφ j).1 (hφ j).2).1 t hr.2.le R hR).2
        exact hh.comp (show Continuous (fun q : Icc s r × ℝ => d q.1 q.2) from
          (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
            continuous_snd)).subtype_mk _)
      have hgb (j : Fin n) : ∃ C : ℝ, ∀ u x, |g j u x| ≤ C := by
        refine ⟨‖f j‖, fun u x => ?_⟩
        have hh := norm_integral_le_of_norm_le_const
          (μ := (R (d u x)).toMeasure)
          (Eventually.of_forall fun X => (f j).norm_coe_le_norm (X ⟨r, u.2.2, hr.2.le⟩))
        change ‖g j u x‖ ≤ ‖f j‖ * (R (d u x)).toMeasure.real univ at hh
        simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one,
          Real.norm_eq_abs] using hh
      have hgend (j : Fin n) (x : ℝ) : g j ⟨r, hr.1.le, le_rfl⟩ x = φ j x := by
        apply integral_eq_const
        filter_upwards [hpin β r t hr.2 ζ x (R (d ⟨r, hr.1.le, le_rfl⟩ x))
          (hR (d ⟨r, hr.1.le, le_rfl⟩ x))] with X hX
        exact congrArg (φ j) hX
      have hstart (i j : Fin n) : g j ⟨s, le_rfl, hr.1.le⟩ (y i) =
          ∫ x, φ j x * k i x := by
        have hm := hmarg β s r t (y i) hr.1 hr.2 ζ hd
          (R (d ⟨s, le_rfl, hr.1.le⟩ (y i))) (hR (d ⟨s, le_rfl, hr.1.le⟩ (y i)))
        exact (kmg_integral_eval_density _ _ _ ⟨hm.1, hm.2.1, hm.2.2.1⟩
          hm.2.2.2.2 (f j)).2.2
      refine ⟨g, hgc, hgb, hgend, ?_, hstart⟩
      intro i j u
      have hFi : Integrable (fun X : Path s r => φ j (X ⟨r, hr.1.le, le_rfl⟩))
          (Qr i).toMeasure :=
        Integrable.of_bound ((hφ j).1.measurable.comp
          (ContinuousMap.measurable_eval _)).aestronglyMeasurable ‖f j‖
          (Eventually.of_forall fun X => (f j).norm_coe_le_norm _)
      -- The pinned value supplies the left endpoint; direct evaluation supplies the right.
      by_cases hu₀ : u.1 = s
      · have hu : u = (⟨s, le_rfl, hr.1.le⟩ : Icc s r) := Subtype.ext hu₀
        subst u
        have hi := (kmg_integral_eval_density (Q i) ⟨r, hr.1.le, hr.2.le⟩ (k i)
          ⟨(hk i).1, (hk i).2.1, (hk i).2.2.1⟩ (hk i).2.2.2.2 (f j)).2.2
        have hi' : (∫ X : Path s r, φ j (X ⟨r, hr.1.le, le_rfl⟩) ∂(Qr i).toMeasure) =
            ∫ x, φ j x * k i x := by
          rw [show (Qr i).toMeasure = (Q i).toMeasure.map p from rfl,
            integral_map hp.aemeasurable hFi.aestronglyMeasurable]
          exact hi
        filter_upwards [kmg_condExp_initial hr.1.le (Qr i) (y i) (hQrpin i) _ hFi,
          hQrpin i] with X hce hX
        rw [hce, hX, hstart i j, hi']
      · by_cases hu₁ : u.1 = r
        · have hu : u = (⟨r, hr.1.le, le_rfl⟩ : Icc s r) := Subtype.ext hu₁
          subst u
          rw [condExp_of_stronglyMeasurable
            (f := fun X : Path s r => φ j (X ⟨r, hr.1.le, le_rfl⟩)) (kmgPathPast_le _)
            (((hφ j).1.measurable.comp (kmgPathPast_eval _)).stronglyMeasurable) hFi]
          exact Eventually.of_forall fun X => (hgend j _).symm
        · have hsu : s < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm hu₀)
          have hut : u.1 < t := u.2.2.trans_lt hr.2
          let μ : ↥icm := ⟨Measure.dirac (y i),
            (Provider.dirac_endpoints_mem_icmm (y i) 0 ζ.1 ζ.1 ζ.2 ζ.2 4).2.1⟩
          have hc := hcut β s u.1 t hsu hut μ ζ (Q i) (hQ i)
            (fun x => R (d u x)) (fun x => hR (d u x))
            (fun X => φ j (X ⟨r, u.2.2, hr.2.le⟩))
            ((hφ j).1.measurable.comp (ContinuousMap.measurable_eval _))
            ⟨‖f j‖, fun X => (f j).norm_coe_le_norm _⟩
          apply kmg_condExp_map (Q i) p hp
            (kmgPathPast (⟨u.1, u.2.1, u.2.2.trans hr.2.le⟩ : Icc s t))
            (kmgPathPast u) (kmgPathPast_le _) (kmgPathPast_le _)
            (kmgPathPast_restrict hr.2.le u) _ _ hFi
            ((hgc j).measurable.comp (measurable_const.prodMk (kmgPathPast_eval u)))
          · exact Integrable.of_bound
              (((hgc j).measurable.comp
                (measurable_const.prodMk (ContinuousMap.measurable_eval u))).aestronglyMeasurable)
              (hgb j).choose (Eventually.of_forall fun X => by
                change |g j u (X u)| ≤ (hgb j).choose
                exact (hgb j).choose_spec u (X u))
          · exact hc.2.2.2.2
    obtain ⟨hA, hboxes⟩ := kmg_ordered_test_measure hr.1 Qr y hy hQrpin k
      (fun i => (hk i).2.2.1) hpred
    obtain ⟨hint, hidentity⟩ := hboxes B hB horder
    refine ⟨hint, ?_⟩
    -- Transport the restricted product law back to the original clock and collision event.
    let A := {X : Fin n → Path s r | ∀ u : Icc s r, StrictMono (fun i => X i u)}
    let e := fun X : Fin n → Path s r => fun i => X i ⟨r, hr.1.le, le_rfl⟩
    let pv := fun X : Fin n → Path s t => fun i => p (X i)
    let ν := kmgIndependentLaw Q
    have hpv : Measurable pv := measurable_pi_iff.mpr fun i => hp.comp (measurable_pi_apply i)
    have he : Measurable e := measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have hmap : ν.map pv = Measure.pi (fun i => (Qr i).toMeasure) :=
      Measure.pi_map_pi (fun _ => hp.aemeasurable)
    have hset : MeasurableSet (e ⁻¹' (univ.pi B) ∩ A) := (hB.preimage he).inter hA
    have hmass : (((Measure.pi (fun i => (Qr i).toMeasure)).restrict A).map e) (univ.pi B) =
        ν (kmgForwardNoncollisionEvent ⟨r, hr.1.le, hr.2.le⟩ B) := by
      rw [Measure.map_apply he hB, Measure.restrict_apply (hB.preimage he), ← hmap,
        Measure.map_apply hpv hset]
      apply measure_congr
      have hpinsQ : ∀ᵐ X ∂ν, ∀ i, X i ⟨s, le_rfl, (hr.1.trans hr.2).le⟩ = y i :=
        ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
          (μ := fun i => (Q i).toMeasure) (i := i)).eventually
          (hpin β s t (hr.1.trans hr.2) ζ (y i) (Q i) (hQ i))
      filter_upwards [hpinsQ] with X hX
      have hstartX : StrictMono (fun i => p (X i) ⟨s, le_rfl, hr.1.le⟩) := by
        change StrictMono (fun i => X i ⟨s, le_rfl, (hr.1.trans hr.2).le⟩)
        simpa only [hX] using (show StrictMono y from hy)
      have hsurv := PathLaws.no_collision_iff_strictMono hr.1.le (pv X) hstartX
      have htime := kmg_firstCollision_gt_iff X (⟨r, hr.1.le, hr.2.le⟩ : Icc s t)
      apply propext
      simp only [mem_preimage, mem_inter_iff, Set.mem_pi, mem_univ, forall_const]
      change ((∀ i, X i ⟨r, hr.1.le, hr.2.le⟩ ∈ B i) ∧ X ∈ pv ⁻¹' A) ↔
        (∀ i, X i ⟨r, hr.1.le, hr.2.le⟩ ∈ B i) ∧ _
      apply and_congr_right
      intro _
      change (∀ u : Icc s r, StrictMono (fun i => pv X i u)) ↔ _
      rw [htime, ← hsurv]
      constructor
      · intro hno ⟨u, hur, i, j, hij, heq⟩
        exact hno ⟨⟨u.1, u.2.1, hur⟩, i, j, hij, heq⟩
      · intro hno ⟨u, i, j, hij, heq⟩
        exact hno ⟨⟨u.1, u.2.1, u.2.2.trans hr.2.le⟩, u.2.2, i, j, hij, heq⟩
    rw [hmass] at hidentity
    exact hidentity
  -- A characterized family supplies integrability before the universally quantified laws.
  refine ⟨hd, (hformula (fun i => R (d ⟨s, le_rfl, hr.1.le⟩ (y i)))
    (fun i => hR (d ⟨s, le_rfl, hr.1.le⟩ (y i)))).1, ?_⟩
  intro Q hQ
  exact (hformula Q hQ).2

end GreensCDRP
