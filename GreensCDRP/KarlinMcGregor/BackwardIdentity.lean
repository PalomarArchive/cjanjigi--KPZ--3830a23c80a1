module

public import GreensCDRP.KarlinMcGregor.BackwardIdentityAux
public import GreensCDRP.KarlinMcGregor.BoundaryDomains
public import GreensCDRP.KarlinMcGregor.ForwardIdentity
public import GreensCDRP.KarlinMcGregor.TransitionMarginals
public import GreensCDRP.Polymer.OneSidedConditioning
public import GreensCDRP.Polymer.Provider.M2MFiniteDimMarginal
public import GreensCDRP.Polymer.Provider.P2PExistsUnique
public import GreensCDRP.Polymer.Provider.M2MDiracEndpoints
public import GreensCDRP.Polymer.Provider.M2MBoundaryContinuity
public import GreensCDRP.Polymer.CoordinateExpectation
public import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.Polymer.Provider.M2MExistsUnique

/-! The backward identity in prop:KMG(i), using correction E4. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter PathLaws
open BoundedContinuousFunction
open scoped ENNReal

universe u

/-- The backward determinant identity of `prop:KMG(i)`, with the last-collision
event prescribed by E4. -/
theorem kmg_backward_identity_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n → ∀ (s t : ℝ), s < t →
      ∀ (r : ℝ) (hr : r ∈ Ioo s t) (β : ℝ) (B : Fin n → Set ℝ),
      MeasurableSet (Set.pi univ B) → IsCoordinatewiseOrdered B →
      ∀ (μ : ↥icm) (x : Fin n → ℝ), x ∈ weylChamber n →
      ∃ hd : HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hr.1 hr.2 μ,
        IntegrableOn
          (kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hd x)
          (Set.pi univ B) ∧
        ∀ Q : Fin n → PathLaw s t,
          (∀ i, ∃ R, IsM2MPolymer (Z ω) β s t (hr.1.trans hr.2)
            μ.1 (Measure.dirac (x i)) R (Q i)) →
          ((kmgIndependentLaw Q)
            (kmgBackwardNoncollisionEvent ⟨r, hr.1.le, hr.2.le⟩ B)).toReal =
            ∫ w in Set.pi univ B,
              kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hd x w := by
  classical
  -- All parameters remain inside the same environment event.
  filter_upwards [GreensCDRP.kmg_domains_ae Ω P W hW Z hZ,
    GreensCDRP.kmg_backward_marginal Ω P W hW Z hZ,
    existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ,
    continuous_m2mPolymer_integral_eval_boundary_ae_provider Ω P W hW Z hZ,
    existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    m2mPolymer_dirac_endpoints_ae_provider Ω P W hW Z hZ,
    m2mPolymer_condExp_prefix_ae Ω P W hW Z hZ]
    with ω hdom hmarg hmix hcont hex hpins hprefix
  intro n _ s t _ r hr β B hB horder μ x hx
  change s < r ∧ r < t at hr
  let hd := (hdom β s r t hr.1 hr.2 μ μ).2
  let k := fun i : Fin n => kmgBackwardKernel (Z ω) β s r t hr.1 hr.2 μ hd (x i)
  let D := {p : ℝ × ℝ × ℝ // r ≤ p.2.1 ∧ s < p.2.1}
  -- Choose the characterized prefix law for every endpoint on the backward clock.
  have hRex (p : D) : ∃ M : PathLaw s p.1.2.1, ∃ H,
      IsM2MPolymer (Z ω) p.1.1 s p.1.2.1 p.2.2 μ.1 (Measure.dirac p.1.2.2) H M := by
    choose H hH using fun y w => (hex s y p.1.2.1 w p.1.1 p.2.2).exists
    obtain ⟨M, hM, -⟩ := hmix p.1.1 s p.1.2.1 p.2.2 μ.1 (Measure.dirac p.1.2.2)
      (Provider.dirac_endpoints_mem_icmm 0 p.1.2.2 μ.1 μ.1 μ.2 μ.2 4).1 H hH
    exact ⟨M, H, hM⟩
  choose R H hR using hRex
  have pin (b w : ℝ) (h : s < b) (Q : PathLaw s b)
      (hQ : ∃ J, IsM2MPolymer (Z ω) β s b h μ.1 (Measure.dirac w) J Q) :
      ∀ᵐ X ∂Q.toMeasure, X ⟨b, h.le, le_rfl⟩ = w := by
    obtain ⟨J, hJ⟩ := hQ
    obtain ⟨F, hF, -⟩ := hmix β s b h (Measure.dirac 0) μ.1
      (Provider.dirac_endpoints_mem_icmm 0 0 μ.1 μ.1 μ.2 μ.2 4).2 J hJ.2.1
    exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (ContinuousMap.measurable_eval _) measurable_const)).mpr
        ((hpins β s b w 0 h μ μ F Q ⟨J, hF⟩ ⟨J, hJ⟩).2)
  -- The one-coordinate marginals supply global integrability of every kernel row.
  have hk (i : Fin n) : Measurable (k i) ∧ (∀ w, 0 ≤ k i w) ∧
      Integrable (k i) volume := by
    let p : D := ⟨(β, t, x i), hr.2.le, hr.1.trans hr.2⟩
    have hm := hmarg β s r t (x i) hr.1 hr.2 μ hd (R p) ⟨H p, hR p⟩
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  have hi : IntegrableOn
      (kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hd x) (univ.pi B) := by
    -- Global determinant integrability follows directly from its Leibniz expansion.
    unfold kmgBackwardDeterminant
    exact (kmg_integrable_det k (fun i => (hk i).2.2)).integrableOn
  refine ⟨hd, hi, ?_⟩
  intro Q hQ
  let T := kmgBackwardPath (t := t) hr.1.le
  have hT : Measurable T := (continuous_kmgBackwardPath hr.1.le).measurable
  let S : Fin n → PathLaw (-t) (-r) := fun i => (Q i).map T
  let lo : ↥(Icc (-t) (-r)) := ⟨-t, le_rfl, neg_le_neg hr.2.le⟩
  let hi : ↥(Icc (-t) (-r)) := ⟨-r, neg_le_neg hr.2.le, le_rfl⟩
  let A : Set (Fin n → Path (-t) (-r)) :=
    {Y | ∀ u, StrictMono (fun i => Y i u)}
  have hA : MeasurableSet A := measurableSet_kmg_ordered_paths
  let ev := fun Y : Fin n → Path (-t) (-r) => fun i => Y i hi
  have hev : Measurable ev := by fun_prop
  let ν := Measure.pi (fun i => (S i).toMeasure)
  let N := (ν.restrict A).map ev
  have hpin (i : Fin n) : ∀ᵐ Y ∂(S i).toMeasure, Y lo = x i := by
    apply (ae_map_iff hT.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).mpr
    simpa only [T, lo, kmgBackwardPath, kmgBackwardClock, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, neg_neg] using pin t (x i) (hr.1.trans hr.2) (Q i) (hQ i)
  -- Prefix conditioning gives the common transition prediction for each compact test.
  have htest (φ : Fin n → ℝ → ℝ)
      (hφ : ∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i))
      (hφorder : ∀ i j, i < j → ∀ a ∈ tsupport (φ i),
        ∀ b ∈ tsupport (φ j), a < b) :
      let f := fun w : Fin n → ℝ => ∏ j, φ j (w j)
      let d := fun w : Fin n → ℝ => Matrix.det (fun i j => k i (w j))
      Integrable f N ∧ Integrable (fun w => f w * d w) volume ∧
        (∫ w, f w ∂N) = ∫ w, f w * d w := by
    let G := fun (j : Fin n) (p : D) =>
      pathExpectation (R p) (fun X => φ j (X ⟨r, hr.1.le, p.2.1⟩))
    let g := fun (j : Fin n) (u : ↥(Icc (-t) (-r))) (w : ℝ) =>
      G j ⟨(β, -u.1, w), by constructor <;> linarith only [hr.1, u.2.2]⟩
    have hc (j : Fin n) : Continuous (fun p : ↥(Icc (-t) (-r)) × ℝ => g j p.1 p.2) := by
      have h := (hcont r μ μ (φ j) (hφ j).1 (hφ j).2).2 s hr.1.le R
        (fun p => ⟨H p, hR p⟩)
      exact h.2.comp (show Continuous (fun p : ↥(Icc (-t) (-r)) × ℝ =>
        (⟨(β, -p.1.1, p.2), by
          constructor <;> linarith only [hr.1, p.1.2.2]⟩ : D)) by fun_prop)
    have hb (j : Fin n) : ∃ C : ℝ, ∀ u w, |g j u w| ≤ C := by
      let F := ofCompactSupport (φ j) (hφ j).1 (hφ j).2
      refine ⟨‖F‖, fun u w => ?_⟩
      exact (kmg_abs_pathExpectation_le (R ⟨(β, -u.1, w), by
        constructor <;> linarith only [hr.1, u.2.2]⟩)
        (fun X => φ j (X ⟨r, hr.1.le, by linarith only [u.2.2]⟩))
        ((hφ j).1.measurable.comp (ContinuousMap.measurable_eval _)) ‖F‖
        (fun X => F.norm_coe_le_norm (X _))).2
    have hend (j : Fin n) (w : ℝ) : g j hi w = φ j w := by
      let p : D := ⟨(β, r, w), le_rfl, hr.1⟩
      have heq : g j hi w = G j p := congrArg (G j) (Subtype.ext (by
        change (β, - -r, w) = (β, r, w)
        rw [neg_neg]))
      rw [heq]
      apply integral_eq_const
      have hp := pin r w hr.1 (R p) ⟨H p, hR p⟩
      filter_upwards [hp] with X hX
      exact congrArg (φ j) hX
    have hstart (i j : Fin n) : g j lo (x i) = ∫ w, φ j w * k i w := by
      let p : D := ⟨(β, t, x i), hr.2.le, hr.1.trans hr.2⟩
      have hm := hmarg β s r t (x i) hr.1 hr.2 μ hd (R p) ⟨H p, hR p⟩
      have heq : g j lo (x i) = G j p := congrArg (G j) (Subtype.ext (by
        change (β, - -t, x i) = (β, t, x i)
        rw [neg_neg]))
      rw [heq]
      exact (kmg_integral_of_marginal (R p) ⟨r, hr.1.le, hr.2.le⟩
        (k i) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.2 (φ j) (hφ j).1 (hφ j).2).2.2
    have hφm (j : Fin n) : Measurable (fun Y : Path (-t) (-r) => φ j (Y hi)) :=
      (hφ j).1.measurable.comp (ContinuousMap.measurable_eval hi)
    have hmaptest (i j : Fin n) : (∫ Y, φ j (Y hi) ∂(S i).toMeasure) =
        ∫ X, φ j ((T X) hi) ∂(Q i).toMeasure :=
      integral_map hT.aemeasurable (hφm j).aestronglyMeasurable
    have hexpect (i j : Fin n) : (∫ Y, φ j (Y hi) ∂(S i).toMeasure) = g j lo (x i) := by
      rw [hmaptest, hstart]
      have hmar := hmarg β s r t (x i) hr.1 hr.2 μ hd (Q i) (hQ i)
      simpa only [T, hi, kmgBackwardPath, kmgBackwardClock, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, neg_neg] using
        (kmg_integral_of_marginal (Q i) ⟨r, hr.1.le, hr.2.le⟩
          (k i) hmar.1 hmar.2.1 hmar.2.2.1 hmar.2.2.2.2 (φ j) (hφ j).1 (hφ j).2).2.2
    have hce (i j : Fin n) (u : ↥(Icc (-t) (-r))) :
        condExp (⨆ v : {v : ↥(Icc (-t) (-r)) // v ≤ u},
          (borel ℝ).comap (fun Y : Path (-t) (-r) => Y v.1)) (S i).toMeasure
          (fun Y => φ j (Y hi)) =ᵐ[(S i).toMeasure] fun Y => g j u (Y u) := by
      let ambient : MeasurableSpace (Path (-t) (-r)) := inferInstance
      let m : MeasurableSpace (Path (-t) (-r)) :=
        ⨆ v : {v : ↥(Icc (-t) (-r)) // v ≤ u},
          (borel ℝ).comap (fun Y : Path (-t) (-r) => Y v.1)
      let : MeasurableSpace (Path (-t) (-r)) := ambient
      have hm : m ≤ ambient :=
        iSup_le fun v => (continuous_eval_const v.1).measurable.comap_le
      have hu : @Measurable _ _ m inferInstance (fun Y : Path (-t) (-r) => Y u) :=
        measurable_iff_comap_le.mpr (le_iSup (fun v : {v : ↥(Icc (-t) (-r)) // v ≤ u} =>
          (borel ℝ).comap (fun Y : Path (-t) (-r) => Y v.1)) ⟨u, le_rfl⟩)
      have hgi : Integrable (fun Y : Path (-t) (-r) => g j u (Y u)) (S i).toMeasure := by
        obtain ⟨C, hC⟩ := hb j
        exact (integrable_const C).mono'
          (((hc j).comp (continuous_const.prodMk (continuous_eval_const u))).measurable.aestronglyMeasurable)
          (Eventually.of_forall fun Y => hC u (Y u))
      let F := ofCompactSupport (φ j) (hφ j).1 (hφ j).2
      have hfi := integrable_bounded_eval (S i) hi (φ j)
        ⟨(hφ j).1.measurable, ‖F‖, fun w => F.norm_coe_le_norm w⟩
      by_cases hul : u = lo
      · subst u
        have he := kmg_condExp_initial_pin (neg_le_neg hr.2.le) (S i) (x i) (hpin i)
          (fun Y => φ j (Y hi)) (hφm j) hfi
        filter_upwards [he.2, hpin i] with Y hY hp
        rw [hY, hp, hexpect]
      · by_cases huh : u = hi
        · subst u
          have hmeas : @Measurable _ _ m inferInstance
              (fun Y : Path (-t) (-r) => φ j (Y hi)) := (hφ j).1.measurable.comp hu
          rw [condExp_of_stronglyMeasurable hm hmeas.stronglyMeasurable hfi]
          exact Eventually.of_forall fun Y => (hend j (Y hi)).symm
        · have hsu : s < -u.1 := by linarith only [hr.1, u.2.2]
          have hut : -u.1 < t := by
            have hne : u.1 ≠ -t := fun h => hul (Subtype.ext h)
            have hlt := lt_of_le_of_ne u.2.1 hne.symm
            simpa only [neg_neg] using neg_lt_neg hlt
          have hru : r ≤ -u.1 := by linarith only [u.2.2]
          let cut : ↥(Icc s t) := ⟨-u.1, hsu.le, hut.le⟩
          let ambientSource : MeasurableSpace (Path s t) := inferInstance
          let M : MeasurableSpace (Path s t) :=
            ⨆ v : {v : ↥(Icc s t) // cut ≤ v},
              (borel ℝ).comap (fun X : Path s t => X v.1)
          let : MeasurableSpace (Path s t) := ambientSource
          have hM : M ≤ ambientSource :=
            iSup_le fun v => (continuous_eval_const v.1).measurable.comap_le
          -- The reversed past is measurable with respect to the original future.
          have hTpast : @Measurable _ _ M m T := by
            apply measurable_iff_comap_le.mpr
            rw [MeasurableSpace.comap_iSup]
            refine iSup_le fun v => ?_
            have hv : cut ≤ (kmgBackwardClock hr.1.le) v.1 := by
              change -u.1 ≤ -v.1.1
              exact neg_le_neg v.2
            apply le_iSup_of_le ⟨(kmgBackwardClock hr.1.le) v.1, hv⟩
            rw [MeasurableSpace.comap_comp]
            exact le_rfl
          have hp := hprefix β s (-u.1) t hsu hut μ
            ⟨Measure.dirac (x i), (Provider.dirac_endpoints_mem_icmm 0 (x i) μ.1 μ.1 μ.2 μ.2 4).1.2.1⟩
            (Q i) (hQ i) (fun w => R ⟨(β, -u.1, w), hru, hsu⟩)
            (fun w => ⟨H ⟨(β, -u.1, w), hru, hsu⟩,
              hR ⟨(β, -u.1, w), hru, hsu⟩⟩)
            (fun X => φ j (X ⟨r, hr.1.le, hru⟩))
            ((hφ j).1.measurable.comp (ContinuousMap.measurable_eval _))
            ⟨‖F‖, fun X => F.norm_coe_le_norm (X _)⟩
          refine kmg_condExp_map (Q i) T hT M m hM hm hTpast
            (fun Y => φ j (Y hi)) (fun Y => g j u (Y u)) hfi
            ((hc j).measurable.comp (measurable_const.prodMk hu)) hgi ?_
          simpa only [Function.comp_def, M, cut, T, g, G, hi, kmgBackwardPath, kmgBackwardClock,
            restrictPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_neg] using
            hp.2.2.2.2
    -- Stop the determinant at the first collision on the reversed clock.
    have hstopped := PathLaws.karlin_mcgregor_test (neg_lt_neg hr.2) S x hx hpin φ
      (fun i j hij a ha b hb => hφorder i j hij a (subset_tsupport _ ha) b (subset_tsupport _ hb))
      g hc hb hend hce
    have hF : Measurable (fun w : Fin n → ℝ => ∏ j, φ j (w j)) :=
      Finset.measurable_prod _ (fun j _ => (hφ j).1.measurable.comp (measurable_pi_apply j))
    have hFN : Integrable (fun w : Fin n → ℝ => ∏ j, φ j (w j)) N := by
      let F : (Fin n → ℝ) →ᵇ ℝ := ∏ j,
        (ofCompactSupport (φ j) (hφ j).1 (hφ j).2).compContinuous
          ⟨fun w => w j, continuous_apply j⟩
      convert F.integrable N using 1
      funext w
      simp only [F, coe_prod, Finset.prod_apply, compContinuous_apply, ofCompactSupport]
      rfl
    have hleft : (∫ w, ∏ j, φ j (w j) ∂N) =
        Matrix.det (fun i j => g j lo (x i)) := by
      rw [integral_map hev.aemeasurable hF.aestronglyMeasurable]
      exact (integral_indicator hA).symm.trans hstopped.2.2
    refine ⟨hFN, (kmg_integral_test_det k (fun i => (hk i).2.2) φ hφ).2.1, ?_⟩
    rw [hleft]
    simp_rw [hstart]
    exact (kmg_integral_test_det k (fun i => (hk i).2.2) φ hφ).2.2.symm
  -- Extend the compact tests to the approved measurable ordered product.
  have hrect := PathLaws.measure_ordered_product_eq_integral_det N k
    (fun i => (hk i).2.2) htest B hB horder
  change _ = ∫ w in univ.pi B, Matrix.det (fun i j => k i (w j))
  rw [← hrect.2]
  congr 1
  rw [Measure.map_apply hev hB, Measure.restrict_apply (hev hB)]
  let TP := fun X : Fin n → Path s t => fun i => T (X i)
  have hTP : Measurable TP := measurable_pi_iff.mpr fun i => hT.comp (measurable_pi_apply i)
  have hmap : (kmgIndependentLaw Q).map TP = ν :=
    Measure.pi_map_pi (fun _ => hT.aemeasurable)
  rw [← hmap, Measure.map_apply hTP ((hev hB).inter hA)]
  -- The terminal pin identifies survival with the frozen last-collision event.
  have hp : ∀ᵐ X ∂kmgIndependentLaw Q, ∀ i,
      X i ⟨t, (hr.1.trans hr.2).le, le_rfl⟩ = x i := by
    apply ae_all_iff.mpr
    intro i
    exact (MeasureTheory.measurePreserving_eval (fun j => (Q j).toMeasure) i).quasiMeasurePreserving.ae
      (pin t (x i) (hr.1.trans hr.2) (Q i) (hQ i))
  apply measure_congr
  filter_upwards [hp] with X hX
  have hterminal : StrictMono (fun i => X i ⟨t, (hr.1.trans hr.2).le, le_rfl⟩) := by
    have hx' : StrictMono x := hx
    simpa only [hX] using hx'
  have hsurv := kmg_backward_survival_iff hr.1.le hr.2.le X hterminal
  apply propext
  change ((∀ i, X i ⟨r, hr.1.le, hr.2.le⟩ ∈ B i) ∧
    kmgLastCollisionTime X < (r : EReal)) ↔
      ((∀ i ∈ univ, T (X i) hi ∈ B i) ∧ TP X ∈ A)
  simpa only [TP, A, T, hi, kmgBackwardPath, kmgBackwardClock, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, neg_neg, mem_univ, forall_const, mem_ofPred_eq] using
      and_congr_right (fun _ => hsurv)

end GreensCDRP
