module

public import GreensCDRP.KarlinMcGregor.HalfDeterminantsAux
public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.GreenDeterminant
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Frozen.KMG.KmgForwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgBackwardNoncollisionEvent
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Polymer.Provider.P2PExistsUnique
import GreensCDRP.KarlinMcGregor.ForwardIdentity
import GreensCDRP.KarlinMcGregor.BackwardIdentity
import GreensCDRP.KarlinMcGregor.TubeProbability
import GreensCDRP.KarlinMcGregor.DeterminantFactors
import GreensCDRP.Polymer.Provider.M2MExistsUnique
import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.Polymer.GridDeletionAux
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Nonnegative and almost-everywhere nonsingular Green determinants in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal
universe u

private theorem continuous_terminal_dirac (z : NormalizedGreenFunction)
    (β s t : ℝ) (h : s < t) :
    Continuous (fun y => (terminalSuperposition z β s t y h (Measure.dirac 0)).toReal) := by
  simp only [terminalSuperposition, lintegral_dirac, ENNReal.toReal_ofReal']
  exact (continuous_grid_green z β s t h id (fun _ => 0)
    continuous_id continuous_const).max continuous_const

private theorem continuous_initial_dirac (z : NormalizedGreenFunction)
    (β s t : ℝ) (h : s < t) :
    Continuous (fun x => (superposition z β s t x h (Measure.dirac 0)).toReal) := by
  simp only [superposition, lintegral_dirac, ENNReal.toReal_ofReal']
  exact (continuous_grid_green z β s t h (fun _ => 0) id
    continuous_const continuous_id).max continuous_const

/-- In `prop:KMG`(ii)–(iii), both Green determinant halves are nonnegative on
ordered points and nonsingular almost everywhere on the full product space. -/
theorem greenDeterminant_halves_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n →
      ∀ (β s t : ℝ) (h : s < t) (q : Fin n → ℝ),
      q ∈ weylChamber n →
      (∀ w ∈ weylChamber n,
        0 ≤ greenDeterminant (Z ω) β s t h q w) ∧
      (∀ w ∈ weylChamber n,
        0 ≤ greenDeterminant (Z ω) β s t h w q) ∧
      (∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
        greenDeterminant (Z ω) β s t h q w ≠ 0) ∧
      (∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
        greenDeterminant (Z ω) β s t h w q ≠ 0) := by
  classical
  -- Choose the common environment event before any times, points, or Borel sets.
  filter_upwards [kmg_forward_identity_ae Ω P W hW Z hZ,
    kmg_backward_identity_ae Ω P W hW Z hZ,
    kmg_forward_tube_pos_ae Ω P W hW Z hZ,
    kmg_backward_tube_pos_ae Ω P W hW Z hZ,
    existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ,
    existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ] with ω hf hb hft hbt hm hex
  intro n hn β s t h q hq
  -- A Dirac boundary makes the boundary weights continuous in the free coordinate.
  have hdirac (x : ℝ) : Measure.dirac x ∈ icm := by
    refine ⟨Measure.dirac_ne_zero, ?_⟩
    intro a _
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  let ζ : ↥icm := ⟨Measure.dirac 0, hdirac 0⟩
  have hright : t < t + 1 := lt_add_one t
  have hleft : s - 1 < s := sub_one_lt s
  have hrf : t ∈ Ioo s (t + 1) := ⟨h, hright⟩
  have hrb : s ∈ Ioo (s - 1) t := ⟨hleft, h⟩
  -- Construct the actual characterized laws needed in the two KMG identities.
  choose Rf hRf using fun y x => (hex s y (t + 1) x β (h.trans hright)).exists
  choose F hF using fun i : Fin n =>
    (hm β s (t + 1) (h.trans hright) (Measure.dirac (q i)) ζ.1
      (Provider.dirac_endpoints_mem_icmm (q i) 0 ζ.1 ζ.1 ζ.2 ζ.2 4).2 Rf hRf).exists
  have hQf (i : Fin n) : ∃ R, IsM2MPolymer (Z ω) β s (t + 1)
      (h.trans hright) (Measure.dirac (q i)) ζ.1 R (F i) := ⟨Rf, hF i⟩
  choose Rb hRb using fun y x => (hex (s - 1) y t x β (hleft.trans h)).exists
  choose G hG using fun i : Fin n =>
    (hm β (s - 1) t (hleft.trans h) ζ.1 (Measure.dirac (q i))
      (Provider.dirac_endpoints_mem_icmm 0 (q i) ζ.1 ζ.1 ζ.2 ζ.2 4).1 Rb hRb).exists
  have hQb (i : Fin n) : ∃ R, IsM2MPolymer (Z ω) β (s - 1) t
      (hleft.trans h) ζ.1 (Measure.dirac (q i)) R (G i) := ⟨Rb, hG i⟩
  have hempty : IsCoordinatewiseOrdered (fun _ : Fin n => (∅ : Set ℝ)) := by
    intro i j hij a ha
    exact False.elim ha
  have hme : MeasurableSet (Set.pi univ (fun _ : Fin n => (∅ : Set ℝ))) :=
    MeasurableSet.univ_pi (fun _ => MeasurableSet.empty)
  obtain ⟨hdf, _, _⟩ := hf n hn s (t + 1) (h.trans hright) t hrf β _ hme hempty ζ q hq
  obtain ⟨hdb, _, _⟩ := hb n hn (s - 1) t (hleft.trans h) s hrb β _ hme hempty ζ q hq
  -- The forward columns are a continuous vector function of their free endpoint.
  let vf : ℝ → Fin n → ℝ :=
    fun w i => kmgForwardKernel (Z ω) β s t (t + 1) h hright ζ hdf (q i) w
  have hvf : Continuous vf := by
    apply continuous_pi
    intro i
    exact ((continuous_terminal_dirac (Z ω) β t (t + 1) hright).mul
      (continuous_grid_green (Z ω) β s t h (fun _ => q i) id
        continuous_const continuous_id)).div_const _
  have htestf (B : Fin n → Set ℝ) (hB : MeasurableSet (Set.pi univ B))
      (hord : IsCoordinatewiseOrdered B) :
      IntegrableOn (fun w => Matrix.det (fun i j => vf (w j) i)) (Set.pi univ B) ∧
      ((kmgIndependentLaw F) (kmgForwardNoncollisionEvent ⟨t, h.le, hright.le⟩ B)).toReal =
        ∫ w in Set.pi univ B, Matrix.det (fun i j => vf (w j) i) := by
    obtain ⟨_, hi, he⟩ := hf n hn s (t + 1) (h.trans hright) t hrf β B hB hord ζ q hq
    exact ⟨hi, he F hQf⟩
  have hintf (B : Fin n → Set ℝ) (hB : MeasurableSet (Set.pi univ B))
      (hord : IsCoordinatewiseOrdered B) :
      IntegrableOn (fun w => Matrix.det (fun i j => vf (w j) i)) (Set.pi univ B) ∧
      0 ≤ ∫ w in Set.pi univ B, Matrix.det (fun i j => vf (w j) i) := by
    obtain ⟨hi, he⟩ := htestf B hB hord
    exact ⟨hi, he ▸ ENNReal.toReal_nonneg⟩
  -- Tube positivity on arbitrary separated Borel products supplies the subspace test.
  have hposf (B : Fin n → Set ℝ) (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
      (hsep : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y)
      (hB : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) :
      0 < ∫ w in Set.pi univ B, Matrix.det (fun i j => vf (w j) i) := by
    have hord : IsCoordinatewiseOrdered B := by
      intro i j hij x hx y hy
      exact (lt_add_of_pos_right x hδ).trans (hsep i j hij x hx y hy)
    rw [← (htestf B (MeasurableSet.univ_pi (fun i => (hB i).1)) hord).2]
    have : IsProbabilityMeasure (kmgIndependentLaw F) := by
      unfold kmgIndependentLaw
      infer_instance
    exact ENNReal.toReal_pos
      (ne_of_gt (hft n hn s t (t + 1) β h hright B K δ hK hδ hsep hB ζ q hq F hQf))
      (measure_ne_top _ _)
  let cf : (Fin n → ℝ) → ℝ := fun w =>
    (∏ j, (terminalSuperposition (Z ω) β t (t + 1) (w j) hright ζ.1).toReal) /
      (∏ i, (terminalSuperposition (Z ω) β s (t + 1) (q i) (h.trans hright) ζ.1).toReal)
  have hcf (w : Fin n → ℝ) : 0 < cf w :=
    div_pos (Finset.prod_pos (fun j _ => ENNReal.toReal_pos_iff.mpr (hdf.1 (w j))))
      (Finset.prod_pos (fun i _ => ENNReal.toReal_pos_iff.mpr (hdf.2 (q i))))
  obtain ⟨hnf, hnef⟩ := kmg_half_determinant_of_integrals hn vf hvf
    (fun w => greenDeterminant (Z ω) β s t h q w) cf hcf
    (fun w => kmg_forward_det_factor (Z ω) β s t (t + 1) h hright ζ hdf q w)
    hintf hposf
  -- Apply the same argument to the backward rows, transposed by the factor identity.
  let vb : ℝ → Fin n → ℝ :=
    fun w i => kmgBackwardKernel (Z ω) β (s - 1) s t hleft h ζ hdb (q i) w
  have hvb : Continuous vb := by
    apply continuous_pi
    intro i
    exact ((continuous_grid_green (Z ω) β s t h id (fun _ => q i)
      continuous_id continuous_const).mul
      (continuous_initial_dirac (Z ω) β (s - 1) s hleft)).div_const _
  have htestb (B : Fin n → Set ℝ) (hB : MeasurableSet (Set.pi univ B))
      (hord : IsCoordinatewiseOrdered B) :
      IntegrableOn (fun w => Matrix.det (fun i j => vb (w j) i)) (Set.pi univ B) ∧
      ((kmgIndependentLaw G) (kmgBackwardNoncollisionEvent ⟨s, hleft.le, h.le⟩ B)).toReal =
        ∫ w in Set.pi univ B, Matrix.det (fun i j => vb (w j) i) := by
    obtain ⟨_, hi, he⟩ := hb n hn (s - 1) t (hleft.trans h) s hrb β B hB hord ζ q hq
    exact ⟨hi, he G hQb⟩
  have hintb (B : Fin n → Set ℝ) (hB : MeasurableSet (Set.pi univ B))
      (hord : IsCoordinatewiseOrdered B) :
      IntegrableOn (fun w => Matrix.det (fun i j => vb (w j) i)) (Set.pi univ B) ∧
      0 ≤ ∫ w in Set.pi univ B, Matrix.det (fun i j => vb (w j) i) := by
    obtain ⟨hi, he⟩ := htestb B hB hord
    exact ⟨hi, he ▸ ENNReal.toReal_nonneg⟩
  have hposb (B : Fin n → Set ℝ) (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ)
      (hsep : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y)
      (hB : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) :
      0 < ∫ w in Set.pi univ B, Matrix.det (fun i j => vb (w j) i) := by
    have hord : IsCoordinatewiseOrdered B := by
      intro i j hij x hx y hy
      exact (lt_add_of_pos_right x hδ).trans (hsep i j hij x hx y hy)
    rw [← (htestb B (MeasurableSet.univ_pi (fun i => (hB i).1)) hord).2]
    have : IsProbabilityMeasure (kmgIndependentLaw G) := by
      unfold kmgIndependentLaw
      infer_instance
    exact ENNReal.toReal_pos
      (ne_of_gt (hbt n hn (s - 1) s t β hleft h B K δ hK hδ hsep hB ζ q hq G hQb))
      (measure_ne_top _ _)
  let cb : (Fin n → ℝ) → ℝ := fun w =>
    (∏ j, (superposition (Z ω) β (s - 1) s (w j) hleft ζ.1).toReal) /
      (∏ i, (superposition (Z ω) β (s - 1) t (q i) (hleft.trans h) ζ.1).toReal)
  have hcb (w : Fin n → ℝ) : 0 < cb w :=
    div_pos (Finset.prod_pos (fun j _ => ENNReal.toReal_pos_iff.mpr (hdb.1 (w j))))
      (Finset.prod_pos (fun i _ => ENNReal.toReal_pos_iff.mpr (hdb.2 (q i))))
  obtain ⟨hnb, hneb⟩ := kmg_half_determinant_of_integrals hn vb hvb
    (fun w => greenDeterminant (Z ω) β s t h w q) cb hcb
    (fun w => kmg_backward_det_factor (Z ω) β (s - 1) s t hleft h ζ hdb q w)
    hintb hposb
  exact ⟨hnf, hnb, hnef, hneb⟩

end GreensCDRP

end
