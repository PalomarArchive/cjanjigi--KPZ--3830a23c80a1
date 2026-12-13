module

public import KPZHorizon.Zhang.BurkeProductLaw

@[expose] public section

/-!
# Continuous one-level Burke law

Z, `cor:Burke` and `eq:gamma-law`. Finite meshes identify the
Brownian marginals and independence at terminal level one; the partition-function
continuity supplies continuous paths on one common full-measure event.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped ENNReal NNReal

namespace KPZHorizon.Zhang

/-- Lower-process evaluations are measurable on the actual model domain;
Z, `eq:bottom-process`, `cor:Burke`. -/
theorem CornerProduct.measurable_bottom {β : PositiveReal} {φ : RealMollifier} (c : ℝ) :
    Measurable (fun M : Model β φ.toFun => bottomProcess M c) := by
  apply Measurable.of_eval
  intro s
  change Measurable (fun M : Model β φ.toFun => F M 0 (c + s.val) 0 - F M 0 c 0)
  have hp (x : ℝ) : Measurable (fun M : Model β φ.toFun => (M, x)) :=
    measurable_id.prodMk measurable_const
  have hs := (measurable_F (β := β) (φ := φ) 0 0).comp (hp (c + s.val))
  have hc := (measurable_F (β := β) (φ := φ) 0 0).comp (hp c)
  exact hs.sub hc

/-- The continuous-path upgrade follows the positive partition function on
polynomial Brownian inputs; Z, `cor:Burke`, R, `conv_Z`. -/
theorem CornerProduct.ae_continuous_bottom {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P) (c : ℝ) :
    ∀ᵐ M ∂P, Continuous (bottomProcess M c) := by
  have hz : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  filter_upwards [(polynomial_envelope_tail_provider P hB).1, hz] with M hM hzero
  have hZ := (jointly_continuous_Z ⟨M, hM⟩ hzero 0).comp
    ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
  have hF : Continuous (fun x : ℝ => F M 0 x 0) :=
    (hZ.log (fun x => (partition_pos_provider M 0 x 0 fullCutoff
      (zeroTilt β)).2.ne')).const_mul β.val⁻¹
  exact (hF.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const

/-- The horizontal processes and vertical ratio at terminal level one have the independent
Brownian–Brownian–Gamma law; Z, `cor:Burke` and `eq:gamma-law`. -/
theorem burke_one_level_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (c : ℝ) :
    IsBrownianReal (fun s M => topProcess M c s) P ∧
    IsBrownianReal (fun s M => bottomProcess M c s) P ∧
    HasLaw (fun M => G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
    IndepFun (fun M => topProcess M c) (fun M => bottomProcess M c) P ∧
    IndepFun (fun M => (topProcess M c, bottomProcess M c)) (fun M => G M 0 c) P ∧
    (∀ᵐ M ∂P, Continuous (topProcess M c) ∧ Continuous (bottomProcess M c)) := by
  classical
  have htop := top_process_isBrownian P (hB 1) c
  have hT := measurable_topProcess (β := β) (φ := φ.toFun) c
  have hD := CornerProduct.measurable_bottom (β := β) (φ := φ) c
  have hG := measurable_partitionRatio (β := β) (φ := φ) 0 c
  -- Any positive-time upper mesh and strictly ordered lower mesh have the finite product law.
  have hmesh {p m : ℕ} := CornerProduct.corner_mesh_laws P hB hind (p := p) (m := m)
  -- Reconstruct arbitrary lower evaluations by summing a strictly ordered mesh.
  have hfinite (I : Finset ℝ≥0) :
      IdentDistrib (fun M => fun i : I => bottomProcess M c i.val)
        (fun M => fun i : I => topProcess M c i.val) P P := by
    obtain ⟨m, b, hb, hb0, v, hv⟩ := CornerProduct.exists_mesh I
    let a : Fin (m + 1) → ℝ := fun j => c + (b j : ℝ)
    have ha : StrictMono a := by
      intro i j hij
      dsimp only [a]
      exact add_lt_add_right (NNReal.coe_lt_coe.mpr (hb hij)) c
    have ha0 : a 0 = c := by
      change c + (b 0 : ℝ) = c
      rw [hb0]
      change c + (0 : ℝ) = c
      exact add_zero c
    have hm := hmesh c (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)
      (fun i => i.elim0) a ha ha0
    have hlow := hm.2.1.hasLaw_pi hm.1
    have href (j : Fin m) : HasLaw
        (fun M => topProcess M c (b j.succ) - topProcess M c (b j.castSucc))
        (gaussianReal 0 ⟨a j.succ - a j.castSucc,
          (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩) P := by
      have he := htop.hasLaw_sub (b j.succ) (b j.castSucc)
      have hvar : nndist (b j.succ : ℝ) (b j.castSucc : ℝ) =
          ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩ := by
        apply NNReal.coe_injective
        change dist (b j.succ : ℝ) (b j.castSucc : ℝ) = a j.succ - a j.castSucc
        rw [Real.dist_eq]
        rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hb j.castSucc_lt_succ)))]
        dsimp only [a]
        ring
      exact hvar ▸ he
    have hrefLaw := (htop.hasIndepIncrements m b hb.monotone).hasLaw_pi href
    let R : (Fin m → ℝ) → I → ℝ := fun x i => Fin.partialSum x (v i)
    have hR : Measurable R := Measurable.of_eval fun i => CornerProduct.measurable_partialSum (v i)
    have hid := (hlow.identDistrib hrefLaw).comp hR
    have hrecD (M : Model β φ.toFun) : R (lowerVariables M a) =
        fun i : I => bottomProcess M c i.val := by
      funext i
      exact (CornerProduct.partialSum_lowerVariables_eq_bottomProcess M c b hb0 (v i)).trans (congrArg (bottomProcess M c) (hv i))
    have hrecT (M : Model β φ.toFun) : R (fun j =>
        topProcess M c (b j.succ) - topProcess M c (b j.castSucc)) =
        fun i : I => topProcess M c i.val := by
      funext i
      dsimp only [R]
      rw [CornerProduct.partialSum_increments (fun j => topProcess M c (b j)) (v i), hb0, hv]
      change topProcess M c i.val - (M.val 1 c - M.val 1 (c - (0 : ℝ))) = _
      rw [sub_zero, sub_self, sub_zero]
    simpa only [Function.comp_def, hrecD, hrecT] using hid
  have hpre : IsPreBrownianReal (fun s M => bottomProcess M c s) P :=
    ⟨fun I => (hfinite I).symm.hasLaw (htop.hasLaw I)⟩
  -- Both path continuities hold on one common event.
  have hcont := CornerProduct.ae_continuous_bottom P hB c
  have hcontinuous : ∀ᵐ M ∂P, Continuous (topProcess M c) ∧ Continuous (bottomProcess M c) :=
    hcont.mono fun M hM => ⟨continuous_topProcess M c, hM⟩
  -- Recover the finite upper/lower evaluations, retaining the vertical ratio.
  have hpair (I J : Finset ℝ≥0) :
      IndepFun (fun M => fun i : I => topProcess M c i.val)
          (fun M => fun j : J => bottomProcess M c j.val) P ∧
      IndepFun (fun M => ((fun i : I => topProcess M c i.val),
        (fun j : J => bottomProcess M c j.val))) (fun M => G M 0 c) P := by
    obtain ⟨p, t, ht, r, hr, heval⟩ := CornerProduct.upper_evaluations (β := β) (φ := φ.toFun) c I
    obtain ⟨m, b, hb, hb0, v, hv⟩ := CornerProduct.exists_mesh J
    let a : Fin (m + 1) → ℝ := fun j => c + (b j : ℝ)
    have ha : StrictMono a := by
      intro i j hij
      dsimp only [a]
      exact add_lt_add_right (NNReal.coe_lt_coe.mpr (hb hij)) c
    have ha0 : a 0 = c := by
      change c + (b 0 : ℝ) = c
      rw [hb0]
      change c + (0 : ℝ) = c
      exact add_zero c
    have hm := hmesh c (fun _ => 0) t ht a ha ha0
    let R : (Fin m → ℝ) → J → ℝ := fun x j => Fin.partialSum x (v j)
    have hR : Measurable R := Measurable.of_eval fun j => CornerProduct.measurable_partialSum (v j)
    have hrecD (M : Model β φ.toFun) : R (lowerVariables M a) =
        fun j : J => bottomProcess M c j.val := by
      funext j
      exact (CornerProduct.partialSum_lowerVariables_eq_bottomProcess M c b hb0 (v j)).trans (congrArg (bottomProcess M c) (hv j))
    have hTD := hm.2.2.1.comp (hr.comp measurable_fst) hR
    have hTDG := hm.2.2.2.2.comp
      ((hr.comp measurable_fst).prodMk (hR.comp measurable_snd)) measurable_id
    simpa only [Function.comp_def, heval, hrecD, id_eq] using And.intro hTD hTDG
  -- Cylinder sigma fields upgrade the finite-mesh independence to the full processes.
  have hTD : IndepFun (fun M => topProcess M c) (fun M => bottomProcess M c) P :=
    IndepFun.process_indepFun_process
      (fun s => (measurable_pi_apply s).comp hT)
      (fun s => (measurable_pi_apply s).comp hD) (fun I J => (hpair I J).1)
  let Zp : (Bool × ℝ≥0) → Model β φ.toFun → ℝ := fun z M =>
    if z.1 then topProcess M c z.2 else bottomProcess M c z.2
  have hZp (z : Bool × ℝ≥0) : Measurable (Zp z) := by
    rcases z with ⟨q, s⟩
    cases q
    · exact (measurable_pi_apply s).comp hD
    · exact (measurable_pi_apply s).comp hT
  have hZG : IndepFun (fun M z => Zp z M) (fun M => G M 0 c) P := by
    apply IndepFun.process_indepFun hZp hG
    intro K
    let I := K.image Prod.snd
    let R : ((I → ℝ) × (I → ℝ)) → K → ℝ := fun w z =>
      if z.val.1 then w.1 ⟨z.val.2, Finset.mem_image_of_mem Prod.snd z.property⟩
      else w.2 ⟨z.val.2, Finset.mem_image_of_mem Prod.snd z.property⟩
    have hR : Measurable R := by
      apply Measurable.of_eval
      intro z
      dsimp only [R]
      cases z.val.1
      · exact (measurable_pi_apply _).comp measurable_snd
      · exact (measurable_pi_apply _).comp measurable_fst
    exact (hpair I I).2.comp hR measurable_id
  have hTDG : IndepFun (fun M => (topProcess M c, bottomProcess M c))
      (fun M => G M 0 c) P :=
    hZG.comp
      ((Measurable.of_eval fun s => measurable_pi_apply (true, s)).prodMk
        (Measurable.of_eval fun s => measurable_pi_apply (false, s))) measurable_id
  -- The empty meshes also retain the Gamma marginal, including all parameter values.
  have hgamma := (hmesh c (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) (fun _ : Fin 1 => c) (fun i j hij => by omega) rfl).2.2.2.1
  exact ⟨htop, ⟨hpre, hcont⟩, hgamma, hTD, hTDG, hcontinuous⟩

end KPZHorizon.Zhang
