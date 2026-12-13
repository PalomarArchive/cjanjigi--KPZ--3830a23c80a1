module

public import KPZHorizon.OCY.WhiteNoiseRows
public import KPZHorizon.OCY.PicardInduction
public import KPZHorizon.Frozen.OCY.StripCoupling.StripChaosKernel
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.GaussianAdapters.PlaneSplitting
public import GreensCDRP.Chaos.Transform.Plane
public import GaussianAnalysis.Transform.AffineLp
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledStripLift

/-! # Transporting the ordered row chaos to unit strips

H, `lem:Ywhitenoise` and `Ygamma series integral`, with KH-E42.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory GaussianAnalysis PathLaws Filter Set
open PathLaws.Polymer.SemiDiscrete
open scoped ENNReal NNReal Topology

namespace KPZHorizon.StripChaos

/-- The strip map preserves every finite product measure in H,
Ygamma series integral, including products with repeated row coordinates. -/
theorem stripPower_measurePreserving (k : ℕ) :
    MeasurePreserving (fun z : Fin k → ℝ × ℝ => fun i => (⌊(z i).1⌋, (z i).2))
      volume (Measure.pi fun _ : Fin k => sdNoiseMeasure) := by
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  exact measurePreserving_pi _ _ fun _ => WhiteNoiseRows.strip_measurePreserving

/-- Coordinatewise strip lifting is an L² isometry for the kernels in H,
Ygamma series integral. -/
noncomputable def stripPowerIsometry (k : ℕ) :
    Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (stripPower_measurePreserving k)

private theorem integral_transport {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W k I) :
    IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P
      (fun f => W (WhiteNoiseRows.stripIsometry f)) k
      (I.comp (stripPowerIsometry k).toContinuousLinearMap) := by
  let F := fun z : ℝ × ℝ => (⌊z.1⌋, z.2)
  have hF := WhiteNoiseRows.strip_measurePreserving
  intro A hA hAf hAp hd
  have hB (i : Fin k) : MeasurableSet (F ⁻¹' A i) := (hA i).preimage hF.measurable
  have hBf (i : Fin k) : volume (F ⁻¹' A i) ≠ ∞ := by
    rw [hF.measure_preimage (hA i).nullMeasurableSet]
    exact hAf i
  have hbox : (fun z : Fin k → ℝ × ℝ => fun i => F (z i)) ⁻¹' univ.pi A =
      univ.pi (fun i => F ⁻¹' A i) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
  have hBp : volume (univ.pi (fun i => F ⁻¹' A i)) ≠ ∞ := by
    rw [← hbox, (stripPower_measurePreserving k).measure_preimage
      (MeasurableSet.univ_pi hA).nullMeasurableSet]
    exact hAp
  have hdisj : Pairwise (Function.onFun Disjoint (fun i => F ⁻¹' A i)) :=
    fun i j hij => (hd hij).preimage F
  have htest : stripPowerIsometry k
      (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) =
      indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ) := by
    change Lp.compMeasurePreserving _ (stripPower_measurePreserving k) _ = _
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    congr 1
  have htest₁ (i : Fin k) : WhiteNoiseRows.stripIsometry
      (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) =
      indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ) :=
    Lp.indicatorConstLp_compMeasurePreserving (hA i) (hAf i) 1 hF
  change (I (stripPowerIsometry k _) : Ω → ℝ) =ᵐ[P] _
  rw [htest]
  simpa only [htest₁] using hI _ hB hBf hBp hdisj

/-- The deterministic row kernel lifts to precisely the strip kernel in H,
Ygamma series integral, preserving its L² domain. -/
theorem kernel_transport (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints)
    (hK : MemLp (sdChaosKernel k mn xy) 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure)) :
    ∃ hStrip : MemLp (stripChaosKernel k mn xy) 2 volume,
      stripPowerIsometry k (hK.toLp _) = hStrip.toLp _ := by
  have hStrip := hK.comp_measurePreserving (stripPower_measurePreserving k)
  exact ⟨hStrip, rfl⟩

private theorem shearInv_volume (N : ℕ+) :
    ∃ F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∀ z, F z = ocyNoiseShearInv N z) ∧
      (volume : Measure (ℝ × ℝ)).map F =
        ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹) • volume := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.2
  obtain ⟨D, hD, hDv⟩ := GreensCDRP.plane_dilation_map_volume (Real.sqrt (N : ℝ))
    (Real.sqrt_pos.mpr hN)
  obtain ⟨H, hH, hHv⟩ := GreensCDRP.plane_shear_map_volume 0 1
  refine ⟨D.trans H, fun z => ?_, ?_⟩
  · rw [MeasurableEquiv.trans_apply, hH, hD, Real.sq_sqrt hN.le]
    simp only [ocyNoiseShearInv, ocyBrownianCoordinate, sub_zero, one_mul]
    exact Prod.ext (mul_comm _ _) (by ring)
  · change (volume : Measure (ℝ × ℝ)).map (H ∘ D) = _
    rw [← Measure.map_map H.measurable D.measurable, hDv,
      Measure.map_smul, hHv]
    exact H.measurable.aemeasurable

private theorem sqrt_shear_jacobian (N : ℕ+) :
    Real.sqrt (Real.sqrt (N : ℝ) ^ 3) = (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hN, ← Real.rpow_mul hN]
  norm_num

/-- The sheared unit-strip map transports every Wiener integral on the given
noise, with N^(3/4) per coordinate. It is fixed before endpoints are chosen.
Source: H, WNtrans, KH-E46. -/
theorem exists_scaled_strip_transport {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (N : ℕ+) :
    ∃ (S : Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (U : (k : ℕ) → Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
        Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (∀ f, (S f : ℝ × ℝ → ℝ) =ᵐ[volume] scaledStripLift N (f : ℤ × ℝ → ℝ)) ∧
      (∀ k f, (U k f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
          (f : (Fin k → ℤ × ℝ) → ℝ)
            (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2))) ∧
      IsWhiteNoise sdNoiseMeasure P (fun f => W (S f)) ∧
      ∀ (k : ℕ) (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        GreensCDRP.IsMultipleWienerIntegral P W k I →
          IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P (fun f => W (S f)) k
            (I.comp (U k).toContinuousLinearMap) := by
  obtain ⟨F, hF, hFv⟩ := shearInv_volume N
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.2
  let d := Real.sqrt (N : ℝ) ^ 3
  have hd : 0 < d := pow_pos (Real.sqrt_pos.mpr hN) 3
  obtain ⟨A, V, hA, hV, hnoise, htransport⟩ :=
    GaussianAnalysis.Transform.exists_multipleIntegral_measureScaling_transport_core
      volume GreensCDRP.GaussianAdapters.volume_plane_splits P W hW F d hd hFv
  let S := A.comp WhiteNoiseRows.stripIsometry
  let U (k : ℕ) := (V k).comp (stripPowerIsometry k)
  have hq := GreensCDRP.quasiMeasurePreserving_plane_pi F _ hFv
  have hq₁ : Measure.QuasiMeasurePreserving F volume volume := by
    refine ⟨F.measurable, ?_⟩
    rw [hFv]
    exact Measure.smul_absolutelyContinuous
  refine ⟨S, U, fun f => ?_, fun k f => ?_,
    WhiteNoiseRows.strip_whiteNoise P (fun f => W (A f)) hnoise, fun k I hI => ?_⟩
  · filter_upwards [hA (WhiteNoiseRows.stripIsometry f),
      hq₁.ae_eq_comp (WhiteNoiseRows.stripIsometry_ae f)] with z hz hs
    change (A (WhiteNoiseRows.stripIsometry f) : ℝ × ℝ → ℝ) z = _
    change (WhiteNoiseRows.stripIsometry f : ℝ × ℝ → ℝ) (F z) =
      stripLift (f : ℤ × ℝ → ℝ) (F z) at hs
    rw [hz, hs]
    rw [show Real.sqrt d = (N : ℝ) ^ (3 / 4 : ℝ) from sqrt_shear_jacobian N, hF]
    rfl
  · filter_upwards [hV k (stripPowerIsometry k f),
      (hq k).ae_eq_comp (Lp.coeFn_compMeasurePreserving f (stripPower_measurePreserving k))]
      with z hz hs
    change (V k (stripPowerIsometry k f) : (Fin k → ℝ × ℝ) → ℝ) z = _
    change (stripPowerIsometry k f : (Fin k → ℝ × ℝ) → ℝ) (fun i => F (z i)) =
      (f : (Fin k → ℤ × ℝ) → ℝ) (fun i => (⌊(F (z i)).1⌋, (F (z i)).2)) at hs
    rw [hz]
    change Real.sqrt d ^ k * (stripPowerIsometry k f : (Fin k → ℝ × ℝ) → ℝ)
      (fun i => F (z i)) = _
    rw [hs]
    rw [show Real.sqrt d = (N : ℝ) ^ (3 / 4 : ℝ) from sqrt_shear_jacobian N]
    simp only [hF]
  · have hI' := (htransport k I hI).1
    exact integral_transport P (fun f => W (A f)) k
      (I.comp (V k).toContinuousLinearMap) hI'

/-- One fixed white noise realizes the whole sequence of sheared Brownian row
environments and compatible integral maps before any endpoints are chosen.
Source: H, WNtrans and prelimit_chaos, KH-E46. -/
theorem exists_scaled_rows {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ (S : (N : ℕ+) → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ]
        Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (U : (N : ℕ+) → (k : ℕ) →
        Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
          Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (∀ N f, (S N f : ℝ × ℝ → ℝ) =ᵐ[volume] scaledStripLift N (f : ℤ × ℝ → ℝ)) ∧
      (∀ N k f, (U N k f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
          (f : (Fin k → ℤ × ℝ) → ℝ)
            (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2))) ∧
      (∀ N, IsWhiteNoise sdNoiseMeasure P (fun f => W (S N f))) ∧
      (∀ (N : ℕ+) (k : ℕ)
        (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        GreensCDRP.IsMultipleWienerIntegral P W k I →
          IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P (fun f => W (S N f)) k
            (I.comp (U N k).toContinuousLinearMap)) ∧
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ N r, Measurable (B N r)) ∧
      (∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N, iIndepFun (B N) P) ∧
      (∀ (N : ℕ+) (r : ℤ) (u : ℝ),
        (fun ω => B N r ω u) =ᵐ[P] W (S N (signedSdRowInterval r u))) ∧
      ∀ (N : ℕ+) (r : ℤ) (a b : ℝ), a ≤ b →
        W (S N (sdRowInterval r a b)) =ᵐ[P] fun ω => B N r ω b - B N r ω a := by
  -- Fix every shear and every integral order using only N and the common noise.
  choose S U hS hU hV htransport using fun N : ℕ+ => exists_scaled_strip_transport P W hW N
  -- Take continuous versions for every row and scale on that same probability space.
  choose B hBmeas hB hindep hmod hrow using fun N : ℕ+ =>
    WhiteNoiseRows.exists_brownian_rows P (fun f => W (S N f)) (hV N)
  exact ⟨S, U, hS, hU, hV, htransport, B, hBmeas, hB, hindep, hmod, hrow⟩

/-- The ordered row expansion on the specified row-integral family in H,
Ygamma series integral, with KH-E41–42. -/
theorem row_chaos_hasSum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, PathLaws.IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    {V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (hrow : ∀ (r : ℤ) (a b : ℝ), a ≤ b →
      V (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a)
    (J : (k : ℕ) → SdMultipleIntegral P V k)
    (hK : ∀ k mn xy, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi fun _ : Fin k => sdNoiseMeasure))
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    ∃ hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P,
      HasSum (fun k => γ.1 ^ k • sdChaosTerm P k (J k) mn xy (hK k mn xy))
        (hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)) := by
  obtain ⟨hY, _, _⟩ := ySd_l2_bound_impl P B hBmeas hB hindep γ mn xy
  let T : ℝ≥0 := ⟨xy.1.2 - xy.1.1, sub_nonneg.mpr xy.2⟩
  let M := Real.exp (γ.1 ^ 2 * (T : ℝ))
  let A := γ.1 ^ 2 * ((mn.1.2 - mn.1.1 : ℝ) + 1) * (T : ℝ)
  let Y := hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)
  let v (k : ℕ) := γ.1 ^ k • sdChaosTerm P k (J k) mn xy (hK k mn xy)
  have hxy : (⟨(xy.1.1, xy.1.1 + (T : ℝ)), le_add_of_nonneg_right T.2⟩ : OrderedEndpoints)
      = xy := Subtype.ext (Prod.ext rfl (by
        change xy.1.1 + (xy.1.2 - xy.1.1) = xy.1.2
        ring))
  -- Use the accepted Picard recurrence and its factorial remainder, KH-E41.
  have hrem (k : ℕ) : ‖Y - ∑ i ∈ Finset.range k, v i‖ ^ 2 ≤ M * A ^ k / (k.factorial : ℝ) := by
    have h := Picard.remainder_sq_bound P B hBmeas hB hindep γ xy.1.1 T hrow J hK k mn T le_rfl
    dsimp only at h
    rw [hxy] at h
    exact (Picard.integral_remainder_sq P B γ mn xy J (fun l => hK l mn xy) hY k).2 ▸ h.2
  have horth (k j : ℕ) (hne : k ≠ j) : inner ℝ (v k) (v j) = 0 := by
    let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
    have h := (MultipleIntegral.integral_mul_eq_zero_of_ne_core sdNoiseMeasure
      ChaosBound.sd_noise_atomless P V (J k).2.1 k j hne (J k).1 (J j).1
      (J k).2.2 (J j).2.2 ((hK k mn xy).toLp _) ((hK j mn xy).toLp _)).2
    dsimp only [v, sdChaosTerm]
    rw [real_inner_smul_left, real_inner_smul_right,
      (real_L2_inner_eq_integral_mul _ _).2, h, mul_zero, mul_zero]
  have hA : 0 ≤ A := by
    have hmn : (mn.1.1 : ℝ) ≤ mn.1.2 := Int.cast_le.mpr mn.2
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hmn])) T.2
  exact ⟨hY, (Picard.hasSum_and_variance_of_factorial_remainder Y v M A
    (Real.exp_nonneg _) hA horth hrem).1⟩

/-- One fixed white noise realizes the full independent Brownian row environment and
its ordered chaos expansion on unit strips. Source: H, lem:Ywhitenoise,
Brdef, Brderiv and Ygamma series integral; KH-E42. -/
theorem exists_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ S : Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℝ 2 sdNoiseMeasure,
        (S f : ℝ × ℝ → ℝ) =ᵐ[volume] stripLift (f : ℤ × ℝ → ℝ)) ∧
      GaussianAnalysis.IsWhiteNoise sdNoiseMeasure P (fun f => W (S f)) ∧
    ∃ B : ℤ → Ω → C(ℝ, ℝ),
      (∀ r, Measurable (B r)) ∧
      (∀ r, PathLaws.IsTwoSidedBrownianReal (B r) P) ∧ iIndepFun B P ∧
      (∀ (r : ℤ) (u : ℝ),
        (fun ω => B r ω u) =ᵐ[P] W (S (signedSdRowInterval r u))) ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (S (sdRowInterval r a b)) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ J : (k : ℕ) → SdMultipleIntegral P (fun f => W (S f)) k,
    ∃ hKsd : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (stripChaosKernel k mn xy) 2 volume,
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P k (J k) mn xy (hKsd k mn xy) =
          I k ((hK k mn xy).toLp (stripChaosKernel k mn xy))) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k •
            I k ((hK k mn xy).toLp (stripChaosKernel k mn xy)))
            (hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)) :=
by
  -- Brdef: choose all rows from the fixed white noise before choosing endpoints.
  let S := WhiteNoiseRows.stripIsometry
  have hV := WhiteNoiseRows.strip_whiteNoise P W hW
  obtain ⟨B, hBmeas, hB, hindep, hmod, hrow⟩ :=
    WhiteNoiseRows.exists_brownian_rows P (fun f => W (S f)) hV
  -- Brderiv: the same coordinatewise lift transports every integral order.
  obtain ⟨I, hI⟩ := MultipleIntegral.exists_offDiagonal_integral_family
    (volume : Measure (ℝ × ℝ)) GreensCDRP.GaussianAdapters.volume_plane_splits P W hW
  let J : (k : ℕ) → SdMultipleIntegral P (fun f => W (S f)) k :=
    fun k => ⟨(I k).comp (stripPowerIsometry k).toContinuousLinearMap,
      hV, integral_transport P W k (I k) (hI k)⟩
  choose hKsd _ _ using ChaosBound.kernel_memLp
  choose hK hlift using fun k mn xy => kernel_transport k mn xy (hKsd k mn xy)
  have hterm (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
      sdChaosTerm P k (J k) mn xy (hKsd k mn xy) =
        I k ((hK k mn xy).toLp _) := by
    change I k (stripPowerIsometry k ((hKsd k mn xy).toLp _)) = _
    rw [hlift]
  refine ⟨S, WhiteNoiseRows.stripIsometry_ae, hV, B, hBmeas, hB, hindep, hmod, hrow,
    I, hI, J, hKsd, hK, hterm, fun γ mn xy => ?_⟩
  -- Ygamma series integral is the accepted row Picard expansion transported termwise.
  obtain ⟨hY, hsum⟩ := row_chaos_hasSum P B hBmeas hB hindep hrow J hKsd γ mn xy
  refine ⟨hY, ?_⟩
  simpa only [hterm] using hsum

end KPZHorizon.StripChaos

end
