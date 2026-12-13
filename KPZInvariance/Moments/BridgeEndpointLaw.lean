module

public import KPZInvariance.Moments.BridgeInverse
public import GaussianAnalysis.Operators.TimeDependentTranslation
public import GaussianAnalysis.Law.Isonormal
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section

/-! Endpoint invariance of the bridge-partition law, [BI-4.3]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

universe u v

namespace KPZInvariance

private theorem pathKernel_timeDependentTranslation
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (a : ℝ → ℝ) (ha : Measurable a)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hXY : ∀ v, Y v = X v + a (s + T - v)) :
    GaussianAnalysis.timeDependentL2Translation volume volume a ha
      (pathKernel φ ε s T X) = pathKernel φ ε s T Y := by
  -- Pull the fixed-path representative back by the measure-preserving shift.
  have hp := GaussianAnalysis.measurePreserving_timeDependentTranslation
    volume volume a ha
  have hx := hp.quasiMeasurePreserving.ae_eq_comp
    (pathKernel_coe_provider φ ε s T X).1
  apply Lp.ext
  filter_upwards [GaussianAnalysis.timeDependentL2Translation_coe
    volume volume a ha (pathKernel φ ε s T X), hx,
    (pathKernel_coe_provider φ ε s T Y).1] with q hq hxq hyq
  dsimp only [Function.comp_apply] at hxq
  rw [hq, hxq, hyq]
  -- On the time band, the path shift cancels the spatial change of variables.
  by_cases ht : q.1 ∈ Ioo s (s + T)
  · have hv : s + T - q.1 ∈ Icc (0 : ℝ) (T : ℝ) := by
      constructor <;> linarith [ht.1, ht.2]
    have he := hXY ⟨s + T - q.1, hv⟩
    have ht' : s + T - (s + T - q.1) = q.1 := by ring
    simp only [ht'] at he
    simp only [frozenPathFunction, indicator_apply, mem_prod, mem_univ,
      and_true, ht, ite_true]
    change φ.rescale ε (Set.IccExtend T.2 X (s + T - q.1) - (q.2 - a q.1)) =
      φ.rescale ε (Set.IccExtend T.2 Y (s + T - q.1) - q.2)
    rw [IccExtend_of_mem T.2 X hv, IccExtend_of_mem T.2 Y hv]
    apply congrArg (φ.rescale ε)
    calc
      _ = (X ⟨s + T - q.1, hv⟩ + a q.1) - q.2 :=
        sub_sub_eq_add_sub _ _ _
      _ = _ := congrArg (fun z : ℝ => z - q.2) he.symm
  · simp only [frozenPathFunction, indicator_apply, mem_prod, mem_univ,
      and_true, ht, ite_false]

private theorem whiteNoise_comp_linearIsometry {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (U : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    GreensCDRP.IsWhiteNoise P (fun f => W (U f)) := by
  -- An isometry preserves Gaussianity, centering and the covariance form.
  refine ⟨fun f => hW.1 (U f), hW.2.1.comp_right U,
    fun f => hW.2.2.1 (U f), ?_, ?_⟩
  · intro c d f g
    simpa only [map_add, map_smul] using hW.2.2.2.1 c d (U f) (U g)
  · intro f g
    exact ⟨(hW.2.2.2.2 (U f) (U g)).1,
      (hW.2.2.2.2 (U f) (U g)).2.trans (U.inner_map_map f g)⟩

private theorem noise_identDistrib {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W V : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (hV : GreensCDRP.IsWhiteNoise P V) :
    IdentDistrib (fun ω f => W f ω) (fun ω f => V f ω) P P := by
  classical
  -- Finite Gaussian coordinate laws determine the law on the evaluation sigma-algebra.
  have hmW : Measurable (fun ω f => W f ω) := measurable_pi_iff.mpr hW.1
  have hmV : Measurable (fun ω f => V f ω) := measurable_pi_iff.mpr hV.1
  apply (identDistrib_iff_forall_finset_identDistrib hmW.aemeasurable hmV.aemeasurable).mpr
  intro I
  have h := GaussianAnalysis.isIsonormalProcess_joint_identDistrib P P W V hW hV _
    (fun j => ((Fintype.equivFin I).symm j).1)
  have hm : Measurable (fun c : Fin (Fintype.card I) → ℝ =>
      fun i : I => c (Fintype.equivFin I i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  convert h.comp hm using 1 <;> funext ω i <;>
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Finset.restrict_def]

/-- The law of the literal extended bridge partition does not depend on the
endpoints. Both endpoint pairs are arbitrary real numbers, with the basis,
white noise, mollifier, scale, time origin and bridge duration fixed; [BI-4.3]. -/
theorem bridgePartition_identDistrib_endpoints
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (ν : StandardWienerLaw)
    (x y x' y' : ℝ) :
    IdentDistrib
      (bridgePartition b W φ ε s T hT ν x y)
      (bridgePartition b W φ ε s T hT ν x' y') P P := by
  classical
  let H := Lp ℝ 2 (volume : Measure (ℝ × ℝ))
  -- Translate the affine endpoint interpolation at the reversed kernel time.
  let a : ℝ → ℝ := fun r =>
    (x' - x) + (s + T - r) / T * ((y' - x') - (y - x))
  have ha : Measurable a := by fun_prop
  let U : H →ₗᵢ[ℝ] H :=
    GaussianAnalysis.timeDependentL2Translation volume volume a ha
  let k := fun w : C(ℝ≥0, ℝ) =>
    pathKernel φ ε s T (PathLaws.brownianBridgePath hT x y w)
  let k' := fun w : C(ℝ≥0, ℝ) =>
    pathKernel φ ε s T (PathLaws.brownianBridgePath hT x' y' w)
  have hkernel (w : C(ℝ≥0, ℝ)) : U (k w) = k' w := by
    apply pathKernel_timeDependentTranslation φ ε s T a ha
    intro v
    simp only [PathLaws.brownianBridgePath, ContinuousMap.coe_mk, sub_zero, a]
    ring
  have hk : Measurable k := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable.comp
    (PathLaws.measurable_brownianBridgePath hT x y)
  have hk' : Measurable k' := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable.comp
    (PathLaws.measurable_brownianBridgePath hT x' y')
  -- The isometry preserves the Gaussian coordinate laws, including the basis sequence.
  let V : GreensCDRP.SpaceTimeNoise Ω := fun f => W (U f)
  have hV : GreensCDRP.IsWhiteNoise P V := whiteNoise_comp_linearIsometry P W _hW U
  have hcoordinates := noise_identDistrib P W V _hW hV
  let E : GreensCDRP.SpaceTimeNoise (H → ℝ) := fun f c => c f
  have hpartition : Measurable (fun c : H → ℝ =>
      bridgePartition b E φ ε s T hT ν x y c) :=
    (bridgePartition_joint_measurable E (fun f => measurable_pi_apply f)
      b φ ε s T hT ν).comp
        ((measurable_const : Measurable (fun _ : H → ℝ => (x, y))).prodMk measurable_id)
  have hlaw : IdentDistrib
      (bridgePartition b W φ ε s T hT ν x y)
      (bridgePartition b V φ ε s T hT ν x y) P P :=
    hcoordinates.comp hpartition
  -- Each fixed-path pairing agrees with W; Fubini exchanges the null-event order.
  have hmW := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b W
    (fun i => _hW.1 (b i))
  have hq : Measurable (fun z : C(ℝ≥0, ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b W (k' z.1) z.2) := by
    have hm : Measurable (fun z : C(ℝ≥0, ℝ) × Ω => (k' z.1, z.2)) :=
      (hk'.comp measurable_fst).prodMk measurable_snd
    exact hmW.comp (f := fun z : C(ℝ≥0, ℝ) × Ω => (k' z.1, z.2)) hm
  have hfixed : ∀ᵐ w ∂(ν.1 : Measure C(ℝ≥0, ℝ)),
      (fun ω => GaussianAnalysis.basisSeriesRepresentative b W (k' w) ω) =ᵐ[P]
        V (k w) := by
    refine ae_of_all _ (fun w => ?_)
    change GaussianAnalysis.basisSeriesRepresentative b W (k' w) =ᵐ[P] W (U (k w))
    rw [hkernel]
    exact (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b W _hW (k' w)).2.2
  have hpairs := (GaussianAnalysis.basisSeriesRepresentative_comp_eq_ae_provider
    (ν.1 : Measure C(ℝ≥0, ℝ)) P b V hV k hk _ hq hfixed).2
  -- Express both literal partitions on the same underlying Wiener space.
  have he (N : GreensCDRP.SpaceTimeNoise Ω) (hN : ∀ f, Measurable (N f))
      (z z' : ℝ) (ω : Ω) : bridgePartition b N φ ε s T hT ν z z' ω =
      ∫⁻ w, ENNReal.ofReal (pathWickWeight b N φ ε s T
        (PathLaws.brownianBridgePath hT z z' w) ω) ∂(ν.1 : Measure C(ℝ≥0, ℝ)) := by
    have hm := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b N
      (fun i => hN (b i))
    have hkX := (pathKernel_continuity_provider φ ε s T).2.2.1.measurable
    have hw : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        ENNReal.ofReal (pathWickWeight b N φ ε s T X ω)) :=
      (((hm.comp (hkX.prodMk measurable_const)).sub
        ((hkX.norm.pow_const 2).div_const 2)).exp).ennreal_ofReal
    unfold bridgePartition PathLaws.brownianBridgeLaw
    rw [ProbabilityMeasure.toMeasure_map]
    exact lintegral_map hw (PathLaws.measurable_brownianBridgePath hT z z')
  have heq : bridgePartition b V φ ε s T hT ν x y =ᵐ[P]
      bridgePartition b W φ ε s T hT ν x' y' := by
    filter_upwards [hpairs] with ω hω
    rw [he V hV.1 x y ω, he W _hW.1 x' y' ω]
    apply lintegral_congr_ae
    filter_upwards [hω] with w hw
    -- Isometry also preserves the Wick normalization for this very same path.
    have hn : ‖k' w‖ = ‖k w‖ :=
      (congrArg norm (hkernel w)).symm.trans (U.norm_map (k w))
    change ENNReal.ofReal (Real.exp
      (GaussianAnalysis.basisSeriesRepresentative b V (k w) ω - ‖k w‖ ^ 2 / 2)) =
      ENNReal.ofReal (Real.exp
        (GaussianAnalysis.basisSeriesRepresentative b W (k' w) ω - ‖k' w‖ ^ 2 / 2))
    rw [hw, hn]
  exact hlaw.trans (IdentDistrib.of_ae_eq hlaw.aemeasurable_snd heq)

end KPZInvariance
