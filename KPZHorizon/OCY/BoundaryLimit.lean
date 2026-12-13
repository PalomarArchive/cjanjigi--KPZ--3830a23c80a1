module

public import KPZHorizon.OCY.BoundaryProductIntegrals
public import KPZHorizon.OCY.BoundaryWeightedMass
public import KPZHorizon.OCY.BoundaryInitialData
public import KPZHorizon.OCY.BoundaryKernelMean
public import KPZHorizon.SHE.GreenLaw
public import GreensCDRP.SHE.SolutionFromDataAux
public import GreensCDRP.Chaos.Positivity.Positive
public import KPZHorizon.Frozen.OCY.BoundaryLimit.ScaledOcyBoundaryValue

/-! Boundary convergence for fixed OCY and Green witnesses, H `lem:L1conv_bd`,
with the separate independence premises of KH-E51. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

private theorem boundary_l1_of_squared_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : ℕ+ → Ω → ℝ}
    (hm : ∀ N, AEStronglyMeasurable (D N) P)
    (hi : ∀ N, Integrable (fun ω => |D N ω| ^ 2) P)
    (ht : Tendsto (fun N => ∫ ω, |D N ω| ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ ω, |D N ω| ∂P) atTop (𝓝 0) := by
  -- Cauchy–Schwarz against the constant one on the probability space.
  have hb (N : ℕ+) : (∫ ω, |D N ω| ∂P) ≤
      Real.sqrt (∫ ω, |D N ω| ^ 2 ∂P) := by
    have hD : MemLp (D N) 2 P :=
      (memLp_two_iff_integrable_sq (hm N)).mpr (by simpa only [sq_abs] using hi N)
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := P)
      (f := D N) (g := fun _ : Ω => (1 : ℝ)) Real.HolderConjugate.two_two
      (by simpa only [ENNReal.ofReal_ofNat] using hD)
      (by simpa only [ENNReal.ofReal_ofNat] using
        (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 P))
    simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two,
      integral_const, probReal_univ, one_smul, Real.one_rpow,
      ← Real.sqrt_eq_rpow, one_pow, Real.sqrt_one] using h
  exact squeeze_zero (fun N => integral_nonneg fun _ => abs_nonneg _) hb
    (by simpa only [Real.sqrt_zero] using ht.sqrt)

/-- H `lem:L1conv_bd`, `ZZf8`, KH-E51: on fixed Brownian and Green witnesses,
the positive boundary integrals converge in L¹. No strip realization is needed. -/
theorem ocy_boundary_l1_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : ℝ) (hβ : 0 < β)
    (βN : ℕ+ → InverseTemperature) (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ))
    (hBmeas : ∀ N r, Measurable (B N r))
    (hB : ∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P)
    (hBind : ∀ N, iIndepFun (B N) P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZm : Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      GreensCDRP.sheGreen (Z q.2) β q.1))
    (hBm : ∀ N : ℕ+, Measurable
      (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1))
    (hL2 : ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
      (∀ N : ℕ+, Integrable (fun ω =>
        |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
          GreensCDRP.sheGreen (Z ω) β p| ^ 2) P) ∧
      Tendsto (fun N : ℕ+ => ∫ ω,
        |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
          GreensCDRP.sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0))
    (f : Ω → ℝ → ℝ) (hf : Measurable (Function.uncurry f))
    (hfpos : ∀ ω x, 0 < f ω x) (hfg : boundary_mean_growth P f)
    (hindN : ∀ N : ℕ+, IndepFun f (fun ω p =>
      scaledOcyKernel (fun r => B N r ω) (βN N) N p) P)
    (hindZ : IndepFun f (fun ω => GreensCDRP.sheGreen (Z ω) β) P)
    (t y : ℝ) (ht : 0 < t) :
    ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → ℝ, ∃ V : Ω → ℝ,
      (∀ N : ℕ+, AEMeasurable (U N) P) ∧ Integrable V P ∧
      (∀ᵐ ω ∂P, GreensCDRP.she_solution_value (Z ω) β 0 t y ht (f ω) (V ω)) ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N →
        scaled_ocy_boundary_value (fun r => B N r ω) (βN N) N t y ht (f ω) (U N ω)) ∧
      (∀ N : ℕ+, N₀ ≤ N → Integrable (U N) P ∧
        Integrable (fun ω => |U N ω - V ω|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ ω, |U N ω - V ω| ∂P) atTop (𝓝 0) := by
  let p (x : ℝ) : ↥GreensCDRP.strictTimeOrderedQuadruples := ⟨(0, x, t, y), ht⟩
  let K (ω : Ω) (x : ℝ) := GreensCDRP.sheGreen (Z ω) β (p x)
  let KN (N : ℕ+) (ω : Ω) (x : ℝ) :=
    scaledOcyKernel (fun r => B N r ω) (βN N) N (p x)
  -- Restrict the joint readouts to the initial spatial coordinate.
  have hpm : Measurable (fun q : Ω × ℝ => (p q.2, q.1)) := by
    dsimp only [p]
    fun_prop
  have hKm : Measurable (Function.uncurry K) := hZm.comp hpm
  have hKNm (N : ℕ+) : Measurable (Function.uncurry (KN N)) := (hBm N).comp hpm
  -- Evaluation preserves each independence premise separately.
  have hind (x : ℝ) : IndepFun (fun ω => f ω x) (fun ω => K ω x) P :=
    hindZ.comp (measurable_pi_apply x)
      (ContinuousMap.measurable_eval (p x))
  have hindn (N : ℕ+) (x : ℝ) : IndepFun (fun ω => f ω x) (fun ω => KN N ω x) P :=
    (hindN N).comp (measurable_pi_apply x) (measurable_pi_apply (p x))
  have hgreen (x : ℝ) := GreenLaw.first_moment P W hW Z hZ β hβ 0 x t y ht
  have hpre (N : ℕ+) (x : ℝ) :=
    scaled_ocy_kernel_integral P (B N) (hBmeas N) (hB N) (hBind N) N (βN N) t y x ht
  have hpositive := GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ
  have hKpos : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < K ω x := by
    filter_upwards [hpositive] with ω hω x
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _)
      (hω 0 x t y β ht.le)
  have hK0 (x : ℝ) : ∀ᵐ ω ∂P, 0 ≤ K ω x := hKpos.mono fun _ h => (h x).le
  have hKN0 (N : ℕ+) (x : ℝ) : ∀ᵐ ω ∂P, 0 ≤ KN N ω x :=
    ae_of_all _ fun ω => scaled_ocy_kernel_nonneg _ _ _ _
  have hconv (x : ℝ) : Tendsto (fun N => ∫ ω, |KN N ω x - K ω x| ∂P) atTop (𝓝 0) :=
    boundary_l1_of_squared_integral P
      (fun N => (((hKNm N).comp (measurable_id.prodMk measurable_const)).sub
        (hKm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (hL2 (p x)).1 (hL2 (p x)).2
  obtain ⟨α, hα, hmean⟩ := hfg
  have hmass := boundary_weighted_poisson_mass t y α ht hα
  have hmeanK (x : ℝ) : (∫ ω, K ω x ∂P) = GreensCDRP.heat t (y - x) := by
    simpa only [sub_zero] using (hgreen x).2
  have hmeanN (N : ℕ+) (x : ℝ) : (∫ ω, KN N ω x ∂P) = pN N t y 0 x := (hpre N x).2
  -- KH-E51: the accepted transfer truncates f and uses the two exact mean kernels.
  have htransfer := boundary_product_l1_tendsto hf hKm hKNm hfpos
    (fun x => (hmean x).1) (fun x => (hgreen x).1) (fun N x => (hpre N x).1)
    hK0 hKN0 hind hindn hconv α hα (fun x => (hmean x).2)
    (by simpa only [hmeanK] using hmass.1)
    (by simpa only [hmeanN] using hmass.2.1)
    (by simpa only [hmeanK, hmeanN] using hmass.2.2)
  let U (N : ℕ+) (ω : Ω) := ∫ x, f ω x * KN N ω x
  let V (ω : Ω) := ∫ x, f ω x * K ω x
  obtain ⟨hUm, hVi, hsp, hevent, hlimit⟩ := htransfer
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  refine ⟨N₀, U, V, fun N => (hUm N).aemeasurable, hVi, ?_, ?_,
    fun N hN => (hN₀ N hN).2, hlimit⟩
  · -- Product integrability and global Green positivity give the exact SHE value.
    filter_upwards [ae_she_initial_data_of_boundary_mean_growth P f hf hfpos
      ⟨α, hα, hmean⟩, hsp, hpositive] with ω hdata hprod hp
    have hgi : Integrable (fun x => GreensCDRP.greenFunction (Z ω) β 0 x t y ht)
        (volume.withDensity (fun x => ENNReal.ofReal (f ω x))) :=
      (GreensCDRP.she_initial_data_integrable_withDensity_iff (f ω) hdata _).mpr
        (by simpa only [K, p, GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm] using hprod)
    have hnonneg (x : ℝ) : 0 ≤ GreensCDRP.greenFunction (Z ω) β 0 x t y ht :=
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _)
        (hp 0 x t y β ht.le)).le
    have hfin : GreensCDRP.superposition (Z ω) β 0 t y ht
        (volume.withDensity (fun x => ENNReal.ofReal (f ω x))) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)).mp hgi.2
    have hv := GreensCDRP.she_solution_value_of_pos_finite (Z ω) β 0 t y ht
      (f ω) hdata (fun x => hp 0 x t y β ht.le) hfin
    have heq : (GreensCDRP.superposition (Z ω) β 0 t y ht
        (volume.withDensity (fun x => ENNReal.ofReal (f ω x)))).toReal = V ω := by
      simpa only [V, K, p, GreensCDRP.sheGreen, ContinuousMap.coe_mk, mul_comm]
        using hv.2.2.2.2.2.2
    rwa [heq] at hv
  · -- Countability gives one event for every index beyond the chosen cutoff.
    have hall : ∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N →
        Integrable (fun x => f ω x * KN N ω x) := by
      apply ae_all_iff.mpr
      intro N
      by_cases hN : N₀ ≤ N
      · exact (hN₀ N hN).1.mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => False.elim (hN h)
    filter_upwards [hall] with ω hω N hN
    refine ⟨(hω N hN).integrableOn, ?_⟩
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      dsimp only [KN, p]
      rw [scaled_ocy_kernel_eq_zero _ _ N t y x ht (lt_of_not_ge hx), mul_zero])).symm

end KPZHorizon

end
