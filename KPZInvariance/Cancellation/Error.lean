module

public import KPZInvariance.Cancellation.ErrorAux
public import KPZInvariance.FourPath.DriftUniform

@[expose] public section

/-! The stopped product, numerator and normalized error bounds of [BI-4.8]. -/

open MeasureTheory ProbabilityTheory Set PathLaws GaussianAnalysis
open scoped NNReal ENNReal Topology

universe u v

local notation "W₄" => Fin 4 → C(ℝ≥0, ℝ)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₂(" T ")" => C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)

namespace KPZInvariance

open ErrorAux
/-- A bounded drift difference factors out of the stopped occupation
integral, with its literal integrability justification; [BI-4.8]. -/
theorem stopped_drift_abs_le {T : ℝ≥0} (r : {f : ℝ → ℝ // ContDiff ℝ 2 f}) (d u : C(Iic T, ℝ)) (σ : Iic T) (τ : {v : Iic T // σ ≤ v}) {a : ℝ}
    (hu : ∀ v : Iic T, |u v| ≤ a) (hn : ∀ v : Iic T, 0 ≤ deriv r.1 (d v)) : |stoppedDriftFunctional r d u σ τ| ≤
      a * ∫ v : Iic T in Ioc σ τ.1, deriv r.1 (d v) ∂occupationTimeMeasure T := by
  have hi := stoppedDriftFunctional_integrable_provider r d u σ τ
  have hR : Integrable (fun v : Iic T => deriv r.1 (d v)) ((occupationTimeMeasure T).restrict (Ioc σ τ.1)) :=
    ((((r.2.continuous_deriv (by norm_num)).comp d.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).restrict
  change |∫ v : Iic T in Ioc σ τ.1, deriv r.1 (d v) * u v ∂occupationTimeMeasure T| ≤ _
  calc
    _ ≤ ∫ v : Iic T in Ioc σ τ.1, |deriv r.1 (d v) * u v| ∂occupationTimeMeasure T := abs_integral_le_integral_abs
    _ ≤ ∫ v : Iic T in Ioc σ τ.1, a * deriv r.1 (d v) ∂occupationTimeMeasure T := by
      apply integral_mono hi.abs (hR.const_mul a)
      intro v
      change |deriv r.1 (d v) * u v| ≤ a * deriv r.1 (d v)
      rw [abs_mul, abs_of_nonneg (hn v), mul_comm a]
      exact mul_le_mul_of_nonneg_left (hu v) (hn v)
    _ = _ := integral_const_mul _ _
/-- P9's reference occupation bounds on K8's actual stopped pairs,
uniformly over the two coordinate choices and starts; [BI-4.7], [BI-4.8]. -/
theorem preMeetingOccupation_reference_bounds (φ : RealMollifier) (p : ℝ) (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (ν : StandardWienerLaw)
      (x : E₄) (i j : Fin 4), i ≠ j →
      let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure);
      let pair := fun w => (fourReferencePaths T x w i, fourReferencePaths T x w j);
      MemLp (fun w => (preMeetingOccupation φ ε 1 (pair w)).toReal) (ENNReal.ofReal p) μ ∧
      MemLp (fun w => (preMeetingOccupation φ ε 2 (pair w)).toReal) (ENNReal.ofReal p) μ ∧ eLpNorm (fun w => (preMeetingOccupation φ ε 1 (pair w)).toReal)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * ε.1) ∧ eLpNorm (fun w => (preMeetingOccupation φ ε 2 (pair w)).toReal) (ENNReal.ofReal p) μ ≤ C := by
  obtain ⟨A, K, hparam⟩ := covariance_occupation_parameters φ
  obtain ⟨C, hC⟩ := reference_occupation_bounds p hp A K
  refine ⟨C, ?_⟩
  intro ε T ν x i j hij
  let V : ℝ → ℝ≥0 := fun z => ⟨φ.covariance ε z, (φ.covariance_properties_provider ε).2.2.1 z⟩
  obtain ⟨hm, hmass, hs, hb⟩ := hparam ε
  have hs' : ∀ z, (A : ℝ) * ↑ε.1.toNNReal < |z| → V z = 0 := by
    simpa only [Real.coe_toNNReal _ ε.2.le] using hs
  obtain ⟨hf, hl1, hl2, hn1, hn2⟩ := hC ν ε.1.toNNReal (Real.toNNReal_pos.mpr ε.2) V hm hmass hs' hb T x i j hij
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let pair := fun w => (fourReferencePaths T x w i, fourReferencePaths T x w j)
  have mpair : Measurable pair := ((measurable_segment T (x i)).comp (measurable_pi_apply i)).prodMk ((measurable_segment T (x j)).comp (measurable_pi_apply j))
  have hmO (n) : AEStronglyMeasurable (fun w => (preMeetingOccupation φ ε n (pair w)).toReal) μ :=
    ((preMeetingOccupation_measurable φ ε T n).comp mpair).ennreal_toReal.aestronglyMeasurable
  have hdom (n : ℕ) (hn : n = 1 ∨ n = 2) (w) : ‖(preMeetingOccupation φ ε n (pair w)).toReal‖ ≤ ‖(intervalPotentialOccupation (fun z => V z ^ n)
          (fun t (w : W₄) => (x j + w j t) - (x i + w i t))
          (fun _ => 0) (hittingBtwn (fun t (w : W₄) => (x j + w j t) - (x i + w i t)) {0} 0 T) w).toReal‖ := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    apply ENNReal.toReal_mono
    · rcases hn with rfl | rfl
      · exact (hf w).1
      · exact (hf w).2
    · exact preMeetingOccupation_le_reference φ ε T x i j n w
  refine ⟨hl1.mono (hmO 1) (Filter.Eventually.of_forall (hdom 1 (Or.inl rfl))), hl2.mono (hmO 2) (Filter.Eventually.of_forall (hdom 2 (Or.inr rfl))), ?_, ?_⟩
  · exact (eLpNorm_mono_ae (hmO 1) (Filter.Eventually.of_forall (hdom 1 (Or.inl rfl)))).trans (hn1.trans_eq (by
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        exact congrArg (fun z : ℝ => C * z) (Real.coe_toNNReal _ ε.2.le)))
  · exact (eLpNorm_mono_ae (hmO 2) (Filter.Eventually.of_forall (hdom 2 (Or.inr rfl)))).trans hn2
/-- Transfer P9's occupation bounds through the actual four-path density.
The powers one and two are O_j and O'_j; all finite real orders are allowed.
The same constant works for both disjoint pairs and all starts; [BI-4.8]. -/
theorem fourPath_gibbs_occupation_moments_provider (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 → ∃ D : SmoothFeynmanKacData (Fin 4), (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧ ∀ (ν : StandardWienerLaw) (x : E₄),
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure); ∃ hH : 0 < feynmanKac μ D T x ∧ feynmanKac μ D T x ≠ ∞,
            let Q := feynmanKacTilt μ D T ⟨x, hH⟩;
            let pair := fun (j : Fin 2) w =>
              (fourReferencePaths T x w (fourPathPair j 0), fourReferencePaths T x w (fourPathPair j 1)); IsProbabilityMeasure Q ∧ ∀ j : Fin 2,
              (∀ w, preMeetingOccupation φ ε 1 (pair j w) ≠ ∞ ∧ preMeetingOccupation φ ε 2 (pair j w) ≠ ∞) ∧
              MemLp (fun w => (preMeetingOccupation φ ε 1 (pair j w)).toReal) (ENNReal.ofReal p) Q ∧
              MemLp (fun w => (preMeetingOccupation φ ε 2 (pair j w)).toReal) (ENNReal.ofReal p) Q ∧
              eLpNorm (fun w => (preMeetingOccupation φ ε 1 (pair j w)).toReal) (ENNReal.ofReal p) Q ≤ ENNReal.ofReal (C * Real.exp (C * ∑ i, |x i|) * ε.1) ∧
              eLpNorm (fun w => (preMeetingOccupation φ ε 2 (pair j w)).toReal) (ENNReal.ofReal p) Q ≤ ENNReal.ofReal (C * Real.exp (C * ∑ i, |x i|)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨R, hR, hdensity⟩ := fourPath_gibbs_density_moment_provider T hT φ 2 (by norm_num)
  obtain ⟨B, hreference⟩ := preMeetingOccupation_reference_bounds φ (2 * p) (by linarith only [hp])
  let C := max 2 ((R + 1) * B) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC2 : 2 ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCB : (R + 1) * B ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨data, hV, hG, hD⟩ := hdensity ε hε
  refine ⟨data, hV, hG, ?_⟩
  intro ν x
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  obtain ⟨_, hH, _, hQ, _, _, hlρ, hnρ⟩ := hD ν x
  simp only [ENNReal.ofReal_ofNat] at hlρ hnρ
  let ρ := fourPathGibbsDensity μ data T ⟨x, hH⟩
  have hρpos (w) : 0 ≤ ρ w := div_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
  let S := ∑ i : Fin 4, |x i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : 1 ≤ (R + 1) * Real.exp (2 * S) := by
    have he := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS)
    nlinarith only [he, hR]
  have hroot : eLpNorm ρ 2 μ ^ (1 / p) ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) := by
    have hlarge : eLpNorm ρ 2 μ ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) := hnρ.trans (ENNReal.ofReal_le_ofReal (by
        nlinarith only [Real.exp_nonneg (2 * S)]))
    calc
      _ ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) ^ (1 / p) := ENNReal.rpow_le_rpow hlarge (by positivity)
      _ = ENNReal.ofReal (((R + 1) * Real.exp (2 * S)) ^ (1 / p)) := ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans ha) (by positivity)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le ha ((div_le_one hp0).mpr hp))
  have hbase : ((R + 1) * Real.exp (2 * S)) * B ≤ C * Real.exp (C * S) := by
    calc
      _ = ((R + 1) * B) * Real.exp (2 * S) := by ring
      _ ≤ C * Real.exp (C * S) := mul_le_mul hCB (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC2 hS)) (Real.exp_nonneg _) hC.le
  refine ⟨hH, hQ, ?_⟩
  intro j
  have hij : fourPathPair j 0 ≠ fourPathPair j 1 := by
    intro he
    have hv := congrArg Fin.val he
    dsimp only [fourPathPair] at hv
    omega
  obtain ⟨hl1, hl2, hn1, hn2⟩ := hreference ε T ν x _ _ hij
  have ht1 := density_norm_transfer p hp0 hlρ hρpos hl1
  have ht2 := density_norm_transfer p hp0 hlρ hρpos hl2
  refine ⟨fun w => ⟨(preMeetingOccupation_real_formula_provider φ ε 1 _).2.1, (preMeetingOccupation_real_formula_provider φ ε 2 _).2.1⟩, ht1.1, ht2.1, ?_, ?_⟩
  · apply ht1.2.trans
    calc
      _ ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) * ENNReal.ofReal (B * ε.1) := mul_le_mul' hroot hn1
      _ = ENNReal.ofReal ((((R + 1) * Real.exp (2 * S)) * B) * ε.1) := by
        rw [← ENNReal.ofReal_mul (zero_le_one.trans ha)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbase ε.2.le)
  · apply ht2.2.trans
    calc
      _ ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) * (B : ℝ≥0∞) := mul_le_mul' hroot hn2
      _ = ENNReal.ofReal (((R + 1) * Real.exp (2 * S)) * B) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (zero_le_one.trans ha)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbase

namespace ErrorWork
/-- The density bound holds for every smooth-data witness of the same
four-path coefficients, including K10's witness; [BI-4.8]. -/
theorem density_for_data (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) : ∃ R : ℝ, 0 < R ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 → ∀ D : SmoothFeynmanKacData (Fin 4),
      (∀ y, D.potential y = fourPathPotential φ ε y) → (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) → ∀ (ν : StandardWienerLaw) (x : E₄)
        (hH : 0 < feynmanKac (Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)) D T x ∧ feynmanKac (Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)) D T x ≠ ∞),
        let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure);
        let ρ := fourPathGibbsDensity μ D T ⟨x, hH⟩; MemLp ρ 2 μ ∧ eLpNorm ρ 2 μ ≤ ENNReal.ofReal (R * Real.exp (2 * ∑ i, |x i|)) := by
  obtain ⟨R, hR, hbound⟩ := fourPath_gibbs_density_moment_provider T hT φ 2 (by norm_num)
  refine ⟨R, hR, ?_⟩
  intro ε hε data hV hG ν x hH
  obtain ⟨E, hVE, hGE, hE⟩ := hbound ε hε
  obtain ⟨_, hHE, _, _, _, _, hLp, hn⟩ := hE ν x
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  have hW := weight_congr (fun y => (hV y).trans (hVE y).symm) (fun y => (hG y).trans (hGE y).symm) T x
  have hP := partition_congr (fun y => (hV y).trans (hVE y).symm) (fun y => (hG y).trans (hGE y).symm) μ T
  have hρ : fourPathGibbsDensity μ data T ⟨x, hH⟩ = fourPathGibbsDensity μ E T ⟨x, hHE⟩ := by
    funext w
    change feynmanKacWeight data T x w / (feynmanKac μ data T x).toReal = feynmanKacWeight E T x w / (feynmanKac μ E T x).toReal
    rw [hW, hP]
  dsimp only
  rw [hρ]
  simpa only [ENNReal.ofReal_ofNat] using And.intro hLp hn
/-- P9's transferred bracket estimate is independent of the selected
smooth-data witness; [BI-4.8]. -/
theorem occupation_two_for_data (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) : ∃ B : ℝ, 0 < B ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      ∀ D : SmoothFeynmanKacData (Fin 4), (∀ y, D.potential y = fourPathPotential φ ε y) → (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) →
      ∀ (ν : StandardWienerLaw) (x : E₄) (hH : 0 < feynmanKac (Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)) D T x ∧
          feynmanKac (Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)) D T x ≠ ∞),
        let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure);
        let Q := feynmanKacTilt μ D T ⟨x, hH⟩; ∀ j : Fin 2,
          let O := fun w => (preMeetingOccupation φ ε 2 (fourReferencePaths T x w (fourPathPair j 0), fourReferencePaths T x w (fourPathPair j 1))).toReal;
          Integrable O Q ∧ (∫ w, O w ∂Q) ≤ B * Real.exp (B * ∑ i, |x i|) := by
  obtain ⟨B, hB, hbound⟩ := fourPath_gibbs_occupation_moments_provider T hT φ 1 le_rfl
  refine ⟨B, hB, ?_⟩
  intro ε hε data hV hG ν x hH
  obtain ⟨E, hVE, hGE, hE⟩ := hbound ε hε
  obtain ⟨hHE, _, hj⟩ := hE ν x
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  have hW := weight_congr (fun y => (hV y).trans (hVE y).symm) (fun y => (hG y).trans (hGE y).symm) T x
  have hP := partition_congr (fun y => (hV y).trans (hVE y).symm) (fun y => (hG y).trans (hGE y).symm) μ T
  have hQ : feynmanKacTilt μ data T ⟨x, hH⟩ = feynmanKacTilt μ E T ⟨x, hHE⟩ := by
    unfold feynmanKacTilt
    simp only [hW, hP]
  dsimp only
  rw [hQ]
  intro j
  obtain ⟨_, _, hLp, _, hn⟩ := hj j
  simp only [ENNReal.ofReal_one] at hLp hn
  have hi := memLp_one_iff_integrable.mp hLp
  refine ⟨hi, ?_⟩
  have he := hLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at he
  rw [he] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn

end ErrorWork

open ErrorWork
/-- The stopped drift and martingale product estimates of [BI-4.8]. -/
theorem fourPath_preMeeting_product_bounds_provider (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) : ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      ∃ D : SmoothFeynmanKacData (Fin 4), (∀ y, D.potential y = fourPathPotential φ ε y) ∧ (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        ∀ ν : StandardWienerLaw,
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure); ∃ hProfile : ∀ q : Iic T, ∀ y : E₄, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞,
          ∀ x : E₄,
            let Q := feynmanKacTilt μ D T ⟨x, hProfile ⟨T, le_rfl⟩ x⟩; ∃ U : (W₄) → C(Iic T, E₄), (∀ w, ∀ v : Iic T, U w v = fourPathLogDrift μ D
                ⟨T - v.1, hProfile ⟨T - v.1, by
                  change T - v.1 ≤ T
                  exact tsub_le_self⟩⟩ (x + brownianVectorEval v.1 w)) ∧
              let pair := fun (j : Fin 2) w =>
                (fourReferencePaths T x w (fourPathPair j 0), fourReferencePaths T x w (fourPathPair j 1));
              let σ := fun j w => supportEntryStop φ ε (pair j w);
              let τ := fun j w => firstMeetingStop (pair j w);
              let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} := ⟨φ.covariancePrimitive ε, (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩;
              let A := fun j w => stoppedDriftFunctional r (fourPathDifference x w j) (fourPathDriftDifference (U w) j) (σ j w)
                ⟨τ j w, supportEntryStop_le_firstMeetingStop φ ε (pair j w)⟩; ∃ M : Fin 2 → (W₄) → ℝ, IsProbabilityMeasure Q ∧
                (∀ᵐ w ∂Q, ∀ j, preMeetingJ φ ε (pair j w) = A j w + M j w) ∧ (∀ j, MemLp (A j) 2 Q ∧ MemLp (M j) 2 Q ∧ Integrable (fun w => (A j w) ^ 2) Q ∧
                  Integrable (fun w => (M j w) ^ 2) Q ∧ Integrable (fun w => (preMeetingOccupation φ ε 2 (pair j w)).toReal) Q ∧ (∫ w, (M j w) ^ 2 ∂Q) =
                    2 * ∫ w, (preMeetingOccupation φ ε 2 (pair j w)).toReal ∂Q ∧ (∫ w, (A j w) ^ 2 ∂Q) ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 ^ 2 ∧
                  (∫ w, (M j w) ^ 2 ∂Q) ≤ C * Real.exp (C * ∑ i, |x i|)) ∧ Integrable (fun w => M 0 w * M 1 w) Q ∧ (∫ w, M 0 w * M 1 w ∂Q) = 0 ∧
                Integrable (fun w => A 0 w * A 1 w) Q ∧ |∫ w, A 0 w * A 1 w ∂Q| ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 ^ 2 ∧
                Integrable (fun w => A 0 w * M 1 w) Q ∧ |∫ w, A 0 w * M 1 w ∂Q| ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 ∧ Integrable (fun w => M 0 w * A 1 w) Q ∧
                |∫ w, M 0 w * A 1 w ∂Q| ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 := by
  obtain ⟨K, hK, hDrift⟩ := fourPath_uniform_drift_bound_provider T hT φ
  obtain ⟨R, hR, hDensity⟩ := density_for_data T hT φ
  obtain ⟨Emax, hEmax, hMaximum⟩ := fourPath_reference_maximum_moment_provider T hT 2 8 (by norm_num) (by norm_num)
  obtain ⟨Omax, hOccupation⟩ := preMeetingOccupation_reference_bounds φ 8 (by norm_num)
  obtain ⟨B, hB, hBracket⟩ := occupation_two_for_data T hT φ
  let L := 2 * K * (R + 1) * Emax * Omax
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let C := max 8 (max B (max (L ^ 2) (2 * B))) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hmax : max 8 (max B (max (L ^ 2) (2 * B))) ≤ C := le_add_of_nonneg_right zero_le_one
  have hC8 : 8 ≤ C := (le_max_left _ _).trans hmax
  have hrest : max B (max (L ^ 2) (2 * B)) ≤ C := (le_max_right _ _).trans hmax
  have hCB : B ≤ C := (le_max_left _ _).trans hrest
  have hCL : L ^ 2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hrest)
  have hC2B : 2 * B ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
  refine ⟨C, hC, ?_⟩
  intro ε hε
  -- K10 supplies the literal drift and stopped martingale witnesses.
  obtain ⟨data, hV, hG, _, _, hGibbs⟩ := fourPath_gibbs_stopped_product_provider φ ε hε
  obtain ⟨data', hV', hG', _, _, hD'⟩ := hDrift ε hε
  refine ⟨data, hV, hG, ?_⟩
  intro ν
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let ℱ := brownianVectorNaturalFiltration (ι := Fin 4)
  have hBrown := isBrownianVectorOn_pi_provider (fun _ : Fin 4 => ν.1) (fun _ => ν.2) T
  obtain ⟨hProfile, _, _, hGibbsAtStart⟩ := hGibbs μ ℱ T hT hBrown
  refine ⟨hProfile, ?_⟩
  intro x
  obtain ⟨hZ, _, _, hQ, _, _, _L, U, _, hU, _, _, _, _, _, hβ, hStopped⟩ := hGibbsAtStart x
  let Q := feynmanKacTilt μ data T ⟨x, hProfile ⟨T, le_rfl⟩ x⟩
  let pair := fun (j : Fin 2) w => (fourReferencePaths T x w (fourPathPair j 0), fourReferencePaths T x w (fourPathPair j 1))
  let σ := fun j w => supportEntryStop φ ε (pair j w)
  let τ := fun j w => firstMeetingStop (pair j w)
  have hστ : ∀ j w, σ j w ≤ τ j w := fun j w => supportEntryStop_le_firstMeetingStop φ ε (pair j w)
  -- Both stops are closed-target hits in the full four-coordinate filtration.
  have hstops (j : Fin 2) (S : Set ℝ) (hS : IsClosed S) : IsStoppingTime ℱ (fun w => ((hittingBtwn (fun (u : ℝ≥0) (w : W₄) =>
          (x (fourPathPair j 1) + w (fourPathPair j 1) (min u T)) -
          (x (fourPathPair j 0) + w (fourPathPair j 0) (min u T))) S 0 T w : ℝ≥0) : WithTop ℝ≥0)) := by
    apply isStoppingTime_hittingBtwn_of_continuous_provider ℱ _ S T hS
    · intro w
      fun_prop
    · intro u
      have hm (i : Fin 4) : Measurable[ℱ u] (fun w => w i (min u T)) := by
        have h := ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin 4 → ℝ))).comp (hBrown.adapted ⟨min u T, min_le_right _ _⟩)
        exact h.mono (ℱ.mono (min_le_left _ _)) le_rfl
      exact (measurable_const.add (hm _)).sub (measurable_const.add (hm _))
  have hσ : ∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0)) := fun j => hstops j _ isClosed_closure
  have hτ : ∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0)) := fun j => hstops j {0} isClosed_singleton
  obtain ⟨_f, _I, M, _, _, _, _, _, hLp, hJM, _, hMsq, hMMint, hMMzero, _, _, _, _⟩ := hStopped σ τ hσ hτ hστ
  let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} := ⟨φ.covariancePrimitive ε, (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
  let A := fun j w => stoppedDriftFunctional r (fourPathDifference x w j) (fourPathDriftDifference (U w) j) (σ j w) ⟨τ j w, hστ j w⟩
  have hd (j w) : pathDifference (pair j w).1 (pair j w).2 = fourPathDifference x w j := by
    apply ContinuousMap.ext
    intro v
    rfl
  have hr : deriv r.1 = φ.covariance ε :=
    funext (fun z => ((φ.covariancePrimitive_properties_provider ε).2.2.2.1 z).deriv)
  have hPartition (q : ℝ≥0) : feynmanKac μ data q = feynmanKac μ data' q := partition_congr (fun y => (hV y).trans (hV' y).symm)
      (fun y => (hG y).trans (hG' y).symm) μ q
  -- K11B bounds this same literal gradient at every remaining time.
  have hUbound (w) (v : Iic T) : ‖U w v‖ ≤ K * Real.exp (2 * pathL1Max T (fun i => x i) w) := by
    rw [hU w v]
    change ‖gradient (fun y => Real.log (feynmanKac μ data (T - v.1) y).toReal) (x + brownianVectorEval v.1 w)‖ ≤ _
    rw [hPartition]
    obtain ⟨_, _, _, _, _, _, _, hg⟩ := (hD' μ ℱ hBrown (T - v.1) tsub_le_self).2 (x + brownianVectorEval v.1 w)
    apply hg.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact (pathL1Max_le_iff_provider T (fun i => x i) w _).mp le_rfl v.1 v.2
  -- Pull the density, maximum and occupation norms onto K10's data witness.
  obtain ⟨hρLp, hρnorm⟩ := hDensity ε hε data hV hG ν x (hProfile ⟨T, le_rfl⟩ x)
  let ρ := fourPathGibbsDensity μ data T ⟨x, hProfile ⟨T, le_rfl⟩ x⟩
  have hρpos (w) : 0 ≤ ρ w := div_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨hELp, hEnorm⟩ := hMaximum ν x
  simp only [ENNReal.ofReal_ofNat] at hELp hEnorm
  let S := ∑ i : Fin 4, |x i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hρroot : eLpNorm ρ 2 μ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) := by
    have ha : 1 ≤ (R + 1) * Real.exp (2 * S) := by
      have he := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS)
      nlinarith only [hR, he]
    calc
      _ ≤ ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (hρnorm.trans (ENNReal.ofReal_le_ofReal (by
          nlinarith only [Real.exp_nonneg (2 * S)]))) (by norm_num)
      _ = ENNReal.ofReal (((R + 1) * Real.exp (2 * S)) ^ (1 / 2 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans ha) (by norm_num)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le ha (by norm_num))
  have hAint (j) : Integrable (fun w => A j w ^ 2) Q := (hLp j).1.integrable_sq
  have hA_bound (j : Fin 2) : (∫ w, A j w ^ 2 ∂Q) ≤ C * Real.exp (C * S) * ε.1 ^ 2 := by
    have hij : fourPathPair j 0 ≠ fourPathPair j 1 := by
      intro he
      have hv := congrArg Fin.val he
      dsimp only [fourPathPair] at hv
      omega
    obtain ⟨hOLp, _, hOnorm, _⟩ := hOccupation ε T ν x _ _ hij
    simp only [ENNReal.ofReal_ofNat] at hOLp hOnorm
    let O := fun w => (preMeetingOccupation φ ε 1 (pair j w)).toReal
    let E := fun w => Real.exp (2 * pathL1Max T (fun i => x i) w)
    have hdom (w) : ‖A j w‖ ≤ (2 * K) * ‖E w * O w‖ := by
      have hu (v : Iic T) : |fourPathDriftDifference (U w) j v| ≤ 2 * K * E w := by
        change |U w v (fourPathPair j 1) - U w v (fourPathPair j 0)| ≤ _
        have h1 := PiLp.norm_apply_le (U w v) (fourPathPair j 1)
        have h0 := PiLp.norm_apply_le (U w v) (fourPathPair j 0)
        rw [Real.norm_eq_abs] at h1 h0
        have ht := hUbound w v
        change |U w v (fourPathPair j 1) - U w v (fourPathPair j 0)| ≤ 2 * K * Real.exp (2 * pathL1Max T (fun i => x i) w)
        linarith only [abs_sub (U w v (fourPathPair j 1)) (U w v (fourPathPair j 0)), h1, h0, ht]
      have hb := stopped_drift_abs_le r (fourPathDifference x w j) (fourPathDriftDifference (U w) j) (σ j w) ⟨τ j w, hστ j w⟩ hu
        (fun v => by rw [hr]; exact (φ.covariance_properties_provider ε).2.2.1 _)
      have ho := (preMeetingOccupation_real_formula_provider φ ε 1 (pair j w)).2.2
      simp only [pow_one, hd] at ho
      rw [hr, ← ho] at hb
      simpa only [A, E, O, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg), mul_assoc] using hb
    have hnorm := dominated_drift_norm hρLp hρpos hELp hOLp (hLp j).1.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
    have hnorm' : eLpNorm (A j) 2 Q ≤ ENNReal.ofReal (L * Real.exp (4 * S) * ε.1) := by
      apply hnorm.trans
      calc
        _ ≤ ENNReal.ofReal (2 * K) * ENNReal.ofReal ((R + 1) * Real.exp (2 * S)) * ENNReal.ofReal (Emax * Real.exp (2 * S)) * ENNReal.ofReal (Omax * ε.1) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hρroot) hEnorm) hOnorm
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [L]
          rw [show 4 * S = 2 * S + 2 * S by ring, Real.exp_add]
          ring
    have hsquare := square_integral_le_of_norm (hLp j).1 (mul_nonneg (mul_nonneg hL (Real.exp_nonneg _)) ε.2.le) hnorm'
    have he : Real.exp (4 * S) ^ 2 = Real.exp (8 * S) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      _ ≤ (L * Real.exp (4 * S) * ε.1) ^ 2 := hsquare
      _ = (L ^ 2 * Real.exp (8 * S)) * ε.1 ^ 2 := by rw [mul_pow, mul_pow, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hCL (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC8 hS)) (Real.exp_nonneg _) hC.le) (sq_nonneg _)
  have hO2 (j) := hBracket ε hε data hV hG ν x (hProfile ⟨T, le_rfl⟩ x) j
  have hMvar (j) : (∫ w, M j w ^ 2 ∂Q) = 2 * ∫ w, (preMeetingOccupation φ ε 2 (pair j w)).toReal ∂Q := by
    calc
      _ = 2 * ∫ w, (∫ v : Iic T in Ioc (σ j w) (τ j w), φ.covariance ε (fourPathDifference x w j v) ^ 2 ∂occupationTimeMeasure T) ∂Q := (hMsq j).2.2.2
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with w
        have he := (preMeetingOccupation_real_formula_provider φ ε 2 (pair j w)).2.2
        simpa only [hd] using he.symm
  have hM_bound (j) : (∫ w, M j w ^ 2 ∂Q) ≤ C * Real.exp (C * S) := by
    rw [hMvar]
    calc
      _ ≤ 2 * (B * Real.exp (B * S)) := mul_le_mul_of_nonneg_left (hO2 j).2 (by norm_num)
      _ = (2 * B) * Real.exp (B * S) := by ring
      _ ≤ _ := mul_le_mul hC2B (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCB hS)) (Real.exp_nonneg _) hC.le
  -- Orthogonality removes M₀M₁; Cauchy–Schwarz retains both cross terms.
  let bnd := C * Real.exp (C * S)
  have hbnd : 0 ≤ bnd := mul_nonneg hC.le (Real.exp_nonneg _)
  have hAA := abs_integral_mul_le_of_sq_bounds (hLp 0).1 (hLp 1).1 (hA_bound 0) (hA_bound 1)
  have hAM := abs_integral_mul_le_of_sq_bounds (hLp 0).1 (hLp 1).2.1 (hA_bound 0) (hM_bound 1)
  have hMA := abs_integral_mul_le_of_sq_bounds (hLp 0).2.1 (hLp 1).1 (hM_bound 0) (hA_bound 1)
  have hcross : Real.sqrt (bnd * ε.1 ^ 2) * Real.sqrt bnd = bnd * ε.1 := by
    rw [Real.sqrt_mul hbnd, Real.sqrt_sq_eq_abs, abs_of_pos ε.2]
    calc
      _ = (Real.sqrt bnd * Real.sqrt bnd) * ε.1 := by ring
      _ = _ := by rw [Real.mul_self_sqrt hbnd]
  refine ⟨U, hU, M, hQ, ?_, ?_, hMMint, hMMzero, hAA.1, ?_, hAM.1, ?_, hMA.1, ?_⟩
  · filter_upwards [hJM] with w hw
    intro j
    change preMeetingJ φ ε (pair j w) = A j w + M j w
    unfold preMeetingJ
    rw [hd]
    exact hw j
  · intro j
    exact ⟨(hLp j).1, (hLp j).2.1, hAint j, (hLp j).2.1.integrable_sq, (hO2 j).1, hMvar j, hA_bound j, hM_bound j⟩
  · exact hAA.2.trans_eq (Real.mul_self_sqrt (mul_nonneg hbnd (sq_nonneg _)))
  · exact hAM.2.trans_eq hcross
  · exact hMA.2.trans_eq ((mul_comm _ _).trans hcross)
/-- The numerator second-moment estimate of [BI-4.8]. -/
theorem firstMeetingNumerator_second_moment_bound_provider (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) : ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw) (x : Fin 2 → ℝ),
        let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω); Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) π ∧
        (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂π) ≤ C * Real.exp (C * (|x 0| + |x 1|)) * ε.1 := by
  obtain ⟨Cp, hCp, hProduct⟩ := fourPath_preMeeting_product_bounds_provider T hT φ
  obtain ⟨Ch, hCh, hPartition⟩ := fourPath_uniform_drift_bound_provider T hT φ
  let C := max (3 * Ch * Cp) (2 * (Cp + 2)) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCcoef : 3 * Ch * Cp ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCexp : 2 * (Cp + 2) ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro Ω ι _ _ P _ _ S b ε hε s ν x
  let y := replicaStarts x
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let ℱ := brownianVectorNaturalFiltration (ι := Fin 4)
  have hBrown := isBrownianVectorOn_pi_provider (fun _ : Fin 4 => ν.1) (fun _ => ν.2) T
  obtain ⟨data, hV, hG, hD⟩ := hProduct ε hε
  obtain ⟨hProfile, hDx⟩ := hD ν
  obtain ⟨U, _, M, hQ, hJM, _hLp, hMMint, hMMzero, hAAint, hAAbound, hAMint, hAMbound, hMAint, hMAbound⟩ := hDx y
  let Q := feynmanKacTilt μ data T ⟨y, hProfile ⟨T, le_rfl⟩ y⟩
  let pair := fun (j : Fin 2) w => (fourReferencePaths T y w (fourPathPair j 0), fourReferencePaths T y w (fourPathPair j 1))
  let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} := ⟨φ.covariancePrimitive ε, (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
  let A := fun j w => stoppedDriftFunctional r (fourPathDifference y w j) (fourPathDriftDifference (U w) j) (supportEntryStop φ ε (pair j w))
    ⟨firstMeetingStop (pair j w), supportEntryStop_le_firstMeetingStop φ ε (pair j w)⟩
  let F := fun w => fourPathJProduct φ ε (fourReferencePaths T y w)
  let G := fun w => (A 0 w + M 0 w) * (A 1 w + M 1 w)
  -- Expand both cross terms and use disjoint-coordinate orthogonality.
  have hGexp : G = fun w => (A 0 w * A 1 w + A 0 w * M 1 w) + (M 0 w * A 1 w + M 0 w * M 1 w) := by funext w; dsimp only [G]; ring
  have hGint : Integrable G Q := by
    rw [hGexp]
    exact (hAAint.add hAMint).add (hMAint.add hMMint)
  have hFae : F =ᵐ[Q] G := by
    filter_upwards [hJM] with w hw
    exact congrArg₂ (· * ·) (hw 0) (hw 1)
  have hFint : Integrable F Q := hGint.congr hFae.symm
  have hGvalue : (∫ w, G w ∂Q) = (∫ w, A 0 w * A 1 w ∂Q) + (∫ w, A 0 w * M 1 w ∂Q) + (∫ w, M 0 w * A 1 w ∂Q) := by
    calc
      _ = ((∫ w, A 0 w * A 1 w ∂Q) + (∫ w, A 0 w * M 1 w ∂Q)) + ((∫ w, M 0 w * A 1 w ∂Q) + (∫ w, M 0 w * M 1 w ∂Q)) := by
        rw [hGexp]
        exact (integral_add (hAAint.add hAMint) (hMAint.add hMMint)).trans (congrArg₂ (· + ·) (integral_add hAAint hAMint) (integral_add hMAint hMMint))
      _ = _ := by rw [hMMzero]; ring
  let Sx := ∑ i : Fin 4, |y i|
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hGbound : (∫ w, G w ∂Q) ≤ 3 * Cp * Real.exp (Cp * Sx) * ε.1 := by
    rw [hGvalue]
    have ha := (le_abs_self (∫ w, A 0 w * A 1 w ∂Q)).trans hAAbound
    have hb := (le_abs_self (∫ w, A 0 w * M 1 w ∂Q)).trans hAMbound
    have hc := (le_abs_self (∫ w, M 0 w * A 1 w ∂Q)).trans hMAbound
    have heps : ε.1 ^ 2 ≤ ε.1 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hε ε.2.le
    have he := mul_le_mul_of_nonneg_left heps (mul_nonneg hCp.le (Real.exp_nonneg (Cp * Sx)))
    linarith only [ha, hb, hc, he]
  -- K9B identifies the environment second moment with the weighted four-path product.
  have hSecond := fourPath_second_moment_provider P S b φ ε hε s T hT ν x
  have hWeight (w) : fourPathAveragedWeight φ ε (fourReferencePaths T y w) = feynmanKacWeight data T y w := by
    have hpos (v : Iic T) : fourPathPosition (fourReferencePaths T y w) v = y + brownianVectorEval v.1 w := by ext i; rfl
    simp only [fourPathAveragedWeight, feynmanKacWeight, hV, hG, hpos]
  have hTilt := feynmanKacTilt_integral μ ℱ T data hBrown ⟨y, hProfile ⟨T, le_rfl⟩ y⟩ F hFint
  have hHpos : 0 < (feynmanKac μ data T y).toReal := ENNReal.toReal_pos (hProfile ⟨T, le_rfl⟩ y).1.ne' (hProfile ⟨T, le_rfl⟩ y).2
  have hNvalue : (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)) =
      (feynmanKac μ data T y).toReal * ∫ w, G w ∂Q := by
    calc
      _ = ∫ w, feynmanKacWeight data T y w * F w ∂μ := hSecond.2.2.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => by
          change fourPathAveragedWeight φ ε (fourReferencePaths T y w) * fourPathJProduct φ ε (fourReferencePaths T y w) = _
          rw [hWeight]))
      _ = _ := by
        have he := (div_eq_iff hHpos.ne').mp hTilt.2
        rw [integral_congr_ae hFae] at he
        exact he.trans (mul_comm _ _)
  -- The partition upper bound is unchanged by the smooth-data witness.
  obtain ⟨E, hVE, hGE, _, _, hE⟩ := hPartition ε hε
  obtain ⟨_, _, _, _, _, hUpper, _, _⟩ := (hE μ ℱ hBrown T le_rfl).2 y
  have hH : (feynmanKac μ data T y).toReal ≤ Ch * Real.exp (2 * Sx) := by
    have he := partition_congr (fun z => (hV z).trans (hVE z).symm) (fun z => (hG z).trans (hGE z).symm) μ T
    rw [he]
    exact hUpper
  have hrep : Sx = 2 * (|x 0| + |x 1|) := by
    simp [Sx, y, replicaStarts, Fin.sum_univ_four]
    ring
  refine ⟨hSecond.1, ?_⟩
  rw [hNvalue]
  calc
    _ ≤ (Ch * Real.exp (2 * Sx)) * (3 * Cp * Real.exp (Cp * Sx) * ε.1) := (mul_le_mul_of_nonneg_left hGbound hHpos.le).trans (mul_le_mul_of_nonneg_right hH
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp.le) (Real.exp_nonneg _)) ε.2.le))
    _ = (3 * Ch * Cp) * Real.exp ((Cp + 2) * Sx) * ε.1 := by
      rw [show (Cp + 2) * Sx = 2 * Sx + Cp * Sx by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hCcoef (Real.exp_le_exp.mpr (by
        rw [hrep]
        nlinarith only [mul_le_mul_of_nonneg_right hCexp (add_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)))]))
      (Real.exp_nonneg _) hC.le) ε.2.le
/-- The normalized error estimate of [BI-4.8]. -/
theorem normalized_error_bound_provider (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) : ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw) (x : Fin 2 → ℝ),
        let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω);
        let J := fun p : P₂(T) =>
          pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩;
        let law := fun ω : firstMeetingDomain S b φ ε s T ν x =>
          polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩;
        let error := fun ω => |∫ p, J p ∂law ω|; (∀ᵐ ω ∂P, ω ∈ firstMeetingDomain S b φ ε s T ν x) ∧
        IsProbabilityMeasure π ∧ MeasurePreserving Subtype.val π P ∧ (∀ᵐ ω ∂π, Integrable J (law ω)) ∧ Integrable error π ∧
        (∫ ω, error ω ∂π) ≤ C * Real.exp (C * (|x 0| + |x 1|)) * Real.sqrt ε.1 ∧ (∫ ω, error ω ∂π) ≤ C * Real.exp (C * (|x 0| + |x 1|)) * Real.sqrt ε.1 *
          (1 + |Real.log ε.1|) ^ (1 / 4 : ℝ) := by
  obtain ⟨Cn, hCn, hNumerator⟩ := firstMeetingNumerator_second_moment_bound_provider T hT φ
  obtain ⟨Dz, hDz, hInverse⟩ := mollifiedPartition_uniform_inverse_moments_provider φ T (by exact_mod_cast hT) 4 (by norm_num)
  let C := max (2 * Dz * Cn + 1) (8 + Cn) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCcoef : 2 * Dz * Cn + 1 ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCexp : 8 + Cn ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC1 : 1 ≤ C := by linarith only [hCcoef, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hDz) hCn]
  have hC2 : 2 * Dz * Cn ≤ C ^ 2 := by nlinarith only [hCcoef, hC1]
  refine ⟨C, hC, ?_⟩
  intro Ω ι _ _ P _ _ S b ε hε s ν x
  let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
  let Z := fun (ω : firstMeetingDomain S b φ ε s T ν x) (i : Fin 2) => (mollifiedPartition S b φ ε s T ν (x i) ω.1).toReal
  let J := fun p : P₂(T) => pathFunctionalJ φ ε (pathDifference p.1 p.2) ⟨0, T.2⟩ ⟨⟨T, le_rfl⟩, T.2⟩
  let law := fun ω : firstMeetingDomain S b φ ε s T ν x => polymerPairLaw S b φ ε s T ν x ⟨ω.1, ω.2.1⟩
  let error := fun ω => |∫ p, J p ∂law ω|
  -- K8 supplies the full-measure domain, ratio identity, and Cauchy–Schwarz.
  have hd := firstMeetingDomain_ae_provider P S b φ ε hε s T hT ν x
  have hCS := firstMeeting_cauchySchwarz_provider P S b φ ε hε s T hT ν x
  have hmp : MeasurePreserving Subtype.val π P := hd.2.2.2
  have hInv := hInverse Ω ι P S b ε hε s ν
  have h4int (i : Fin 2) : Integrable (fun ω => Z ω i ^ (-4 : ℝ)) π := hmp.integrable_comp_of_integrable ((hInv.2 (x i)).2.1)
  have h4bound (i : Fin 2) : (∫ ω, Z ω i ^ (-4 : ℝ) ∂π) ≤ Dz * Real.exp (8 * |x i|) := by
    calc
      _ = ∫ ω, (mollifiedPartition S b φ ε s T ν (x i) ω).toReal ^ (-4 : ℝ) ∂P := hmp.integral_comp (MeasurableEmbedding.subtype_coe hd.1) _
      _ ≤ _ := by
        convert (hInv.2 (x i)).2.2 using 1
        congr 2
        ring
  let X := |x 0| + |x 1|
  have hX : 0 ≤ X := add_nonneg (abs_nonneg _) (abs_nonneg _)
  -- Apply Cauchy–Schwarz to the inverse-square factors on the common domain.
  have hsq (ω) (i : Fin 2) : Z ω i ^ (-4 : ℝ) = ((Z ω i)⁻¹ ^ 2) ^ 2 := by
    rw [Real.rpow_neg ENNReal.toReal_nonneg, Real.rpow_ofNat, inv_pow]
    ring
  have hL2 (i : Fin 2) : MemLp (fun ω => (Z ω i)⁻¹ ^ 2) 2 π := by
    have hm : Measurable (fun ω => Z ω i) :=
      (hInv.1.comp (measurable_const.prodMk measurable_subtype_coe)).ennreal_toReal
    exact (memLp_two_iff_integrable_sq (hm.inv.pow_const 2).aestronglyMeasurable).mpr
      ((h4int i).congr (ae_of_all _ fun ω => hsq ω i))
  have hbudget (i : Fin 2) : (∫ ω, ((Z ω i)⁻¹ ^ 2) ^ 2 ∂π) ≤ Dz * Real.exp (8 * X) := by
    simp_rw [← hsq]
    apply (h4bound i).trans
    apply mul_le_mul_of_nonneg_left _ hDz.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
    fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hIbound : (∫ ω, (Z ω 0 * Z ω 1) ^ (-2 : ℤ) ∂π) ≤ 2 * Dz * Real.exp (8 * X) := by
    calc
      _ = ∫ ω, ((Z ω 0)⁻¹ ^ 2) * ((Z ω 1)⁻¹ ^ 2) ∂π := integral_congr_ae (ae_of_all _ fun ω => by
        simp only [zpow_neg, zpow_ofNat, mul_pow, mul_inv_rev, inv_pow]; ring)
      _ ≤ |∫ ω, ((Z ω 0)⁻¹ ^ 2) * ((Z ω 1)⁻¹ ^ 2) ∂π| := le_abs_self _
      _ ≤ Real.sqrt (Dz * Real.exp (8 * X)) * Real.sqrt (Dz * Real.exp (8 * X)) :=
        (abs_integral_mul_le_of_sq_bounds (hL2 0) (hL2 1) (hbudget 0) (hbudget 1)).2
      _ = Dz * Real.exp (8 * X) := Real.mul_self_sqrt (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hDz.le (Real.exp_nonneg (8 * X))]
  have hNbound := (hNumerator Ω ι P S b ε hε s ν x).2
  have hbound : (∫ ω, error ω ∂π) ≤ C * Real.exp (C * X) * Real.sqrt ε.1 := by
    calc
      _ ≤ Real.sqrt (∫ ω, (Z ω 0 * Z ω 1) ^ (-2 : ℤ) ∂π) * Real.sqrt (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂π) := hCS.2.2.2.2
      _ ≤ Real.sqrt (2 * Dz * Real.exp (8 * X)) * Real.sqrt (Cn * Real.exp (Cn * X) * ε.1) := mul_le_mul (Real.sqrt_le_sqrt hIbound) (Real.sqrt_le_sqrt hNbound)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * Dz * Cn) * Real.exp ((8 + Cn) * X) * ε.1) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        rw [show (8 + Cn) * X = 8 * X + Cn * X by ring, Real.exp_add]
        ring
      _ ≤ Real.sqrt ((C * Real.exp (C * X)) ^ 2 * ε.1) := by
        apply Real.sqrt_le_sqrt
        have he : Real.exp (C * X) ^ 2 = Real.exp ((2 * C) * X) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [mul_pow, he]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hCexp, hC]) hX))
          (Real.exp_nonneg _) (sq_nonneg C)) ε.2.le
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hC.le (Real.exp_nonneg _))]
  refine ⟨hd.2.1, hd.2.2.1, hmp, hCS.1, hCS.2.1, hbound, ?_⟩
  -- The logarithmic factor is at least one, giving the approved weaker rate.
  have hlog : 1 ≤ (1 + |Real.log ε.1|) ^ (1 / 4 : ℝ) := Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
  exact hbound.trans (le_mul_of_one_le_right (by positivity) hlog)

end KPZInvariance
