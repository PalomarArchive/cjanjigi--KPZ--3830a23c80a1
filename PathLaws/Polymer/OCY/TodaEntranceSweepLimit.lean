module

public import PathLaws.Polymer.OCY.TodaEntranceSweepEnvelope
public import PathLaws.Polymer.OCY.EnsembleRSK

@[expose] public section

/-! # Positive-time limits of finite-start Toda sweeps -/

open MeasureTheory Set Filter
open scoped NNReal BigOperators Topology

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8 and `sweepPrefix_exp_bounds`: the initial factor of
each sweep tends to zero as the entrance parameter tends to zero. -/
theorem sweepPrefix_exp_tendsto_zero (m : ℕ) (t : ℝ≥0)
    (x : ℕ → Fin (m + 1) → ℝ)
    (p : ℕ → C(Iic t, EuclideanSpace ℝ (Fin m))) (i : Fin m)
    (ε : ℕ → ℝ) (B D : ℝ) (hε : ∀ n, 0 < ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hx : ∀ n (j : Fin m), |x n j.castSucc -
      ((m : ℝ) - 2 * j.1) * Real.log (ε n)| ≤ B)
    (hp : ∀ n (j : Fin m), |p n ⟨0, t.2⟩ j -
      ((m : ℝ) - 1 - 2 * j.1) * Real.log (ε n)| ≤ D) :
    Tendsto (fun n => Real.exp (sweepPrefix m t (x n) (p n) i)) atTop (𝓝 0) := by
  -- The prefix estimate bounds the factor by a positive power of ε.
  apply squeeze_zero (fun n => (Real.exp_pos _).le)
    (fun n => (sweepPrefix_exp_bounds m t (x n) (p n) i (ε n) B D
      (hε n) (hx n) (hp n)).2)
  -- The power has positive exponent, so its upper bound vanishes.
  simpa only [zero_pow (Nat.ne_of_gt (Nat.zero_lt_succ i.1)), mul_zero] using
    (tendsto_const_nhds.mul (hεlim.pow (i.1 + 1)))

/-- O'Connell, Section 8 and `sweepNormalizedFactor_step`: the finite
factor is its initial value plus an integral on the common horizon measure. -/
theorem sweepNormalizedFactor_restrict_integral (m : ℕ) (T : ℝ≥0)
    (x : Fin (m + 1) → ℝ) (p : C(Iic T, EuclideanSpace ℝ (Fin m)))
    (w : C(Iic T, ℝ)) (i : Fin m) (u : Iic T) :
    IntegrableOn (fun r : ℝ => Real.exp
      (sweepCurrentNext m T x p w i (RowLiftAux.rowClamp T r) -
        p (RowLiftAux.rowClamp T r) i)) (Ioc 0 (u.1 : ℝ))
      (volume.restrict (Ioc 0 (T : ℝ))) ∧
    sweepNormalizedFactor m T x p w i u = Real.exp (sweepPrefix m T x p i) +
      ∫ r in Ioc 0 (u.1 : ℝ), Real.exp
        (sweepCurrentNext m T x p w i (RowLiftAux.rowClamp T r) -
          p (RowLiftAux.rowClamp T r) i) ∂(volume.restrict (Ioc 0 (T : ℝ))) := by
  let g : C(Iic T, ℝ) := ⟨fun v => Real.exp
    (sweepCurrentNext m T x p w i v - p v i), by fun_prop⟩
  have hs := sweepNormalizedFactor_step m T x p w i u
  have hp := RowLiftAux.rowPrimitive_occupation T g u
  have hsub : Ioc (0 : ℝ) (u.1 : ℝ) ⊆ Ioc 0 (T : ℝ) :=
    Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr u.2)
  have hr : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).restrict (Ioc 0 (u.1 : ℝ)) =
      volume.restrict (Ioc 0 (u.1 : ℝ)) := Measure.restrict_restrict_of_subset hsub
  -- The continuous compact-domain integrand gives the real-prefix certificate.
  have hi := (RowLiftAux.rowPrimitiveData T g).2 u |>.1
  refine ⟨?_, ?_⟩
  · change Integrable (fun r : ℝ => g (RowLiftAux.rowClamp T r)) _
    rw [hr]
    exact hi.1
  · -- Transfer the occupation integral to the same real prefix.
    rw [hs.2]
    change _ + (∫ v : Iic u.1, g ⟨v.1, v.2.trans u.2⟩ ∂occupationTimeMeasure u.1) = _
    rw [← hp.2]
    change _ = _ + ∫ r in Ioc 0 (u.1 : ℝ), g (RowLiftAux.rowClamp T r) ∂_
    rw [hr]
    change _ + (∫ r in (0 : ℝ)..(u.1 : ℝ), g (RowLiftAux.rowClamp T r)) = _
    exact congrArg (fun z : ℝ => Real.exp (sweepPrefix m T x p i) + z)
      (intervalIntegral.integral_of_le (μ := volume)
        (f := fun r => g (RowLiftAux.rowClamp T r)) u.1.2)

open RowLiftAux

private theorem sweepFactor_tendstoUniformlyOn_of_integrand (m : ℕ) (T : ℝ≥0)
    (x : ℕ → Fin (m + 1) → ℝ)
    (p : ℕ → C(Iic T, EuclideanSpace ℝ (Fin m))) (w : ℕ → C(Iic T, ℝ))
    (i : Fin m) (g : PositiveTime → ℝ) (C : ℝ)
    (hzero : Tendsto (fun n => Real.exp (sweepPrefix m T (x n) (p n) i)) atTop (𝓝 0))
    (hbound : ∀ n u, Real.exp
      (sweepCurrentNext m T (x n) (p n) (w n) i u - p n u i) ≤ C)
    (hlim : ∀ u : PositiveTime, u.1 ≤ (T : ℝ) →
      Tendsto (fun n => Real.exp (sweepCurrentNext m T (x n) (p n) (w n) i
        (rowClamp T u.1) - p n (rowClamp T u.1) i)) atTop (𝓝 (g u))) :
    (∀ u : PositiveTime, u.1 ≤ (T : ℝ) →
      IntegrableOn g (Iic u) (volume.comap (Subtype.val : PositiveTime → ℝ))) ∧
    TendstoUniformlyOn
      (fun n (u : PositiveTime) => sweepNormalizedFactor m T (x n) (p n) (w n) i
        (rowClamp T u.1))
      (fun u => ∫ v in Iic u, g v ∂(volume.comap (Subtype.val : PositiveTime → ℝ)))
      atTop {u | u.1 ≤ (T : ℝ)} := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let F := fun n (r : ℝ) => Real.exp (sweepCurrentNext m T (x n) (p n) (w n) i
    (rowClamp T r) - p n (rowClamp T r) i)
  let G := fun r : ℝ => if h : 0 < r then g ⟨r, h⟩ else 0
  -- The elapsed horizon has finite measure, so the constant envelope is integrable.
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply Continuous.aestronglyMeasurable
    dsimp [F]
    fun_prop
  have hmem : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) (T : ℝ) :=
    ae_restrict_mem measurableSet_Ioc
  obtain ⟨hG, _, hprefix⟩ := dominated_integral_tendstoUniformlyOn_prefixes
    μ F G (fun _ => C) (fun u : PositiveTime => Ioc 0 u.1)
    {u | u.1 ≤ (T : ℝ)} hF (integrable_const C)
    (fun n => ae_of_all _ fun r => by
      dsimp [F]
      rw [abs_of_pos (Real.exp_pos _)]
      exact hbound n _) (by
      filter_upwards [hmem] with r hr
      simpa only [G, dite_eq_left hr.1] using hlim ⟨r, hr.1⟩ hr.2)
  -- Restrict to a prefix and transfer the limiting integral to positive times.
  have htransfer (u : PositiveTime) (hu : u.1 ≤ (T : ℝ)) :
      IntegrableOn g (Iic u) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
      (∫ v in Iic u, g v ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) =
        ∫ r in Ioc 0 u.1, G r ∂μ := by
    have hr : μ.restrict (Ioc 0 u.1) = volume.restrict (Ioc 0 u.1) :=
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hu)
    have hi : IntegrableOn G (Ioc 0 u.1) volume := by
      rw [IntegrableOn, ← hr]
      exact hG.restrict
    have hg : (fun v : PositiveTime => G v.1) = g := by
      funext v
      exact dite_eq_left v.2
    have ht := positiveTime_integral_Ioc G u hi
    rw [hg] at ht
    exact ⟨ht.1, by rw [hr]; exact ht.2⟩
  refine ⟨fun u hu => (htransfer u hu).1, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  -- The vanishing initial factor adds a time-independent error to every prefix.
  intro δ hδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  filter_upwards [Metric.tendsto_nhds.mp hzero (δ / 2) hhalf,
    Metric.tendstoUniformlyOn_iff.mp hprefix (δ / 2) hhalf] with n hn hp u hu
  have huT : u.1 ≤ (T : ℝ) := hu
  have hs := (sweepNormalizedFactor_restrict_integral m T (x n) (p n) (w n) i
    (rowClamp T u.1)).2
  rw [rowClamp_elapsed T u.1 u.2.le huT] at hs
  change _ = _ + ∫ r in Ioc 0 u.1, F n r ∂μ at hs
  rw [hs, (htransfer u huT).2, Real.dist_eq]
  have hh := hp u hu
  rw [Real.dist_eq, sub_zero] at hn
  rw [Real.dist_eq] at hh
  rw [show (∫ r in Ioc 0 u.1, G r ∂μ) -
      (Real.exp (sweepPrefix m T (x n) (p n) i) + ∫ r in Ioc 0 u.1, F n r ∂μ) =
      ((∫ r in Ioc 0 u.1, G r ∂μ) - ∫ r in Ioc 0 u.1, F n r ∂μ) +
        -Real.exp (sweepPrefix m T (x n) (p n) i) by ring]
  exact (abs_add_le ..).trans_lt (by rw [abs_neg]; linarith)

private noncomputable def sweepStage (N m : ℕ) (hm : m + 1 ≤ N) (f : InputPaths N)
    (r : Fin (m + 2)) : EnsemblePaths N :=
  logLift N (sweepSlopes N m r.1)
    (wordRemainder N ((descendingWord N (m + 1) hm).take (m + 1 - r.1)) f)

private theorem sweepStage_step (N m : ℕ) (hm : m + 1 ≤ N) (f : InputPaths N)
    (i : Fin (m + 1)) :
    elementary_transform N (Fin.castLE hm i) (sweepStage N m hm f i.succ)
      (sweepStage N m hm f i.castSucc) := by
  -- The next letter after the completed prefix is the index of this step.
  let word := descendingWord N (m + 1) hm
  have hlen : word.length = m + 1 := by
    simp [word, descendingWord]
  have hidx : m - i.1 < word.length := by omega
  have hletter : word[m - i.1] = Fin.castLE hm i := by
    apply Fin.ext
    simp only [word, descendingWord, List.getElem_map, List.getElem_reverse,
      List.length_finRange, List.getElem_finRange, Fin.val_castLE, Fin.val_cast]
    omega
  have htake : word.take (m + 1 - i.1) = word.take (m - i.1) ++ [Fin.castLE hm i] := by
    rw [show m + 1 - i.1 = (m - i.1) + 1 by omega,
      List.take_succ_eq_append_getElem hidx, hletter]
  -- Use the same regularized elementary construction as transform_sweep.
  let g := wordRemainder N (word.take (m - i.1)) f
  have hs := regularizedStep_spec N (Fin.castLE hm i) (sweepSlopes N m (i.1 + 1))
    g (sweepSlopes_gap N m i.1 (Fin.castLE hm i).2)
  have hupdate := sweepSlopes_update N m i.1 (Fin.castLE hm i).2 (by omega)
  change (fun j => sweepSlopes N m (i.1 + 1) j + (i.1 + 1 : ℤ) *
    ((Pi.single (Fin.castLE hm i).castSucc 1 : Fin (N + 1) → ℤ) j -
      (Pi.single (Fin.castLE hm i).succ 1 : Fin (N + 1) → ℤ) j)) =
    sweepSlopes N m i.1 at hupdate
  simp only [Fin.val_castLE] at hs
  rw [hupdate] at hs
  unfold sweepStage
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_add_right]
  change elementary_transform N _ (logLift N _ g)
    (logLift N _ (wordRemainder N (word.take _) f))
  rw [htake, wordRemainder_append]
  exact hs

private theorem sweepStage_start (N m : ℕ) (hm : m + 1 ≤ N) (f : InputPaths N) :
    sweepStage N m hm f (Fin.last (m + 1)) = logLift N (rowSlopes N m) f := by
  -- No letters of the descending word have been applied at the start.
  simp only [sweepStage, Fin.val_last, Nat.sub_self, List.take_zero,
    wordRemainder, sweepSlopes_start]

/-- O'Connell, Section 8, `transform_sweep` and `sweepNormalizedFactor_step`:
each finite-start factor tends uniformly to the corresponding canonical
elementary integral on the positive part of the elapsed horizon. -/
theorem sweepNormalizedFactor_tendstoUniformlyOn (N m : ℕ) (hm : m + 1 ≤ N)
    (T : ℝ≥0) (ε : ℕ → ℝ) (x : ℕ → Fin (m + 2) → ℝ)
    (p : ℕ → C(Iic T, EuclideanSpace ℝ (Fin (m + 1))))
    (w : ℕ → C(Iic T, ℝ)) (f : InputPaths N) (B D W : ℝ)
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hx : ∀ n (j : Fin (m + 1)), |x n j.castSucc -
      ((m : ℝ) + 1 - 2 * j.1) * Real.log (ε n)| ≤ B)
    (hp : ∀ n (u : Iic T) (j : Fin (m + 1)), |p n u j -
      ((m : ℝ) - 2 * j.1) * Real.log (ε n + (u.1 : ℝ))| ≤ D)
    (hw : ∀ n (u : Iic T), |w n u - w n ⟨0, T.2⟩ +
      ((∑ j, x n j) - ∑ j, p n ⟨0, T.2⟩ j)| ≤ W)
    (hplim : ∀ (a : ℝ), 0 < a → ∀ j : Fin (m + 1),
      TendstoUniformlyOn (fun n (u : PositiveTime) => p n (rowClamp T u.1) j)
        (logLift N (rowSlopes N m) f (Fin.castSucc (Fin.castLE hm j)))
        atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)})
    (hwlim : ∀ (a : ℝ), 0 < a →
      TendstoUniformlyOn
        (fun n (u : PositiveTime) => w n (rowClamp T u.1) - w n ⟨0, T.2⟩ +
          ((∑ j, x n j) - ∑ j, p n ⟨0, T.2⟩ j))
        (logLift N (rowSlopes N m) f (Fin.succ (Fin.castLE hm (Fin.last m))))
        atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)})
    (i : Fin (m + 1)) :
    let η := logLift N (sweepSlopes N m (i.1 + 1))
      (wordRemainder N ((descendingWord N (m + 1) hm).take (m - i.1)) f)
    let g := fun v => Real.exp (η (Fin.castLE hm i).succ v - η (Fin.castLE hm i).castSucc v)
    (∀ u : PositiveTime, IntegrableOn g (Iic u)
      (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
      0 < ∫ v in Iic u, g v ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) ∧
    TendstoUniformlyOn
      (fun n (u : PositiveTime) => sweepNormalizedFactor (m + 1) T
        (x n) (p n) (w n) i (rowClamp T u.1))
      (fun u => ∫ v in Iic u, g v ∂(volume.comap (Subtype.val : PositiveTime → ℝ)))
      atTop {u | u.1 ≤ (T : ℝ)} := by
  let η := sweepStage N m hm f
  let initial := logLift N (rowSlopes N m) f
  let jN := fun j : Fin (m + 1) => Fin.castLE hm j
  let g := fun j (u : PositiveTime) =>
    Real.exp (η j.succ (jN j).succ u - η j.succ (jN j).castSucc u)
  let A := fun j (u : PositiveTime) =>
    ∫ v in Iic u, g j v ∂(volume.comap (Subtype.val : PositiveTime → ℝ))
  have hstep (j : Fin (m + 1)) :
      elementary_transform N (jN j) (η j.succ) (η j.castSucc) :=
    sweepStage_step N m hm f j
  -- The canonical elementary relation gives integrability and positivity.
  have hA (j : Fin (m + 1)) (u : PositiveTime) :
      IntegrableOn (g j) (Iic u) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
        0 < A j u := ⟨(hstep j u).1, (hstep j u).2.1⟩
  obtain ⟨E, hE⟩ := hεlim.bddAbove_range
  -- On the finite horizon the shifted-power estimate yields a common constant envelope.
  have hfactor (j : Fin (m + 1)) (hj : ∀ u : PositiveTime, u.1 ≤ (T : ℝ) →
      Tendsto (fun n => Real.exp (sweepCurrentNext (m + 1) T (x n) (p n) (w n) j
        (rowClamp T u.1) - p n (rowClamp T u.1) j)) atTop (𝓝 (g j u))) :
      TendstoUniformlyOn (fun n (u : PositiveTime) => sweepNormalizedFactor (m + 1) T
        (x n) (p n) (w n) j (rowClamp T u.1)) (A j) atTop {u | u.1 ≤ (T : ℝ)} := by
    obtain ⟨C, hC, hbound⟩ := sweepCurrentNext_exp_uniform_bound m B D W j
    have hz := sweepPrefix_exp_tendsto_zero (m + 1) T x p j ε B D hε hεlim
      (by simpa only [Nat.cast_add, Nat.cast_one] using hx)
      (fun n k => by simpa only [NNReal.coe_zero, add_zero, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] using hp n ⟨0, T.2⟩ k)
    refine (sweepFactor_tendstoUniformlyOn_of_integrand (m + 1) T x p w j (g j)
      (C * (E + (T : ℝ)) ^ j.1) hz ?_ hj).2
    intro n u
    exact (hbound T (ε n) (x n) (p n) (w n) (hε n) (hx n) (hp n) (hw n) u).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (hε n).le u.1.2)
          (add_le_add (hE ⟨n, rfl⟩) (NNReal.coe_le_coe.mpr u.2)) _) hC.le)
  -- Descend from the driver, keeping the still unprocessed coordinates unchanged.
  have hdescending (j : Fin (m + 1)) :
      (∀ k : Fin (m + 1), k.1 ≤ j.1 → ∀ u,
        η j.succ (jN k).castSucc u = initial (jN k).castSucc u) ∧
      TendstoUniformlyOn (fun n (u : PositiveTime) => sweepNormalizedFactor (m + 1) T
        (x n) (p n) (w n) j (rowClamp T u.1)) (A j) atTop {u | u.1 ≤ (T : ℝ)} := by
    induction j using Fin.reverseInduction with
    | last =>
      have hstart : η (Fin.last m).succ = initial := sweepStage_start N m hm f
      refine ⟨fun k _ u => congrArg (fun ζ : EnsemblePaths N => ζ (jN k).castSucc u)
        hstart, hfactor _ ?_⟩
      intro u hu
      have hright := (hwlim u.1 u.2).tendsto_at (x := u) ⟨le_rfl, hu⟩
      have hleft := (hplim u.1 u.2 (Fin.last m)).tendsto_at (x := u) ⟨le_rfl, hu⟩
      -- The last integrand is the exponential of the driver minus the last lower path.
      simpa only [sweepCurrentNext_exp_last, g, hstart, Function.comp_def, initial, jN] using
        Real.continuous_exp.continuousAt.tendsto.comp (hright.sub hleft)
    | cast j ih =>
      have hstage : j.succ.castSucc = j.castSucc.succ := Fin.succ_castSucc j
      have hunchanged (k : Fin (m + 1)) (hk : k.1 ≤ j.castSucc.1) (u : PositiveTime) :
          η j.castSucc.succ (jN k).castSucc u = initial (jN k).castSucc u := by
        have hne₁ : (jN k).castSucc ≠ (jN j.succ).castSucc := by
          intro he
          have hv := congrArg Fin.val he
          change k.1 = j.1 + 1 at hv
          change k.1 ≤ j.1 at hk
          omega
        have hne₂ : (jN k).castSucc ≠ (jN j.succ).succ := by
          intro he
          have hv := congrArg Fin.val he
          change k.1 = j.1 + 1 + 1 at hv
          change k.1 ≤ j.1 at hk
          omega
        rw [← hstage, elementary_transform_apply_of_ne N (jN j.succ) _ _
          (hstep j.succ) _ hne₁ hne₂]
        exact ih.1 k (Nat.le_trans hk (Nat.le_succ _)) u
      refine ⟨hunchanged, hfactor _ ?_⟩
      intro u hu
      have hleft := (hplim u.1 u.2 j.castSucc).tendsto_at (x := u) ⟨le_rfl, hu⟩
      have hright := (hplim u.1 u.2 j.succ).tendsto_at (x := u) ⟨le_rfl, hu⟩
      have hnext := ih.2.tendsto_at (x := u) hu
      -- The canonical update adds the logarithm of the successor factor.
      have hjN : (jN j.castSucc).succ = (jN j.succ).castSucc := rfl
      have heq := (hstep j.succ u).2.2 (jN j.succ).castSucc
      have hne : (jN j.succ).castSucc ≠ (jN j.succ).succ := by
        intro he
        have hv := congrArg Fin.val he
        change j.1 + 1 = j.1 + 1 + 1 at hv
        omega
      simp only [Pi.single_apply, ite_eq_right hne, sub_zero, ite_true, mul_one] at heq
      change η j.succ.castSucc (jN j.succ).castSucc u =
        η j.succ.succ (jN j.succ).castSucc u + Real.log (A j.succ u) at heq
      rw [ih.1 j.succ le_rfl u, hstage] at heq
      have hg : g j.castSucc u =
          Real.exp (initial (jN j.succ).castSucc u - initial (jN j.castSucc).castSucc u) *
            A j.succ u := by
        dsimp only [g]
        rw [hjN, heq, hunchanged j.castSucc le_rfl u,
          add_sub_right_comm, Real.exp_add, Real.exp_log (hA j.succ u).2]
      rw [hg]
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hright.sub hleft)
      simpa only [sweepCurrentNext_exp_interior, Function.comp_def, initial, jN] using hexp.mul hnext
  simpa only [A, g, η, sweepStage, Fin.val_succ, Nat.add_sub_add_right, jN] using
    And.intro (hA i) (hdescending i).2

private theorem sweepStage_coordinate (N m : ℕ) (hm : m + 1 ≤ N) (f : InputPaths N)
    (u : PositiveTime) (L : Fin (m + 1) → ℝ)
    (hupdate : ∀ (i : Fin (m + 1)) (k : Fin (N + 1)),
      sweepStage N m hm f i.castSucc k u = sweepStage N m hm f i.succ k u +
        L i * ((Pi.single (Fin.castLE hm i).castSucc 1 : Fin (N + 1) → ℝ) k -
          (Pi.single (Fin.castLE hm i).succ 1 : Fin (N + 1) → ℝ) k))
    (r j : Fin (m + 2)) :
    sweepStage N m hm f r (Fin.castLE (Nat.succ_le_succ hm) j) u =
      logLift N (rowSlopes N m) f (Fin.castLE (Nat.succ_le_succ hm) j) u +
      (if r.1 ≤ j.1 then Fin.snoc (α := fun _ => ℝ) L 0 j else 0) -
      (if r.1 < j.1 then Fin.cons (α := fun _ => ℝ) 0 L j else 0) := by
  induction r using Fin.reverseInduction with
  | last =>
    -- Before the sweep neither adjacent update has been applied.
    rw [sweepStage_start]
    have hlt : ¬ (Fin.last (m + 1)).1 < j.1 := by
      have := j.isLt
      simp only [Fin.val_last]
      omega
    rw [ite_eq_right hlt, sub_zero]
    by_cases hle : (Fin.last (m + 1)).1 ≤ j.1
    · have hj : j = Fin.last (m + 1) := Fin.ext (by
        have := j.isLt
        simp only [Fin.val_last] at hle ⊢
        omega)
      rw [ite_eq_left hle, hj, Fin.snoc_last, add_zero]
    · rw [ite_eq_right hle, add_zero]
  | cast i ih =>
    -- Applying step i adds its log at i and subtracts it at i+1.
    rw [hupdate i, ih]
    by_cases hl : j = i.castSucc
    · subst j
      have hne : (Fin.castLE hm i).castSucc ≠ (Fin.castLE hm i).succ := by
        intro h
        have hv := congrArg Fin.val h
        change i.1 = i.1 + 1 at hv
        omega
      have hcoeff : (Pi.single (Fin.castLE hm i).castSucc 1 : Fin (N + 1) → ℝ)
          (Fin.castLE (Nat.succ_le_succ hm) i.castSucc) -
          (Pi.single (Fin.castLE hm i).succ 1 : Fin (N + 1) → ℝ)
            (Fin.castLE (Nat.succ_le_succ hm) i.castSucc) = 1 := by
        change (Pi.single _ 1 : Fin (N + 1) → ℝ) (Fin.castLE hm i).castSucc -
          (Pi.single _ 1 : Fin (N + 1) → ℝ) (Fin.castLE hm i).castSucc = _
        simp only [Pi.single_apply, ite_true, ite_eq_right hne, sub_zero]
      rw [hcoeff]
      simp [Fin.val_succ, Fin.val_castSucc]
    · by_cases hr : j = i.succ
      · subst j
        have hne : (Fin.castLE hm i).succ ≠ (Fin.castLE hm i).castSucc := by
          intro h
          have hv := congrArg Fin.val h
          change i.1 + 1 = i.1 at hv
          omega
        have hcoeff : (Pi.single (Fin.castLE hm i).castSucc 1 : Fin (N + 1) → ℝ)
            (Fin.castLE (Nat.succ_le_succ hm) i.succ) -
            (Pi.single (Fin.castLE hm i).succ 1 : Fin (N + 1) → ℝ)
              (Fin.castLE (Nat.succ_le_succ hm) i.succ) = -1 := by
          change (Pi.single _ 1 : Fin (N + 1) → ℝ) (Fin.castLE hm i).succ -
            (Pi.single _ 1 : Fin (N + 1) → ℝ) (Fin.castLE hm i).succ = _
          simp only [Pi.single_apply, ite_true, ite_eq_right hne, zero_sub]
        rw [hcoeff]
        simp [Fin.val_succ, Fin.val_castSucc, sub_eq_add_neg]
      · have hleft : (Fin.castLE (Nat.succ_le_succ hm) j) ≠ (Fin.castLE hm i).castSucc :=
          fun h => hl (Fin.ext (show j.1 = i.castSucc.1 from
            congrArg (fun k : Fin (N + 1) => k.1) h))
        have hright : (Fin.castLE (Nat.succ_le_succ hm) j) ≠ (Fin.castLE hm i).succ :=
          fun h => hr (Fin.ext (show j.1 = i.succ.1 from
            congrArg (fun k : Fin (N + 1) => k.1) h))
        have hl' : j.1 ≠ i.1 := fun h => hl (Fin.ext h)
        have hr' : j.1 ≠ i.1 + 1 := fun h => hr (Fin.ext h)
        have hle : i.succ.1 ≤ j.1 ↔ i.castSucc.1 ≤ j.1 := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        have hlt : i.succ.1 < j.1 ↔ i.castSucc.1 < j.1 := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [Pi.single_apply, ite_eq_right hleft, ite_eq_right hright,
          sub_self, mul_zero, add_zero, hle, hlt]

private theorem rowLift_tendsto_sweep (N m : ℕ) (hm : m + 1 ≤ N)
    (T : ℝ≥0) (ε : ℕ → ℝ) (x : ℕ → Fin (m + 2) → ℝ)
    (p : ℕ → C(Iic T, EuclideanSpace ℝ (Fin (m + 1))))
    (w : ℕ → C(Iic T, ℝ)) (f : InputPaths N) (B D W : ℝ)
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hx : ∀ n (j : Fin (m + 1)), |x n j.castSucc -
      ((m : ℝ) + 1 - 2 * j.1) * Real.log (ε n)| ≤ B)
    (hp : ∀ n (u : Iic T) (j : Fin (m + 1)), |p n u j -
      ((m : ℝ) - 2 * j.1) * Real.log (ε n + (u.1 : ℝ))| ≤ D)
    (hw : ∀ n (u : Iic T), |w n u - w n ⟨0, T.2⟩ +
      ((∑ j, x n j) - ∑ j, p n ⟨0, T.2⟩ j)| ≤ W)
    (hfree : ∀ (a : ℝ), 0 < a → ∀ j : Fin (m + 2),
      TendstoUniformlyOn (fun n (u : PositiveTime) =>
        sweepFree (m + 1) T (x n) (p n) (w n) j (rowClamp T u.1))
        (logLift N (rowSlopes N m) f (Fin.castLE (Nat.succ_le_succ hm) j))
        atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)})
    (a : ℝ) (ha : 0 < a) (j : Fin (m + 2)) :
    TendstoUniformlyOn (fun n (u : PositiveTime) =>
      rowLift (m + 1) T (x n) (p n) (w n) (rowClamp T u.1) j)
      (logLift N (rowSlopes N (m + 1)) (wordRemainder N (descendingWord N (m + 1) hm) f)
        (Fin.castLE (Nat.succ_le_succ hm) j)) atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)} := by
  let g := fun (i : Fin (m + 1)) (u : PositiveTime) =>
    let η := sweepStage N m hm f i.succ
    Real.exp (η (Fin.castLE hm i).succ u - η (Fin.castLE hm i).castSucc u)
  let L := fun i (u : PositiveTime) =>
    Real.log (∫ v in Iic u, g i v ∂(volume.comap (Subtype.val : PositiveTime → ℝ)))
  -- All factors converge by the descending induction, and positivity gives log convergence.
  have hlog (i : Fin (m + 1)) : TendstoUniformlyOn (fun n (u : PositiveTime) =>
      sweepLog (m + 1) T (x n) (p n) (w n) i (rowClamp T u.1))
      (L i) atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)} := by
    have h := sweepNormalizedFactor_tendstoUniformlyOn N m hm T ε x p w f B D W
      hε hεlim hx hp hw
      (fun b hb k => by
        rw [show (Fin.castLE hm k).castSucc = Fin.castLE (Nat.succ_le_succ hm) k.castSucc
          from rfl]
        simpa only [sweepFree, Fin.snoc_castSucc, rowLower, ContinuousMap.coe_mk] using
          hfree b hb k.castSucc)
      (fun b hb => by
        rw [show (Fin.castLE hm (Fin.last m)).succ =
          Fin.castLE (Nat.succ_le_succ hm) (Fin.last (m + 1)) from rfl]
        simpa only [sweepFree, Fin.snoc_last, ContinuousMap.add_apply,
          ContinuousMap.sub_apply, ContinuousMap.const_apply] using hfree b hb (Fin.last (m + 1))) i
    simpa only [sweepLog, ContinuousMap.coe_mk, L, g, sweepStage, Fin.val_succ,
      Nat.add_sub_add_right] using tendstoUniformlyOn_log_of_positive_primitive _ _ _
        (T : ℝ) a ha (fun _ => (Real.exp_pos _).le) h.1 h.2
  -- Combine the outgoing and incoming logarithmic updates in the completed row.
  have hout : TendstoUniformlyOn (fun n (u : PositiveTime) =>
      Fin.snoc (α := fun _ => ℝ)
        (fun i => sweepLog (m + 1) T (x n) (p n) (w n) i (rowClamp T u.1)) 0 j)
      (fun u => Fin.snoc (α := fun _ => ℝ) (fun i => L i u) 0 j)
      atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)} := by
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using tendsto_const_nhds.tendstoUniformlyOn_const _
    | cast i => simpa only [Fin.snoc_castSucc] using hlog i
  have hin : TendstoUniformlyOn (fun n (u : PositiveTime) =>
      Fin.cons (α := fun _ => ℝ) 0
        (fun i => sweepLog (m + 1) T (x n) (p n) (w n) i (rowClamp T u.1)) j)
      (fun u => Fin.cons (α := fun _ => ℝ) 0 (fun i => L i u) j)
      atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)} := by
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using tendsto_const_nhds.tendstoUniformlyOn_const _
    | succ i => simpa only [Fin.cons_succ] using hlog i
  refine (((hfree a ha j).add hout).sub hin).congr ?_ |>.congr_right ?_
  · refine Eventually.of_forall fun n u _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [rowLift_eq_sweepOutput]
    unfold sweepOutput
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply]
    congr 1
    · congr 1
      cases j using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp
  · intro u _
    have h := sweepStage_coordinate N m hm f u (fun i => L i u)
      (fun i k => (sweepStage_step N m hm f i u).2.2 k) 0 j
    have htake : (descendingWord N (m + 1) hm).take (m + 1) = descendingWord N (m + 1) hm :=
      List.take_of_length_le (by simp [descendingWord])
    simp only [sweepStage, Fin.val_zero, Nat.sub_zero, htake, sweepSlopes_end,
      Nat.zero_le, ite_true] at h
    simp only [Pi.add_apply, Pi.sub_apply]
    cases j using Fin.cases with
    | zero => simpa only [Fin.val_zero, Nat.lt_irrefl, ite_false, Fin.cons_zero] using h.symm
    | succ i => simpa only [Fin.val_succ, Nat.zero_lt_succ, ite_true] using h.symm

/-- O'Connell, Section 8 after equation ae: the finite-start Toda rows start
at the given triangle and converge on positive windows to the canonical
partial transforms. At rank zero this is the scalar row. For the last row,
`prefixWord_full` and `transform_full` identify the limit with the full transform. -/
theorem successive_rowLift_tendstoUniformlyOn (N : ℕ) (T : ℝ≥0) (ε : ℕ → ℝ)
    (x : ℕ → (k : ℕ) → Fin (k + 1) → ℝ)
    (p : ℕ → (k : ℕ) → C(Iic T, EuclideanSpace ℝ (Fin (k + 1))))
    (w : ℕ → ℕ → C(Iic T, ℝ)) (f : InputPaths N) (B : ℝ)
    (he : ∀ n, 0 < ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (hx : ∀ n k, k ≤ N → ∀ j : Fin (k + 1),
      |x n k j - ((k : ℝ) - 2 * j.1) * Real.log (ε n)| ≤ B)
    (htrace : ∀ k, k ≤ N → Tendsto (fun n => (∑ j, x n k j) -
      (if k = 0 then 0 else ∑ j, x n (k - 1) j)) atTop (𝓝 0))
    (hpin : ∀ n k, k ≤ N → w n k ⟨0, T.2⟩ = 0)
    (hinput : ∀ j : Fin (N + 1), TendstoUniformly (fun n u => w n j.1 u)
      (fun u : Iic T => f j u.1) atTop)
    (hscalar : ∀ n u, p n 0 u 0 = x n 0 0 + w n 0 u)
    (hrow : ∀ n k, k < N → ∀ u j,
      p n (k + 1) u j = rowLift (k + 1) T (x n (k + 1)) (p n k) (w n (k + 1)) u j) :
    (∀ n k, k ≤ N → ∀ j, p n k ⟨0, T.2⟩ j = x n k j) ∧
    (∀ k (hk : k ≤ N) (a : ℝ), 0 < a → ∀ j : Fin (k + 1),
      TendstoUniformlyOn (fun n (u : PositiveTime) => p n k (rowClamp T u.1) j)
        (logLift N (rowSlopes N k) (wordRemainder N (prefixWord N k hk) f)
          (Fin.castLE (Nat.succ_le_succ hk) j)) atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)}) := by
  -- At zero pinning and the exact finite sweep give the prescribed entries.
  have hinit (n k : ℕ) (hk : k ≤ N) (j : Fin (k + 1)) :
      p n k ⟨0, T.2⟩ j = x n k j := by
    cases k with
    | zero =>
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.2))
      rw [hj, hscalar, hpin n 0 (Nat.zero_le N), add_zero]
    | succ k => rw [hrow n k hk, rowLift_eq_sweepOutput, sweepOutput_zero]
  refine ⟨hinit, ?_⟩
  let δ := fun n k => (∑ j, x n k j) - (if k = 0 then 0 else ∑ j, x n (k - 1) j)
  let d := fun n k => w n k + ContinuousMap.const _ (δ n k)
  -- The trace corrections vanish uniformly because they are constant in time.
  have hd (j : Fin (N + 1)) : TendstoUniformly (fun n u => d n j.1 u)
      (fun u : Iic T => f j u.1) atTop := by
    rw [← tendstoUniformlyOn_univ]
    have h := ((hinput j).tendstoUniformlyOn (s := univ)).add
      ((htrace j.1 (Nat.le_of_lt_succ j.2)).tendstoUniformlyOn_const univ)
    change TendstoUniformlyOn (fun n u => d n j.1 u) (fun u : Iic T => f j u.1 + 0) atTop univ at h
    simpa only [add_zero] using h
  obtain ⟨W, _, hW⟩ := exists_uniform_bound_continuousMap
    (fun n (j : Fin (N + 1)) => d n j.1) (fun j => ⟨fun u => f j u.1, by fun_prop⟩)
    (fun j => ContinuousMap.tendsto_iff_tendstoUniformly.mpr (hd j))
  have hdlim (j : Fin (N + 1)) (a : ℝ) : TendstoUniformlyOn
      (fun n (u : PositiveTime) => d n j.1 (rowClamp T u.1)) (positiveRestriction N f j)
      atTop {u | a ≤ u.1 ∧ u.1 ≤ (T : ℝ)} := by
    refine ((hd j).comp fun u : PositiveTime => rowClamp T u.1).tendstoUniformlyOn.congr_right ?_
    intro u hu
    exact congrArg (f j) (NNReal.eq (rowClamp_elapsed T u.1 u.2.le hu.2))
  have hbase (n : ℕ) (u : Iic T) : p n 0 u 0 = d n 0 u := by
    have hs : (∑ j, x n 0 j) = x n 0 0 := Fin.sum_univ_one (fun j : Fin 1 => x n 0 j)
    simp only [d, δ, ContinuousMap.add_apply, ContinuousMap.const_apply, hs,
      ite_true, sub_zero, hscalar, add_comm]
  have hdrive (n k : ℕ) (hk : k < N) (u : Iic T) :
      w n (k + 1) u - w n (k + 1) ⟨0, T.2⟩ +
        ((∑ j, x n (k + 1) j) - ∑ j, p n k ⟨0, T.2⟩ j) = d n (k + 1) u := by
    simp only [d, δ, ContinuousMap.add_apply, ContinuousMap.const_apply, hpin n _ hk,
      sub_zero, hinit n k (Nat.le_of_lt hk), Nat.succ_ne_zero, ite_false]
    rfl
  have hdriverBound (n k : ℕ) (hk : k < N) (u : Iic T) :
      |w n (k + 1) u - w n (k + 1) ⟨0, T.2⟩ +
        ((∑ j, x n (k + 1) j) - ∑ j, p n k ⟨0, T.2⟩ j)| ≤ W := by
    rw [hdrive n k hk u]
    exact hW n ⟨k + 1, Nat.succ_lt_succ hk⟩ u
  intro k
  induction k with
  | zero =>
    -- The scalar row has no sweep, including at rank zero.
    intro hk a _ j
    have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.2))
    subst j
    rw [show Fin.castLE (Nat.succ_le_succ hk) (0 : Fin 1) = 0 from rfl]
    simpa only [prefixWord, List.finRange_zero, List.flatMap_nil, wordRemainder,
      logLift_initial] using (hdlim 0 a).congr (Eventually.of_forall fun n u _ => (hbase n _).symm)
  | succ k ih =>
    intro hk a ha j
    have hk' := Nat.le_trans (Nat.le_succ k) hk
    -- The checked row envelopes supply the domination for the next sweep.
    obtain ⟨D, _, hD⟩ := successive_rowLift_uniform_bounds B W k
    rw [prefixWord_succ, wordRemainder_append]
    refine (rowLift_tendsto_sweep N k hk T ε (fun n => x n (k + 1)) (fun n => p n k)
      (fun n => w n (k + 1)) (wordRemainder N (prefixWord N k hk') f) B D W he he0
      (fun n i => by simpa only [Nat.cast_add, Nat.cast_one, Fin.val_castSucc] using hx n _ hk i.castSucc)
      (fun n => hD T (ε n) (x n) (p n) (fun r => w n (r + 1)) (he n)
        (fun r hr => hx n r (hr.trans hk')) (fun u => (hbase n u).symm ▸ hW n 0 u)
        (fun r hr => hdriverBound n r (hr.trans_le hk')) (fun r hr => hrow n r (hr.trans_le hk')))
      (fun n => hdriverBound n k hk) ?_ a ha j).congr
      (Eventually.of_forall fun n u _ => (hrow n k hk _ j).symm)
    intro b hb i
    -- The old coordinates come from the preceding prefix and the new driver is untouched.
    cases i using Fin.lastCases with
    | cast i =>
      rw [show Fin.castLE (Nat.succ_le_succ hk) i.castSucc =
        Fin.castLE (Nat.succ_le_succ hk') i from rfl]
      simpa only [sweepFree, Fin.snoc_castSucc, rowLower, ContinuousMap.coe_mk] using ih hk' b hb i
    | last =>
      have ht := transform_prefix N k hk' f
      rw [logLift_initial] at ht
      rw [transform_prefix_apply_above N k hk' f _ ht _ (Nat.lt_succ_self k)]
      exact (hdlim ⟨k + 1, Nat.lt_succ_of_le hk⟩ b).congr (Eventually.of_forall fun n u _ => by
        simp only [sweepFree, Fin.snoc_last, ContinuousMap.add_apply,
          ContinuousMap.sub_apply, ContinuousMap.const_apply]
        exact (hdrive n k hk _).symm)

end PathLaws.Polymer.OCY
