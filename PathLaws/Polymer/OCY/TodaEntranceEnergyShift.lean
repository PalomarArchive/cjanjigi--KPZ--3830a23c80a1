module

public import PathLaws.Polymer.OCY.TodaWhittaker

@[expose] public section

/-! # Weyl-vector translation of the Toda entrance

Source: O'Connell 0910.0069, Section 8, before equation `ae`.
-/

open MeasureTheory
open scoped ENNReal

namespace PathLaws.Polymer.OCY

/-- The Weyl vector in the free triangular coordinates, Section 8. -/
noncomputable def entranceRho (N : ℕ) : TriangleCoordinates N :=
  fun a => (a.1.val : ℝ) / 2 - a.2.val

/-- The translated terminal row in Section 8. -/
noncomputable def entranceRow (N : ℕ) (M : ℝ) : TodaState N :=
  fun i => -M * ((N : ℝ) / 2 - i.val)

/-- The translation of the free triangular coordinates in Section 8. -/
noncomputable def entranceShift (N : ℕ) (M : ℝ) (u : TriangleCoordinates N) : TriangleCoordinates N :=
  u + M • entranceRho N

/-- The literal triangle entry shifts by its row's Weyl vector, including the
terminal row, as in Section 8. -/
theorem triangleEntry_entrance_shift (N : ℕ) (M : ℝ) (u : TriangleCoordinates N)
    (k : Fin (N + 1)) (i : Fin (k.val + 1)) :
    triangleEntry N (entranceRow N M) (u - M • entranceRho N) k i =
      triangleEntry N 0 u k i - M * ((k.val : ℝ) / 2 - i.val) := by
  -- Separate free rows from the terminal row.
  by_cases h : k.val < N
  · simp [triangleEntry, h, entranceRho, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · have hk : k.val = N := by omega
    simp [triangleEntry, entranceRow, hk]

/-- Section 8: shifting by the Weyl vector multiplies each energy edge by
`exp (M / 2)`. -/
theorem whittakerEnergy_entrance_shift (N : ℕ) (M : ℝ) (u : TriangleCoordinates N) :
    whittakerEnergy N (entranceRow N M) (u - M • entranceRho N) =
      Real.exp (M / 2) * whittakerEnergy N 0 u := by
  -- Both edge orientations gain the same additive exponent.
  unfold whittakerEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [triangleEntry_entrance_shift, triangleEntry_entrance_shift]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, entranceRho,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hl : u ⟨k, i⟩ - M * ((k.val : ℝ) / 2 - i.val) -
      (triangleEntry N 0 u k.succ i.castSucc -
        M * (((k.val : ℝ) + 1) / 2 - i.val)) =
      M / 2 + (u ⟨k, i⟩ - triangleEntry N 0 u k.succ i.castSucc) := by ring
  have hr : triangleEntry N 0 u k.succ i.succ -
        M * (((k.val : ℝ) + 1) / 2 - ((i.val : ℝ) + 1)) -
      (u ⟨k, i⟩ - M * ((k.val : ℝ) / 2 - i.val)) =
      M / 2 + (triangleEntry N 0 u k.succ i.succ - u ⟨k, i⟩) := by ring
  rw [hl, hr, Real.exp_add, Real.exp_add]
  ring

/-- The first-row scalar is unchanged by the translation in Section 8. -/
theorem entrance_first_row (N : ℕ) (h : 0 < N) (M : ℝ) (u : TriangleCoordinates N) :
    (u - M • entranceRho N) ⟨⟨0, h⟩, 0⟩ = u ⟨⟨0, h⟩, 0⟩ := by
  -- The Weyl vector vanishes in the first row.
  simp [entranceRho]

/-- Each lower-to-right-parent difference shifts by `-M / 2` in Section 8. -/
theorem entrance_right_difference (N : ℕ) (M : ℝ) (u : TriangleCoordinates N)
    (k : Fin N) (i : Fin (k.val + 1)) :
    (u - M • entranceRho N) ⟨k, i⟩ -
        triangleEntry N (entranceRow N M) (u - M • entranceRho N) k.succ i.succ =
      u ⟨k, i⟩ - triangleEntry N 0 u k.succ i.succ - M / 2 := by
  -- Substitute the row shifts and simplify the two Weyl-vector entries.
  rw [triangleEntry_entrance_shift]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, entranceRho,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The positive Toda weight used in the Section 8 change of variables. -/
noncomputable def entranceWeight (N : ℕ) (x : TodaState N) (a : ℝ)
    (u : TriangleCoordinates N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a * whittakerEnergy N x u))

/-- Section 8: the Toda weight is measurable. -/
theorem measurable_entranceWeight (N : ℕ) (x : TodaState N) (a : ℝ) :
    Measurable (entranceWeight N x a) := by
  -- Continuity of the energy transfers to its exponential density.
  exact (((Real.continuous_exp.comp (((contDiff_whittaker_energy N).continuous.comp
    (continuous_const.prodMk continuous_id)).const_mul (-a))).measurable).ennreal_ofReal)

/-- Section 8: the Toda weight has a positive finite normalizing integral.
The integrability input is `whittaker_weight_integrable`. -/
theorem entranceWeight_lintegral_pos_lt_top (N : ℕ) (x : TodaState N)
    (a : ℝ) (ha : 0 < a) :
    0 < ∫⁻ u, entranceWeight N x a u ∧
      (∫⁻ u, entranceWeight N x a u) < ∞ := by
  -- The density is strictly positive everywhere and its real version is integrable.
  constructor
  · rw [lintegral_pos_iff_support (measurable_entranceWeight N x a)]
    have hs : Function.support (entranceWeight N x a) = Set.univ := by
      ext u
      simp [Function.mem_support, entranceWeight, ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))]
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  · exact (whittaker_weight_integrable N x a ha).lintegral_lt_top

/-- The normalized density of the Section 8 Toda entrance law. -/
noncomputable def entranceLaw (N : ℕ) (x : TodaState N) (a : ℝ) :
    Measure (TriangleCoordinates N) :=
  (∫⁻ u, entranceWeight N x a u)⁻¹ • volume.withDensity (entranceWeight N x a)

/-- The normalizing integral defines a probability measure, using
`whittaker_weight_integrable` as in Section 8. -/
theorem entranceLaw_probability (N : ℕ) (x : TodaState N) (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (entranceLaw N x a) := by
  -- The positive finite mass cancels its reciprocal.
  have h := entranceWeight_lintegral_pos_lt_top N x a ha
  rw [isProbabilityMeasure_iff]
  simp only [entranceLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt h.1) (ne_of_lt h.2)

/-- Section 8: the two densities agree after translating the free triangle. -/
theorem entranceWeight_shift (N : ℕ) (M : ℝ) (u : TriangleCoordinates N) :
    entranceWeight N (entranceRow N M) 1 (u - M • entranceRho N) =
      entranceWeight N 0 (Real.exp (M / 2)) u := by
  -- Substitute the exact energy identity into the exponential.
  simp only [entranceWeight, whittakerEnergy_entrance_shift, one_mul, neg_mul]

/-- Section 8: translation invariance identifies the normalizing integrals. -/
theorem entranceWeight_normalizer (N : ℕ) (M : ℝ) :
    (∫⁻ u, entranceWeight N (entranceRow N M) 1 u) =
      ∫⁻ u, entranceWeight N 0 (Real.exp (M / 2)) u := by
  -- Translate Lebesgue measure by the negative Weyl vector.
  have hm : Measurable (fun u : TriangleCoordinates N => u - M • entranceRho N) :=
    (continuous_id.sub continuous_const).measurable
  calc
    _ = ∫⁻ u, entranceWeight N (entranceRow N M) 1 (u - M • entranceRho N) := by
      rw [← lintegral_map (measurable_entranceWeight N (entranceRow N M) 1) hm]
      simp only [sub_eq_add_neg, map_add_right_eq_self]
    _ = _ := lintegral_congr fun u => entranceWeight_shift N M u

/-- Section 8: the translated normalized entrance law has the centered density. -/
theorem entranceLaw_map (N : ℕ) (M : ℝ) :
    Measure.map (entranceShift N M) (entranceLaw N (entranceRow N M) 1) =
      entranceLaw N 0 (Real.exp (M / 2)) := by
  -- Translation preserves Lebesgue measure, and the shifted densities agree.
  have hf : Measurable (entranceShift N M) :=
    (continuous_id.add continuous_const).measurable
  have hd : Measure.map (entranceShift N M)
      (volume.withDensity (entranceWeight N (entranceRow N M) 1)) =
      volume.withDensity (entranceWeight N 0 (Real.exp (M / 2))) := by
    ext s hs
    rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (hf hs), ← lintegral_indicator hs]
    have hm := lintegral_map (μ := (volume : Measure (TriangleCoordinates N)))
      ((measurable_entranceWeight N 0 (Real.exp (M / 2))).indicator hs) hf
    have hv : Measure.map (entranceShift N M) (volume : Measure (TriangleCoordinates N)) =
        volume := by
      exact map_add_right_eq_self volume _
    rw [hv] at hm
    rw [hm]
    apply lintegral_congr
    intro u
    by_cases hu : entranceShift N M u ∈ s
    · have he := entranceWeight_shift N M (entranceShift N M u)
      have hc : entranceShift N M u - M • entranceRho N = u := by
        simp [entranceShift]
      simp only [hc] at he
      simp [Set.indicator_of_mem, hu, he]
    · simp [Set.indicator_of_notMem, hu]
  -- The normalizers are identical, so the scalar factors agree.
  unfold entranceLaw
  rw [Measure.map_smul _ hf.aemeasurable, hd, entranceWeight_normalizer]

end PathLaws.Polymer.OCY

end
