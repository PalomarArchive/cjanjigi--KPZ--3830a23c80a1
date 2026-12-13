module

public import ErgodicTheory.AddAction
public import ErgodicTheory.MaximalLp
public import ErgodicTheory.Shape.MultilinearInterpolation

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The forward maximum has a finite measurable representative in the same
moment class; Appendix B, `lm:Bus54`. -/
theorem exists_forwardMax_memLp
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (h0 : ∀ ω, 0 ≤ h ω)
    (a : ℝ) (ha : 1 < a) (hi : MemLp h (ENNReal.ofReal a) μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      MemLp f (ENNReal.ofReal a) μ ∧
      ∀ᵐ ω ∂μ, ENNReal.ofReal (f ω) = forwardMax T h ω := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hp0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha0).ne'
  have hmoment : (∫⁻ ω, ENNReal.ofReal (h ω) ^ a ∂μ) < ∞ := by
    have hb := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0
      ENNReal.ofReal_ne_top hi.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofReal ha0.le, Real.enorm_of_nonneg (h0 _)] using hb
  -- The strong moment inequality makes the extended maximum finite almost surely.
  have hmax : (∫⁻ ω, forwardMax T h ω ^ a ∂μ) < ∞ :=
    (maximal_moment μ T hT h hm h0 a ha hi).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmoment)
  have hmeas := measurable_forwardMax T T.measurable h hm
  have hfinite : ∀ᵐ ω ∂μ, forwardMax T h ω ≠ ∞ := by
    filter_upwards [ae_lt_top (hmeas.pow_const a) hmax.ne] with ω hω
    intro heq
    rw [heq, ENNReal.top_rpow_of_pos ha0] at hω
    exact (lt_irrefl _ hω)
  -- Only an almost-everywhere representative is used in subsequent moment estimates.
  refine ⟨fun ω => (forwardMax T h ω).toReal, hmeas.ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0
      ENNReal.ofReal_ne_top hmeas.ennreal_toReal.aestronglyMeasurable).mpr
    rw [ENNReal.toReal_ofReal ha0.le]
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hmax
    filter_upwards [hfinite] with ω hω
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  · filter_upwards [hfinite] with ω hω
    exact ENNReal.ofReal_toReal hω

/-- A measurable finite moment majorant for every forward average;
Appendix B, `lm:Bus54`. -/
theorem exists_orbitAverage_majorant
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (h0 : ∀ ω, 0 ≤ h ω)
    (a : ℝ) (ha : 1 < a) (hi : MemLp h (ENNReal.ofReal a) μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      MemLp f (ENNReal.ofReal a) μ ∧
      ∀ᵐ ω ∂μ, ∀ n : ℕ, orbitAverage T h n ω ≤ f ω := by
  obtain ⟨f, hfm, hf0, hfi, hfeq⟩ := exists_forwardMax_memLp μ T hT h hm h0 a ha hi
  refine ⟨f, hfm, hf0, hfi, ?_⟩
  filter_upwards [hfeq] with ω hω
  intro n
  apply (ENNReal.ofReal_le_ofReal_iff (hf0 ω)).mp
  rw [hω]
  exact le_iSup (fun n => ENNReal.ofReal (orbitAverage T h n ω)) n

/-- Split a symmetric integer sum into its two nonnegative halves;
Appendix B, `lm:Bus54`. -/
theorem sum_Icc_le_forward_add_backward (F : ℤ → ℝ) (hF : ∀ k, 0 ≤ F k) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F k) ≤
      (∑ n ∈ Finset.range (N + 1), F (n : ℤ)) +
        ∑ n ∈ Finset.range (N + 1), F (-(n : ℤ)) := by
  classical
  let encode : ℤ → ℕ × Bool := fun k => (k.natAbs, decide (0 ≤ k))
  let decode : ℕ × Bool → ℤ := fun p => if p.2 then (p.1 : ℤ) else -(p.1 : ℤ)
  have hdecode (k : ℤ) : decode (encode k) = k := by
    by_cases hk : 0 ≤ k
    · simp only [decode, encode, hk, decide_true, reduceIte]
      omega
    · simp only [decode, encode, hk, decide_false, Bool.false_eq_true, reduceIte]
      rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      omega
  have hbound := Finset.sum_le_sum_of_injOn
    (f := F) (g := fun p => F (decode p))
    (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (t := Finset.range (N + 1) ×ˢ (Finset.univ : Finset Bool)) encode
    (fun k _ l _ hkl => by simpa only [hdecode] using congrArg decode hkl)
    (by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      have hk' := Finset.mem_Icc.mp hk
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      dsimp [encode]
      omega)
    (fun k _ => (congrArg F (hdecode k)).symm.le)
    (fun p _ _ => hF (decode p))
  rw [Finset.sum_product] at hbound
  simpa only [decode, Fintype.sum_bool, Bool.false_eq_true, reduceIte,
    Finset.sum_add_distrib, add_comm] using hbound

/-- Natural iterates of an integer action agree with its nonnegative times;
Appendix B, `lm:Bus54`. -/
theorem integer_action_iterate
    (S : ℤ → Ω ≃ᵐ Ω) (hS0 : ∀ ω, S 0 ω = ω)
    (hSadd : ∀ k l ω, S (k + l) ω = S k (S l ω))
    (v : ℤ) (n : ℕ) (ω : Ω) : (S v)^[n] ω = S ((n : ℤ) * v) ω := by
  simpa only [nsmul_eq_mul] using
    iterate_add_action (fun k => (S k : Ω → Ω)) hS0 hSadd v n ω

/-- Symmetric averages admit a nonnegative measurable majorant with the same
finite moment; Appendix B, `lm:Bus54`. -/
theorem exists_symmetric_majorant
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℤ → Ω ≃ᵐ Ω) (hS0 : ∀ ω, S 0 ω = ω)
    (hSadd : ∀ k l ω, S (k + l) ω = S k (S l ω))
    (hS : ∀ k, MeasurePreserving (S k) μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (h0 : ∀ ω, 0 ≤ h ω)
    (a : ℝ) (ha : 1 < a) (hi : MemLp h (ENNReal.ofReal a) μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      MemLp f (ENNReal.ofReal a) μ ∧
      ∀ᵐ ω ∂μ, ∀ N : ℕ,
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), h (S k ω)) ≤
          (2 * (N : ℝ) + 1) * f ω := by
  -- Apply the strong maximal estimate in both coordinate directions.
  obtain ⟨f, hfm, hf0, hfi, hfb⟩ :=
    exists_orbitAverage_majorant μ (S 1) (hS 1) h hm h0 a ha hi
  obtain ⟨g, hgm, hg0, hgi, hgb⟩ :=
    exists_orbitAverage_majorant μ (S (-1)) (hS (-1)) h hm h0 a ha hi
  refine ⟨fun ω => f ω + g ω, hfm.add hgm, fun ω => add_nonneg (hf0 ω) (hg0 ω),
    hfi.add hgi, ?_⟩
  filter_upwards [hfb, hgb] with ω hf hg
  intro N
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hforward : (∑ n ∈ Finset.range (N + 1), h (S (n : ℤ) ω)) ≤
      ((N + 1 : ℕ) : ℝ) * f ω := by
    have hb := hf N
    simp only [orbitAverage, integer_action_iterate S hS0 hSadd, mul_one] at hb
    exact (inv_mul_le_iff₀ hpos).mp hb
  have hbackward : (∑ n ∈ Finset.range (N + 1), h (S (-(n : ℤ)) ω)) ≤
      ((N + 1 : ℕ) : ℝ) * g ω := by
    have hb := hg N
    simp only [orbitAverage, integer_action_iterate S hS0 hSadd, mul_neg_one] at hb
    exact (inv_mul_le_iff₀ hpos).mp hb
  -- Splitting the symmetric sum costs at most the sum of the two maxima.
  calc
    _ ≤ (∑ n ∈ Finset.range (N + 1), h (S (n : ℤ) ω)) +
        ∑ n ∈ Finset.range (N + 1), h (S (-(n : ℤ)) ω) :=
      sum_Icc_le_forward_add_backward _ (fun k => h0 (S k ω)) N
    _ ≤ ((N + 1 : ℕ) : ℝ) * f ω + ((N + 1 : ℕ) : ℝ) * g ω :=
      add_le_add hforward hbackward
    _ ≤ (2 * (N : ℝ) + 1) * (f ω + g ω) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (hf0 ω) (hg0 ω))
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) N]

/-- Factor a lattice cube sum into its first coordinate and the remaining cube;
Appendix B, `lm:Bus54`. -/
theorem sum_cube_succ (d N : ℕ) (F : Shape.Lattice (d + 1) → ℝ) :
    (∑ z ∈ Shape.cube (d + 1) N, F z) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ z ∈ Shape.cube d N, F (Fin.cons k z) := by
  classical
  rw [← Finset.sum_product (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (Shape.cube d N) (fun p => F (Fin.cons p.1 p.2))]
  symm
  apply Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
  · intro p hp
    obtain ⟨hk, hz⟩ := Finset.mem_product.mp hp
    simp only [Shape.cube, Finset.mem_Icc, Pi.le_def] at hz ⊢
    obtain ⟨hkl, hku⟩ := Finset.mem_Icc.mp hk
    constructor
    · intro i
      refine Fin.cases hkl (fun j => ?_) i
      exact hz.1 j
    · intro i
      refine Fin.cases hku (fun j => ?_) i
      exact hz.2 j
  · intro p hp q hq heq
    exact Prod.ext (Fin.cons_inj.mp heq).1 (Fin.cons_inj.mp heq).2
  · intro z hz
    refine ⟨(z 0, Fin.tail z), ?_, Fin.cons_self_tail z⟩
    simp only [Shape.cube, Finset.mem_Icc, Pi.le_def] at hz
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz.1 0, hz.2 0⟩,
      Finset.mem_Icc.mpr ⟨fun i => hz.1 i.succ, fun i => hz.2 i.succ⟩⟩
  · intro p hp
    rfl

/-- Iterated symmetric coordinate maxima majorize every cube sum and retain a
finite moment; Appendix B, `lm:Bus54`. -/
theorem exists_cubical_majorant
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (T : Shape.Lattice d → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (h0h : ∀ ω, 0 ≤ h ω)
    (a : ℝ) (ha : 1 < a) (hi : MemLp h (ENNReal.ofReal a) μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      MemLp f (ENNReal.ofReal a) μ ∧
      ∀ᵐ ω ∂μ, ∀ N : ℕ,
        (∑ z ∈ Shape.cube d N, h (T z ω)) ≤ (2 * (N : ℝ) + 1) ^ d * f ω := by
  classical
  induction d with
  | zero =>
    refine ⟨h, hm, h0h, hi, Filter.Eventually.of_forall (fun ω N => ?_)⟩
    have hz (z : Shape.Lattice 0) : z = 0 := Subsingleton.elim _ _
    simp only [Shape.cube, hz _, Finset.Icc_self, Finset.sum_singleton, h0,
      pow_zero, one_mul, le_refl]
  | succ d ih =>
    -- Separate the first coordinate from the remaining lattice action.
    let E : Shape.Lattice d → Shape.Lattice (d + 1) := fun z => Fin.cons 0 z
    let V : ℤ → Shape.Lattice (d + 1) := fun k => Fin.cons k 0
    have hE0 : E 0 = 0 := by ext i; exact Fin.cases rfl (fun _ => rfl) i
    have hV0 : V 0 = 0 := hE0
    have hEadd (z w : Shape.Lattice d) : E (z + w) = E z + E w := by
      ext i; exact Fin.cases (by simp [E]) (fun _ => rfl) i
    have hVadd (k l : ℤ) : V (k + l) = V k + V l := by
      ext i; exact Fin.cases rfl (fun _ => by simp [V]) i
    have hsplit (k : ℤ) (z : Shape.Lattice d) : E z + V k = Fin.cons k z := by
      ext i; exact Fin.cases (by simp [E, V]) (fun _ => by simp [E, V]) i
    obtain ⟨g, hgm, hg0, hgi, hgb⟩ := ih
      (fun z => T (E z)) (by simpa only [hE0] using h0)
      (fun z w ω => by rw [hEadd]; exact hadd _ _ ω)
      (fun z => hT (E z))
    obtain ⟨f, hfm, hf0, hfi, hfb⟩ := exists_symmetric_majorant μ
      (fun k => T (V k)) (by simpa only [hV0] using h0)
      (fun k l ω => by rw [hVadd]; exact hadd _ _ ω)
      (fun k => hT (V k)) g hgm hg0 a ha hgi
    refine ⟨f, hfm, hf0, hfi, ?_⟩
    -- All integer shifts of the lower-dimensional bound hold on one event.
    have hshift : ∀ᵐ ω ∂μ, ∀ k : ℤ, ∀ N : ℕ,
        (∑ z ∈ Shape.cube d N, h (T (E z) (T (V k) ω))) ≤
          (2 * (N : ℝ) + 1) ^ d * g (T (V k) ω) :=
      ae_all_iff.mpr (fun k => (hT (V k)).quasiMeasurePreserving.ae hgb)
    filter_upwards [hshift, hfb] with ω hω hf
    intro N
    have hD : 0 ≤ (2 * (N : ℝ) + 1) ^ d := by positivity
    -- Factor the cube average and dominate the outer symmetric average.
    calc
      _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ z ∈ Shape.cube d N, h (T (E z) (T (V k) ω)) := by
        rw [sum_cube_succ]
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro z hz
        rw [← hadd, hsplit]
      _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (2 * (N : ℝ) + 1) ^ d * g (T (V k) ω) :=
        Finset.sum_le_sum (fun k _ => hω k N)
      _ = (2 * (N : ℝ) + 1) ^ d *
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (T (V k) ω) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (N : ℝ) + 1) ^ d * ((2 * (N : ℝ) + 1) * f ω) :=
        mul_le_mul_of_nonneg_left (hf N) hD
      _ = (2 * (N : ℝ) + 1) ^ (d + 1) * f ω := by rw [pow_succ, mul_assoc]

/-- Cubical orbit averages of a nonnegative function with a moment greater than
one are almost surely bounded; Appendix B, `lm:Bus54`. -/
theorem cubical_averages_bounded
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (T : Shape.Lattice d → Ω ≃ᵐ Ω)
    (h0 : ∀ ω, T 0 ω = ω)
    (hadd : ∀ z w ω, T (z + w) ω = T z (T w ω))
    (hT : ∀ z, MeasurePreserving (T z) μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (h0h : ∀ ω, 0 ≤ h ω)
    (a : ℝ) (ha : 1 < a) (hi : MemLp h (ENNReal.ofReal a) μ) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      (∑ z ∈ Shape.cube d N, h (T z ω)) / ((2 * (N : ℝ) + 1) ^ d) ≤ K := by
  obtain ⟨f, _, hf0, _, hfb⟩ := exists_cubical_majorant μ d T h0 hadd hT h hm h0h a ha hi
  filter_upwards [hfb] with ω hω
  refine ⟨f ω, hf0 ω, fun N => ?_⟩
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hω N)

end ErgodicTheory
