module

public import KPZHorizon.OCY.PicardAux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import KPZHorizon.OCY.ChaosCompositionSum
public import KPZHorizon.OCY.MildInduction
public import PathLaws.StochasticIntegral.RowWhiteNoise

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws GaussianAnalysis Set Filter
open PathLaws.Polymer.SemiDiscrete PathLaws.Simplex PathLaws.StochasticIntegral
open scoped ENNReal NNReal Topology

namespace KPZHorizon.Picard

private theorem endpoints_snoc {E : Type*} (k : ℕ) (x y s : E) (z : Fin k → E) :
    withEndpoints (k + 1) x y (Fin.snoc z s) = Fin.snoc (withEndpoints k x s z) y := by
  simp only [withEndpoints, Fin.cons_snoc_eq_snoc_cons]

private theorem monotone_snoc {E : Type*} [Preorder E] {k : ℕ}
    (z : Fin (k + 1) → E) (s : E) :
    Monotone (Fin.snoc z s) ↔ Monotone z ∧ z (Fin.last k) ≤ s := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using h (Fin.castSucc_le_castSucc_iff.mpr hij)
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h (Fin.castSucc_lt_last _).le
  · rintro ⟨hz, hs⟩
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using hs
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hz j.castSucc_lt_succ.le

private theorem strictMono_snoc {E : Type*} [Preorder E] {k : ℕ}
    (z : Fin k → E) (s : E) :
    StrictMono (Fin.snoc z s) ↔ StrictMono z ∧ ∀ i, z i < s := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa only [Fin.snoc_castSucc] using h (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h (Fin.castSucc_lt_last i)
  · rintro ⟨hz, hs⟩
    rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
    exact ⟨hz, fun i _ => hs i, fun i hi => (not_le_of_gt i.castSucc_lt_last hi).elim⟩

/-- Splitting at the last Brownian coordinate gives the kernel in H, OCYchaos
at order one lower and a single terminal Poisson factor from Yrep. -/
theorem kernel_snoc (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints)
    (j : Icc mn.1.1 mn.1.2) (s : ℝ) (hxs : xy.1.1 < s) (hsy : s < xy.1.2)
    (z : Fin k → ℤ × ℝ) :
    sdChaosKernel (k + 1) mn xy (Fin.snoc z (j.1, s)) =
      sdChaosKernel k ⟨(mn.1.1, j.1), j.2.1⟩ ⟨(xy.1.1, s), hxs.le⟩ z *
        PathLaws.Poisson.q (mn.1.2 - j.1) (xy.1.2 - s) := by
  let mn' : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
  let xy' : OrderedEndpoints := ⟨(xy.1.1, s), hxs.le⟩
  let z' : Fin (k + 1) → ℤ × ℝ := Fin.snoc z (j.1, s)
  have hz₁ : (fun i => (z' i).1) = Fin.snoc (fun i => (z i).1) j.1 := by
    funext i
    exact Fin.lastCases (by simp only [z', Fin.snoc_last])
      (fun a => by simp only [z', Fin.snoc_castSucc]) i
  have hz₂ : (fun i => (z' i).2) = Fin.snoc (fun i => (z i).2) s := by
    funext i
    exact Fin.lastCases (by simp only [z', Fin.snoc_last])
      (fun a => by simp only [z', Fin.snoc_castSucc]) i
  have hlevels : (fun i => (z' i).1) ∈ levelSimplex (k + 1) mn.1.1 mn.1.2 ↔
      (fun i => (z i).1) ∈ levelSimplex k mn.1.1 j.1 := by
    simp only [levelSimplex, mem_ofPred_eq, hz₁]
    rw [endpoints_snoc, monotone_snoc]
    simp only [withEndpoints, Fin.cons_last, Fin.snoc_last, j.2.2, and_true]
  have hdomain : z' ∈ sdChaosDomain (k + 1) mn xy ↔ z ∈ sdChaosDomain k mn' xy' := by
    simp only [sdChaosDomain, mem_ofPred_eq, hlevels, MultipleIntegral.orderedDomain, hz₂,
      strictMono_snoc, mn', xy']
    refine ⟨fun ⟨hl, ⟨hm, hs⟩, hb⟩ => ⟨hl, hm, fun i => ⟨?_, hs i⟩⟩, ?_⟩
    · simpa only [z', Fin.snoc_castSucc] using (hb i.castSucc).1
    · rintro ⟨hl, hm, hb⟩
      refine ⟨hl, ⟨hm, fun i => (hb i).2⟩, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simpa only [z', Fin.snoc_last] using And.intro hxs hsy
      · simpa only [z', Fin.snoc_castSucc] using And.intro (hb a).1 ((hb a).2.trans hsy)
  change sdChaosKernel (k + 1) mn xy z' = sdChaosKernel k mn' xy' z * _
  by_cases h : z ∈ sdChaosDomain k mn' xy'
  · -- Separate the last factor in the product over successive gaps.
    rw [sdChaosKernel, indicator_of_mem (hdomain.mpr h), sdChaosKernel, indicator_of_mem h,
      Fin.prod_univ_castSucc]
    simp only [hz₁, hz₂, endpoints_snoc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last,
      Fin.snoc_last]
    simp only [withEndpoints, Fin.cons_last, Fin.snoc_last, mn', xy']
  · rw [sdChaosKernel, indicator_of_notMem (mt hdomain.mp h), sdChaosKernel,
      indicator_of_notMem h, zero_mul]

/-- Brownian rows supply a single noise and integrals of every order, as
required to interpret the iterates in H, OCYchaos on the given space. -/
theorem exists_row_integrals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ r, IsTwoSidedBrownianReal (B r) P)
    (hindep : iIndepFun B P) :
    ∃ W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ,
      IsWhiteNoise sdNoiseMeasure P W ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
      Nonempty ((k : ℕ) → SdMultipleIntegral P W k) := by
  obtain ⟨W, hW, hrow⟩ := RowWhiteNoise.exists_row_whiteNoise P B hB hindep
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  obtain ⟨I, hI⟩ := MultipleIntegral.exists_offDiagonal_integral_family sdNoiseMeasure
    ChaosBound.sd_noise_atomless P W hW
  exact ⟨W, hW, hrow, ⟨fun k => ⟨I k, hW, hI k⟩⟩⟩

/-- Order zero in H, OCYchaos is the endpoint Poisson mass, as an L² constant. -/
theorem term_zero_order {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (I : SdMultipleIntegral P W 0)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    (hK : MemLp (sdChaosKernel 0 mn xy) 2
      (Measure.pi (fun _ : Fin 0 => sdNoiseMeasure))) :
    sdChaosTerm P 0 I mn xy hK =
      (PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)) • Lp.const 2 P (1 : ℝ) := by
  let Q := Measure.pi (fun _ : Fin 0 => sdNoiseMeasure)
  let : IsProbabilityMeasure Q := ⟨Measure.pi_empty_univ (fun _ : Fin 0 => sdNoiseMeasure)⟩
  let q := PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)
  have hgen : I.val (Lp.const 2 Q (1 : ℝ)) = Lp.const 2 P 1 := by
    have hset : Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set (ℤ × ℝ))) = Set.univ :=
      Set.pi_univ _
    have hbox := I.property.2 (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
      (fun i => Fin.elim0 i) (by rw [hset]; exact measure_ne_top Q _)
      (fun i => Fin.elim0 i)
    simp only [hset, indicatorConstLp_univ, Fin.prod_univ_zero] at hbox
    exact Lp.ext (hbox.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
  have hkernel : hK.toLp (sdChaosKernel 0 mn xy) = q • Lp.const 2 Q (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [hK.coeFn_toLp, Lp.coeFn_smul q (Lp.const 2 Q (1 : ℝ)),
      Lp.coeFn_const 2 Q (1 : ℝ)] with z hz hs hc
    rw [hz, hs, Pi.smul_apply, hc, Function.const_apply, smul_eq_mul, mul_one]
    exact ChaosBound.kernel_zero_order mn xy z
  rw [sdChaosTerm, hkernel, map_smul, hgen]

/-- Positive orders vanish when the horizontal length is zero in H, OCYchaos
with KH-E39. -/
theorem term_zero_length {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (k : ℕ) (I : SdMultipleIntegral P W k)
    (hk : 1 ≤ k) (mn : LevelInterval) (x : ℝ)
    (hK : MemLp (sdChaosKernel k mn ⟨(x, x), le_rfl⟩) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) :
    sdChaosTerm P k I mn ⟨(x, x), le_rfl⟩ hK = 0 := by
  have he : hK.toLp _ = 0 := by
    apply Lp.ext
    refine (hK.coeFn_toLp.trans ?_).trans
      (Lp.coeFn_zero ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure))).symm
    exact Eventually.of_forall (congrFun (ChaosBound.kernel_boundary_mass.2.1 k hk mn x))
  rw [sdChaosTerm, he, map_zero]

private def integerPoints : Set (Set ℤ) := range (fun r : ℤ => ({r} : Set ℤ))
private def realIntervals : Set (Set ℝ) := {S | ∃ a b : ℝ, a ≤ b ∧ Ioc a b = S}
private def rowIntervals : Set (Set (ℤ × ℝ)) := image2 (· ×ˢ ·) integerPoints realIntervals

private theorem rowIntervals_iff (S : Set (ℤ × ℝ)) :
    S ∈ rowIntervals ↔ ∃ (r : ℤ) (a b : ℝ), a ≤ b ∧ S = {r} ×ˢ Ioc a b := by
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, _, ⟨a, b, hab, rfl⟩, rfl⟩
    exact ⟨r, a, b, hab, rfl⟩
  · rintro ⟨r, a, b, hab, rfl⟩
    exact ⟨{r}, ⟨r, rfl⟩, Ioc a b, ⟨a, b, hab, rfl⟩, rfl⟩

private theorem integerPoints_spanning : IsCountablySpanning integerPoints := by
  obtain ⟨r, hr⟩ := (to_countable (univ : Set ℤ)).exists_eq_range Set.univ_nonempty
  refine ⟨fun n => {r n}, fun n => ⟨r n, rfl⟩, ?_⟩
  rw [iUnion_singleton_eq_range]; exact hr.symm

private theorem realIntervals_spanning : IsCountablySpanning realIntervals := by
  let S (n : ℕ) := Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1)
  refine ⟨S, fun n => ⟨_, _, by linarith only [Nat.cast_nonneg (α := ℝ) n], rfl⟩, ?_⟩
  apply eq_univ_of_forall
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨n, by
    refine ⟨?_, ?_⟩
    · linarith only [neg_abs_le t, hn]
    · linarith only [le_abs_self t, hn]⟩

private theorem integerPoints_generate :
    MeasurableSpace.generateFrom integerPoints = (inferInstance : MeasurableSpace ℤ) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨r, rfl⟩
    exact measurableSet_singleton _
  · intro s _
    have he : s = ⋃ r : s, ({(r : ℤ)} : Set ℤ) := by ext r; simp
    rw [he]
    apply MeasurableSet.iUnion
    intro r
    exact MeasurableSpace.measurableSet_generateFrom ⟨(r : ℤ), rfl⟩

private theorem rowIntervals_generate :
    MeasurableSpace.generateFrom rowIntervals = (inferInstance : MeasurableSpace (ℤ × ℝ)) :=
  generateFrom_eq_prod integerPoints_generate ((borel_eq_generateFrom_Ioc_le ℝ).symm.trans
    (BorelSpace.measurable_eq (α := ℝ)).symm) integerPoints_spanning realIntervals_spanning

private theorem rowIntervals_piSystem : IsPiSystem rowIntervals := by
  apply IsPiSystem.prod
  · rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ ⟨t, htr, hts⟩
    have hrs : r = s := (mem_singleton_iff.mp htr).symm.trans (mem_singleton_iff.mp hts)
    rw [← hrs]
    exact ⟨r, (inter_self _).symm⟩
  · change IsPiSystem {S : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ Ioc a b = S}
    exact isPiSystem_Ixx (Ixx := Ioc) (fun ⟨_, hx, hy⟩ => hx.le.trans hy)
      Ioc_inter_Ioc id id

private theorem ordered_bounds_rational {n : ℕ} (x y : ℝ) (t : Fin n → ℝ)
    (ht : StrictMono t) (hb : ∀ i, x < t i ∧ t i < y) :
    ∃ a b : Fin n → ℚ,
      (∀ i, x ≤ a i ∧ (a i : ℝ) < t i ∧ t i ≤ b i ∧ (b i : ℝ) ≤ y) ∧
      ∀ i j, i < j → (b i : ℝ) ≤ a j := by
  have he (c : ℝ) (hc : 0 < c) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < c :=
    (gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ < t i - x :=
    eventually_all.mpr fun i => he _ (sub_pos.mpr (hb i).1)
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ < y - t i :=
    eventually_all.mpr fun i => he _ (sub_pos.mpr (hb i).2)
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i < j → δ < (t j - t i) / 2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · exact (he _ (half_pos (sub_pos.mpr (ht h)))).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hj => (h hj).elim
  obtain ⟨δ, hδ, hl', hu', hs'⟩ :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) |>.and (hl.and (hu.and hs))).exists
  have hδ' : 0 < δ := hδ
  choose a ha using fun i : Fin n => exists_rat_btwn (sub_lt_self (t i) hδ')
  choose b hb' using fun i : Fin n => exists_rat_btwn (lt_add_of_pos_right (t i) hδ')
  refine ⟨a, b, fun i => ⟨?_, (ha i).2, (hb' i).1.le, ?_⟩, fun i j hij => ?_⟩
  · linarith only [hl' i, (ha i).1]
  · linarith only [hu' i, (hb' i).2]
  · linarith only [hs' i j hij, (ha j).1, (hb' i).2]


private theorem absolute_rowBox_mem {ι : Type*}
    (row : ι → ℤ) (x : ℝ) (T : ℝ≥0) (k : ℕ)
    (r : Fin (k + 1) → ι) (a b : Fin (k + 1) → ℝ)
    (ha : ∀ i, x ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ x + (T : ℝ))
    (hsep : ∀ i j, i < j → b i ≤ a j) :
    let A (i : Fin (k + 1)) := ({row (r i)} : Set ℤ) ×ˢ Ioc (a i) (b i)
    let hA : ∀ i, MeasurableSet (A i) := fun i =>
      (measurableSet_singleton (row (r i))).prod measurableSet_Ioc
    let hAf : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
      let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => by simp [A, sdNoiseMeasure, Measure.prod_prod]
    indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAf (1 : ℝ) ∈ orderedRowBoxes row x T k := by
  let t (p : ℝ) (hp : p ≤ x + (T : ℝ)) : Iic T :=
    ⟨Real.toNNReal (p - x), Real.toNNReal_le_iff_le_coe.mpr (by linarith only [hp])⟩
  let a' (i : Fin (k + 1)) := t (a i) ((hab i).trans (hb i))
  let b' (i : Fin (k + 1)) := t (b i) (hb i)
  have hae (i : Fin (k + 1)) : x + ((a' i).1 : ℝ) = a i := by
    change x + ((a i - x).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (ha i))]
    ring
  have hbe (i : Fin (k + 1)) : x + ((b' i).1 : ℝ) = b i := by
    change x + ((b i - x).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ((ha i).trans (hab i)))]
    ring
  refine ⟨r, a', b', fun i => Real.toNNReal_le_toNNReal (sub_le_sub_right (hab i) _),
    fun i j hij => Real.toNNReal_le_toNNReal (sub_le_sub_right (hsep i j hij) _), ?_⟩
  simp only [hae, hbe]

/-- Chronologically supported L² kernels on the open row strip belong to the
closed span of the elementary ordered row boxes of H, OCYchaos. -/
theorem mem_closed_box_span_of_support {ι : Type*} [Countable ι]
    (row : ι → ℤ) (x : ℝ) (T : ℝ≥0) (k : ℕ)
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)))
    (hg : ∀ᵐ z ∂Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure),
      (¬ StrictMono (fun i => (z i).2) ∨
        ¬ (∀ i, (z i).1 ∈ range row ∧ x < (z i).2 ∧ (z i).2 < x + (T : ℝ))) → g z = 0) :
    g ∈ (Submodule.span ℝ (orderedRowBoxes row x T k)).topologicalClosure := by
  classical
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  let N := {p : (Fin (k + 1) → ι) × (Fin (k + 1) → ℚ) × (Fin (k + 1) → ℚ) //
    (∀ i, x ≤ (p.2.1 i : ℝ) ∧ p.2.1 i ≤ p.2.2 i ∧ (p.2.2 i : ℝ) ≤ x + (T : ℝ)) ∧
    ∀ i j, i < j → p.2.2 i ≤ p.2.1 j}
  let B (p : N) : Set (Fin (k + 1) → ℤ × ℝ) := univ.pi fun i =>
    {row (p.1.1 i)} ×ˢ Ioc (p.1.2.1 i : ℝ) (p.1.2.2 i : ℝ)
  let V := Submodule.span ℝ (orderedRowBoxes row x T k)
  let C := univ.pi '' univ.pi (fun _ : Fin (k + 1) => rowIntervals)
  have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (Fin (k + 1) → ℤ × ℝ)) :=
    generateFrom_eq_pi (fun _ => rowIntervals_generate)
      (fun _ => integerPoints_spanning.prod realIntervals_spanning)
  have hpi : IsPiSystem C := IsPiSystem.pi fun _ => rowIntervals_piSystem
  have hB (p : N) : MeasurableSet (B p) :=
    MeasurableSet.univ_pi fun _ => (measurableSet_singleton _).prod measurableSet_Ioc
  let ν := Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)
  have hBf (p : N) : ν (B p) ≠ ∞ := by
    dsimp only [ν, B]
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by simp [sdNoiseMeasure, Measure.prod_prod]
  refine GaussianAnalysis.MultipleIntegral.mem_topologicalClosure_of_piSystem_cover
    ν C hgen hpi V B hB hBf ?_ ?_ g ?_
  · intro p
    exact Submodule.subset_span (absolute_rowBox_mem row x T k p.1.1 _ _
      (fun i => (p.2.1 i).1) (fun i => by exact_mod_cast (p.2.1 i).2.1)
      (fun i => (p.2.1 i).2.2) (fun i j hij => by exact_mod_cast p.2.2 i j hij))
  · rintro p s hs ⟨A, hA, rfl⟩
    by_cases hn : (univ.pi A ∩ B p).Nonempty
    · obtain ⟨z, hz, hzp⟩ := hn
      choose r a b hab hform using fun i =>
        (rowIntervals_iff (A i)).mp (hA i (mem_univ i))
      have hr (i : Fin (k + 1)) : r i = row (p.1.1 i) := by
        have hi := hz i (mem_univ i)
        rw [hform i] at hi
        exact (mem_singleton_iff.mp hi.1).symm.trans
          (mem_singleton_iff.mp (hzp i (mem_univ i)).1)
      let a' (i : Fin (k + 1)) := max (a i) (p.1.2.1 i : ℝ)
      let b' (i : Fin (k + 1)) := min (b i) (p.1.2.2 i : ℝ)
      have he : univ.pi A ∩ B p = univ.pi (fun i => {row (p.1.1 i)} ×ˢ Ioc (a' i) (b' i)) := by
        rw [← pi_inter_distrib]
        congr 1
        funext i
        simp only [hform, hr, prod_inter_prod, inter_self, Ioc_inter_Ioc, a', b']
      have hmem := absolute_rowBox_mem row x T k p.1.1 a' b'
        (fun i => (p.2.1 i).1.trans (le_max_right _ _)) (fun i => ?_)
        (fun i => (min_le_right _ _).trans (p.2.1 i).2.2) (fun i j hij => ?_)
      · have hfin : ν (univ.pi fun i => {row (p.1.1 i)} ×ˢ Ioc (a' i) (b' i)) ≠ ∞ := by
          rw [← he]
          exact ne_top_of_le_ne_top (hBf p) (measure_mono inter_subset_right)
        rw [indicatorConstLp_congr_set he _ (MeasurableSet.univ_pi
          (fun _ => (measurableSet_singleton _).prod measurableSet_Ioc)) _ hfin]
        exact Submodule.subset_span hmem
      · have hi := hz i (mem_univ i)
        rw [hform i] at hi
        exact (max_lt hi.2.1 (hzp i (mem_univ i)).2.1).le.trans
          (le_min hi.2.2 (hzp i (mem_univ i)).2.2)
      · exact (min_le_right _ _).trans
          ((Rat.cast_le.mpr (p.2.2 i j hij)).trans (le_max_right _ _))
    · rw [indicatorConstLp_congr_set (Set.not_nonempty_iff_eq_empty.mp hn) _
        MeasurableSet.empty _ (by simp), indicatorConstLp_empty]
      exact V.zero_mem
  · filter_upwards [hg] with z hz hout
    apply hz
    by_contra! h
    obtain ⟨a, b, hab, hsep⟩ := ordered_bounds_rational x (x + (T : ℝ))
      (fun i => (z i).2) h.1 (fun i => (h.2 i).2)
    choose r hr using fun i => (h.2 i).1
    let p : N := ⟨(r, a, b), fun i => ⟨(hab i).1,
      Rat.cast_le.mp ((hab i).2.1.le.trans (hab i).2.2.1), (hab i).2.2.2⟩,
      fun i j hij => Rat.cast_le.mp (hsep i j hij)⟩
    exact hout (mem_iUnion.mpr ⟨p, fun i _ => ⟨(hr i).symm, (hab i).2.1, (hab i).2.2.1⟩⟩)

/-- The last-coordinate operator agrees with the previous Wiener integral
of the deterministic section at almost every forward time, H, OCYchaos. -/
theorem lastSectionOnRow_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (T : ℝ≥0) (x : ℝ) (r : ℤ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P)
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure))) :
    let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
    ∀ᵐ u : ℝ≥0 ∂ρ, ∃ v : Lp ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      (fun z => g (Fin.snoc z (r, x + (u : ℝ)))) =ᵐ[Measure.pi (fun _ : Fin k => sdNoiseMeasure)]
        (v : (Fin k → ℤ × ℝ) → ℝ) ∧
      (fun ω => lastSectionOnRow P k T x r I g (u, ω)) =ᵐ[P] (I v : Ω → ℝ) := by
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  let Q := Measure.pi (fun _ : Fin k => sdNoiseMeasure)
  let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
  let hsnoc := MultipleIntegral.measurePreserving_snoc sdNoiseMeasure k
  let F := Lp.compMeasurePreserving _ hsnoc g
  let G := MultipleIntegral.applyL2Sections sdNoiseMeasure Q P I F
  have hφ : Measure.QuasiMeasurePreserving (fun u : ℝ≥0 => (r, x + (u : ℝ))) ρ sdNoiseMeasure :=
    ⟨by fun_prop, (map_forward_time_coord_le r x T).absolutelyContinuous⟩
  have hF := Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving g hsnoc)
  have hG := MultipleIntegral.applyL2Sections_ae sdNoiseMeasure Q P I F
  have hrow := Measure.ae_ae_of_ae_prod (pullForwardRow_ae P r x T G)
  dsimp only
  filter_upwards [hφ.ae hF, hφ.ae hG, hrow] with u hu hv hr
  obtain ⟨v, hv, hI⟩ := hv
  exact ⟨v, Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hu) hv, Filter.EventuallyEq.trans hr hI⟩

/-- Under the forward time measure, the endpoints are null. This permits
the strict chronological kernel of H, OCYchaos to be compared with the
Itô input in H, Yrep. -/
theorem ae_forwardTime_mem_Ioo (T : ℝ≥0) :
    ∀ᵐ u ∂Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ))),
      u ∈ Ioo (0 : ℝ≥0) T := by
  apply (ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioo).mpr
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  refine ⟨Real.toNNReal_pos.mpr hv.1, ?_⟩
  exact NNReal.coe_lt_coe.mp (by simpa only [Real.coe_toNNReal v hv.1.le] using hv.2)

/-- For the Poisson kernel the last-coordinate input is the previous
chaos term times the deterministic transition in H, Yrep and OCYchaos. -/
theorem lastSectionOnRow_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) (j : Icc mn.1.1 mn.1.2)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (k : ℕ) (I : (k : ℕ) → SdMultipleIntegral P W k)
    (hK : ∀ k mn xy, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) :
    let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
    let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
    ∀ᵐ u : ℝ≥0 ∂ρ,
      let xy' : OrderedEndpoints := ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩
      (fun ω => lastSectionOnRow P k T x j.1 (I k).1
        ((hK (k + 1) mn xy).toLp _) (u, ω)) =ᵐ[P]
        fun ω => PathLaws.Poisson.q (mn.1.2 - j.1) ((T : ℝ) - u) *
          sdChaosTerm P k (I k) ⟨(mn.1.1, j.1), j.2.1⟩ xy' (hK k _ _) ω := by
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  let Q := Measure.pi (fun _ : Fin k => sdNoiseMeasure)
  let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
  let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
  let mn' : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
  let e := (hK (k + 1) mn xy).toLp _
  have hφ : Measure.QuasiMeasurePreserving (fun u : ℝ≥0 => (j.1, x + (u : ℝ))) ρ sdNoiseMeasure :=
    ⟨by fun_prop, (map_forward_time_coord_le j.1 x T).absolutelyContinuous⟩
  have hAe := Measure.ae_ae_of_ae_prod
    ((MultipleIntegral.measurePreserving_snoc sdNoiseMeasure k).quasiMeasurePreserving.ae_eq_comp
      ((hK (k + 1) mn xy).coeFn_toLp))
  dsimp only
  filter_upwards [lastSectionOnRow_ae P k T x j.1 (I k).1 e, hφ.ae hAe,
    ae_forwardTime_mem_Ioo T] with u hu he hIoo
  obtain ⟨v, hv, hrv⟩ := hu
  let xy' : OrderedEndpoints := ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩
  let q := PathLaws.Poisson.q (mn.1.2 - j.1) ((T : ℝ) - u)
  let f := (hK k mn' xy').toLp _
  have hxs : x < x + (u : ℝ) :=
    lt_add_of_pos_right _ (NNReal.coe_pos.mpr hIoo.1)
  have hsy : x + (u : ℝ) < x + (T : ℝ) :=
    by
      have h : (u : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr hIoo.2
      linarith only [h]
  have hq : (x + (T : ℝ)) - (x + (u : ℝ)) = (T : ℝ) - u := by ring
  have hv' : v = q • f := by
    apply Lp.ext
    filter_upwards [hv, he, Lp.coeFn_smul q f, (hK k mn' xy').coeFn_toLp] with z hz hez hs hf
    rw [← hz]
    change e (Fin.snoc z (j.1, x + (u : ℝ))) = _
    change e (Fin.snoc z (j.1, x + (u : ℝ))) =
      sdChaosKernel (k + 1) mn xy (Fin.snoc z (j.1, x + (u : ℝ))) at hez
    rw [hez, kernel_snoc k mn xy j _ hxs hsy z, hq, hs, Pi.smul_apply, hf, smul_eq_mul,
      mul_comm]
  rw [hv', map_smul] at hrv
  exact hrv.trans (Lp.coeFn_smul q ((I k).1 f))


/-- The successive Poisson chaos terms obey the forward Brownian integral
recursion from H, OCYchaos. The sections are in the closed predictable
domain on each row, including for repeated row coordinates in the kernel. -/
theorem term_succ_ito {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (mn : LevelInterval) (x : ℝ) (T : ℝ≥0)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (hrow : ∀ (r : ℤ) (a b : ℝ), a ≤ b →
      W (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a)
    (k : ℕ) (I : (k : ℕ) → SdMultipleIntegral P W k)
    (hK : ∀ k mn xy, MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) :
    let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)
    let hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
    let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
    let ρ := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
    ∃ f : Icc mn.1.1 mn.1.2 → elementaryIntegralDomain ℱ T P,
      (∀ j, ∀ᵐ u : ℝ≥0 ∂ρ,
        let xy' : OrderedEndpoints := ⟨(x, x + (u : ℝ)), le_add_of_nonneg_right u.2⟩
        (fun ω => (f j).1 (u, ω)) =ᵐ[P] fun ω =>
          PathLaws.Poisson.q (mn.1.2 - j.1) ((T : ℝ) - u) *
            sdChaosTerm P k (I k) ⟨(mn.1.1, j.1), j.2.1⟩ xy' (hK k _ _) ω) ∧
      sdChaosTerm P (k + 1) (I (k + 1)) mn xy (hK _ _ _) =
        ∑ j, brownianIntegralL2 hF j ⟨T, mem_Iic.mpr le_rfl⟩ (f j) := by
  let Row := Icc mn.1.1 mn.1.2
  let hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
  let xy : OrderedEndpoints := ⟨(x, x + (T : ℝ)), le_add_of_nonneg_right T.2⟩
  let g := (hK (k + 1) mn xy).toLp _
  have hs := mem_closed_box_span_of_support (fun j : Row => j.1) x T k g (by
    filter_upwards [(hK (k + 1) mn xy).coeFn_toLp] with z hz hn
    change g z = _ at hz
    rw [hz, sdChaosKernel, indicator_of_notMem]
    intro h
    obtain ⟨hl, ht, hxy⟩ := h
    apply hn.elim
    · exact fun hN => hN ht
    · intro hN
      apply hN
      intro i
      have hz₁ := hl (show (0 : Fin (k + 3)) ≤ i.castSucc.succ from Fin.zero_le _)
      have hz₂ := hl (show i.castSucc.succ ≤ Fin.last (k + 2) from Fin.le_last _)
      simp only [PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc,
        Fin.cons_last, Fin.snoc_last] at hz₁ hz₂
      exact ⟨⟨⟨(z i).1, hz₁, hz₂⟩, rfl⟩, hxy i⟩)
  have hr (r : Row) (a b : Iic T) (hab : a ≤ b) :
      W (sdRowInterval r.1 (x + (a.1 : ℝ)) (x + (b.1 : ℝ))) =ᵐ[P] fun ω =>
        forwardBrownianVector (sdRows B mn) x b.1 ω r -
          forwardBrownianVector (sdRows B mn) x a.1 ω r := by
    have h : (a.1 : ℝ) ≤ (b.1 : ℝ) := NNReal.coe_le_coe.mpr hab
    filter_upwards [hrow r.1 (x + (a.1 : ℝ)) (x + (b.1 : ℝ)) (by linarith only [h])] with ω hω
    rw [hω]
    change B r.1 ω (x + (b.1 : ℝ)) - B r.1 ω (x + (a.1 : ℝ)) =
      B r.1 ω ((b.1 : ℝ) + x) - B r.1 ω x - (B r.1 ω ((a.1 : ℝ) + x) - B r.1 ω x)
    rw [add_comm x (b.1 : ℝ), add_comm x (a.1 : ℝ)]
    ring
  obtain ⟨f, hf, he⟩ := ito_step_of_mem_closed_box_span hF _ Subtype.val_injective x W
    hr k (fun k => (I k).1) (fun k => (I k).2.2) g hs
  refine ⟨f, fun j => ?_, he⟩
  rw [hf j]
  exact lastSectionOnRow_kernel P mn x T j k I hK

end KPZHorizon.Picard

end
