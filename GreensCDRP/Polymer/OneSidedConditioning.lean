module

public import GreensCDRP.Polymer.OneSidedConditioningAux
public import GreensCDRP.Polymer.Provider.M2MFiniteDimMarginal

/-! Measurable one-sided CDRP laws and conditioning at a cut in `prop:KMG`.
The endpoint-inclusive finite-dimensional laws give measurable cut kernels;
the grid density calculation then identifies the conditional expectations. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

universe u

/-- The prefix and suffix CDRP laws in `prop:KMG` form measurable
probability kernels in the cut coordinate, on one common environment event. -/
theorem measurable_m2mPolymer_one_sided_laws_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s u t : ℝ) (hsu : s < u) (hut : u < t) (μ ζ : ↥icm),
      (∀ R : ℝ → PathLaw s u,
        (∀ w, ∃ Q, IsM2MPolymer (Z ω) β s u hsu μ.1 (Measure.dirac w) Q (R w)) →
        Measurable (fun w => (R w).toMeasure)) ∧
      (∀ R : ℝ → PathLaw u t,
        (∀ w, ∃ Q, IsM2MPolymer (Z ω) β u t hut (Measure.dirac w) ζ.1 Q (R w)) →
        Measurable (fun w => (R w).toMeasure)) := by
  -- Choose the full-grid event before any interval, cut, or boundary measures.
  filter_upwards [m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ] with ω hgrid
  intro β s u t hsu hut μ ζ
  constructor
  · intro R hR
    have : SigmaFinite μ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl μ.2)
    have hPair (w : ℝ) : (μ.1, Measure.dirac w) ∈ icmm 4 :=
      (hR w).choose_spec.1
    -- Measurability on sorted prefix grids follows by integrating the terminal Dirac mass.
    apply measurable_path_law_of_sorted_grids hsu R
    intro k τ hτ hs ht B hB
    exact measurable_m2m_grid_dirac_right (Z ω) β s u hsu μ.1 R hPair τ hτ hs ht
      (fun w => hgrid β s u hsu μ.1 (Measure.dirac w) (hPair w) (R w) (hR w)
        k τ hτ hs ht) B hB
  · intro R hR
    have : SigmaFinite ζ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl ζ.2)
    have hPair (w : ℝ) : (Measure.dirac w, ζ.1) ∈ icmm 4 :=
      (hR w).choose_spec.1
    -- Measurability on sorted suffix grids follows by integrating the initial Dirac mass.
    apply measurable_path_law_of_sorted_grids hut R
    intro k τ hτ hs ht B hB
    exact measurable_m2m_grid_dirac_left (Z ω) β u t hut ζ.1 R hPair τ hτ hs ht
      (fun w => hgrid β u t hut (Measure.dirac w) ζ.1 (hPair w) (R w) (hR w)
        k τ hτ hs ht) B hB

/-- The normalized shorter grid law replaces an inside cylinder by its
cut-dependent probability in the density calculation of `prop:KMG`
(PLAN-KMG, C8). The outside coefficient and outside test remain fixed
when the shorter grid's other coordinates are integrated. -/
theorem lintegral_one_sided_grid_conditioning {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (ξ : ℝ → Fin (n + 1) → Measure ℝ) [∀ w i, SigmaFinite (ξ w i)]
    (R : ℝ → Measure (Fin (n + 1) → ℝ)) [∀ w, IsProbabilityMeasure (R w)]
    (sh : Fin (n + 1) → ι) (hsh : Function.Injective sh) (c : Fin (n + 1))
    (α : ℝ → (Fin (n + 1) → ℝ) → ℝ≥0∞) (hα : ∀ w, Measurable (α w))
    (hshort : ∀ w, R w = (Measure.pi (ξ w)).withDensity (α w))
    (hc : ∀ w, ξ w c = Measure.dirac w)
    (hbase : ∀ w i, ξ w (c.succAbove i) = ν (sh (c.succAbove i)))
    (ρ b D : (ι → ℝ) → ℝ≥0∞) (hρ : Measurable ρ) (hD : Measurable D)
    (hαq : Measurable (fun q => α (q (sh c)) (q ∘ sh)))
    (hfactor : ∀ q, ρ q = b q * α (q (sh c)) (q ∘ sh))
    (hfixed : ∀ q q', (∀ i ∉ Finset.univ.image (sh ∘ c.succAbove), q' i = q i) →
      b q' = b q ∧ D q' = D q)
    (B : Set (Fin (n + 1) → ℝ)) (hB : MeasurableSet B)
    (hRB : Measurable (fun w => R w B)) :
    (∫⁻ q, ρ q * D q * B.indicator 1 (q ∘ sh) ∂Measure.pi ν) =
      ∫⁻ q, ρ q * D q * R (q (sh c)) B ∂Measure.pi ν := by
  classical
  let S := Finset.univ.image (sh ∘ c.succAbove)
  have hcS : sh c ∉ S := by
    intro hh
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
    exact (c.succAbove_ne i) (hsh hi)
  have hproj : Measurable (fun q : ι → ℝ => q ∘ sh) :=
    Measurable.of_eval fun i => measurable_pi_apply (sh i)
  have hH : Measurable (fun q : ι → ℝ =>
      B.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) (q ∘ sh)) := by
    change Measurable ((B.indicator (fun _ => (1 : ℝ≥0∞))) ∘ (fun q : ι → ℝ => q ∘ sh))
    exact (measurable_const.indicator hB).comp hproj
  apply lintegral_cut_density_factor ν S ρ
    (fun q => α (q (sh c)) (q ∘ sh)) b
    (fun q => B.indicator 1 (q ∘ sh)) D (fun q => R (q (sh c)) B)
    hρ hαq hH hD (hRB.comp (measurable_pi_apply _)) hfactor
  · intro q q' hq'
    exact ⟨(hfixed q q' hq').1, (hfixed q q' hq').2,
      congrArg (fun w => R w B) (hq' _ hcS)⟩
  -- The shorter law has probability mass one on every cut fiber.
  · intro q
    rw [lmarginal_cut_parameter_eq_pi_dirac ν (ξ (q (sh c))) sh hsh c q
      (hc _) (hbase _) α (hα _)]
    calc
      _ = ∫⁻ r, (1 : ℝ≥0∞) ∂(Measure.pi (ξ (q (sh c)))).withDensity (α (q (sh c))) := by
        simpa only [Pi.mul_apply, mul_one] using (lintegral_withDensity_eq_lintegral_mul
          (Measure.pi (ξ (q (sh c)))) (hα (q (sh c)))
          (measurable_const : Measurable (fun _ : Fin (n + 1) → ℝ => (1 : ℝ≥0∞)))).symm
      _ = 1 := by rw [← hshort]; simp only [lintegral_const, one_mul, measure_univ]
  -- A shorter-grid cylinder is its density integral on the same fiber.
  · intro q
    rw [lmarginal_cut_parameter_eq_pi_dirac ν (ξ (q (sh c))) sh hsh c q
      (hc _) (hbase _) (fun w r => α w r * B.indicator 1 r)
      ((hα _).mul (measurable_const.indicator hB))]
    rw [← lintegral_indicator_one hB, hshort]
    exact (lintegral_withDensity_eq_lintegral_mul
      (Measure.pi (ξ (q (sh c)))) (hα (q (sh c))))
      (measurable_const.indicator hB : Measurable (B.indicator
        (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞))) |>.symm

/-- Splitting the adjacent Green factors and cancelling the shorter partition
gives the finite-grid conditional identity in the proof of `prop:KMG`
(PLAN-KMG, C8). The embeddings describe either a prefix or a suffix block. -/
theorem one_sided_grid_product_conditioning {k m : ℕ}
    (ν : Fin (k + 2) → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (ξ : ℝ → Fin (m + 2) → Measure ℝ) [∀ w i, SigmaFinite (ξ w i)]
    (R : ℝ → Measure (Fin (m + 2) → ℝ)) [∀ w, IsProbabilityMeasure (R w)]
    (sh : Fin (m + 2) → Fin (k + 2)) (hsh : Function.Injective sh)
    (ed : Fin (m + 1) → Fin (k + 1)) (hed : Function.Injective ed)
    (hl : ∀ i, (ed i).castSucc = sh i.castSucc)
    (hr : ∀ i, (ed i).succ = sh i.succ) (c : Fin (m + 2))
    (hc : ∀ w, ξ w c = Measure.dirac w)
    (hbase : ∀ w i, ξ w (c.succAbove i) = ν (sh (c.succAbove i)))
    (hout : ∀ i ∉ Finset.univ.image ed,
      i.castSucc ∉ Finset.univ.image (sh ∘ c.succAbove) ∧
      i.succ ∉ Finset.univ.image (sh ∘ c.succAbove))
    (K : Fin (k + 1) → ℝ → ℝ → ℝ)
    (hK : ∀ i, Measurable (fun p : ℝ × ℝ => K i p.1 p.2))
    (hKpos : ∀ (q : Fin (k + 2) → ℝ) i, 0 ≤ K i (q i.castSucc) (q i.succ))
    (p : ℝ → ℝ≥0∞) (hp : Measurable p) (hp0 : ∀ w, p w ≠ 0) (hpf : ∀ w, p w ≠ ∞)
    (d : ℝ≥0∞)
    (hshort : ∀ w, R w = (Measure.pi (ξ w)).withDensity (fun r =>
      ENNReal.ofReal (∏ i : Fin (m + 1), K (ed i) (r i.castSucc) (r i.succ)) / p w))
    (D : (Fin (k + 2) → ℝ) → ℝ≥0∞) (hD : Measurable D)
    (hDfixed : ∀ q q', (∀ i ∉ Finset.univ.image (sh ∘ c.succAbove), q' i = q i) → D q' = D q)
    (B : Set (Fin (m + 2) → ℝ)) (hB : MeasurableSet B)
    (hRB : Measurable (fun w => R w B)) :
    (∫⁻ q, (ENNReal.ofReal (∏ i, K i (q i.castSucc) (q i.succ)) / d) *
      D q * B.indicator 1 (q ∘ sh) ∂Measure.pi ν) =
      ∫⁻ q, (ENNReal.ofReal (∏ i, K i (q i.castSucc) (q i.succ)) / d) *
        D q * R (q (sh c)) B ∂Measure.pi ν := by
  classical
  let T := Finset.univ.image ed
  let out (q : Fin (k + 2) → ℝ) := ∏ i ∈ Tᶜ, K i (q i.castSucc) (q i.succ)
  let short (r : Fin (m + 2) → ℝ) := ∏ i : Fin (m + 1), K (ed i) (r i.castSucc) (r i.succ)
  have hfullm : Measurable (fun q : Fin (k + 2) → ℝ => ∏ i, K i (q i.castSucc) (q i.succ)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have hpair : Measurable (fun q : Fin (k + 2) → ℝ => (q i.castSucc, q i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    exact (hK i).comp hpair
  have hshortm : Measurable short := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have hpair : Measurable (fun r : Fin (m + 2) → ℝ => (r i.castSucc, r i.succ)) :=
      (measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)
    exact (hK (ed i)).comp hpair
  have hproj : Measurable (fun q : Fin (k + 2) → ℝ => q ∘ sh) :=
    Measurable.of_eval fun i => measurable_pi_apply (sh i)
  -- The selected edges give exactly the shorter product.
  have hsplit (q : Fin (k + 2) → ℝ) :
      (∏ i, K i (q i.castSucc) (q i.succ)) = out q * short (q ∘ sh) := by
    rw [← Finset.prod_mul_prod_compl T, mul_comm]
    apply congrArg (fun a => out q * a)
    dsimp only [T, short]
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro i _
      rw [hl, hr]
      rfl
    · exact fun i _ j _ hij => hed hij
  have hfactor (q : Fin (k + 2) → ℝ) :
      ENNReal.ofReal (∏ i, K i (q i.castSucc) (q i.succ)) / d =
        (ENNReal.ofReal (out q) * p (q (sh c)) / d) *
          (ENNReal.ofReal (short (q ∘ sh)) / p (q (sh c))) := by
    have hnonneg : 0 ≤ out q := Finset.prod_nonneg fun i _ => hKpos q i
    rw [hsplit, ENNReal.ofReal_mul hnonneg,
      mul_comm (ENNReal.ofReal (out q)) (ENNReal.ofReal (short (q ∘ sh)))]
    exact one_sided_grid_density_cancel _ _ _ _ (hp0 _) (hpf _)
  -- Outside edges and the cut coordinate are unchanged on the discarded fiber.
  have hfixed (q q' : Fin (k + 2) → ℝ)
      (hq' : ∀ i ∉ Finset.univ.image (sh ∘ c.succAbove), q' i = q i) :
      ENNReal.ofReal (out q') * p (q' (sh c)) / d =
        ENNReal.ofReal (out q) * p (q (sh c)) / d ∧ D q' = D q := by
    have hcut : q' (sh c) = q (sh c) := by
      apply hq'
      intro hh
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
      exact (c.succAbove_ne i) (hsh hi)
    have ho : out q' = out q := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i ∉ T := Finset.mem_compl.mp hi
      rw [hq' _ (hout i hi').1, hq' _ (hout i hi').2]
    exact ⟨by rw [ho, hcut], hDfixed q q' hq'⟩
  exact lintegral_one_sided_grid_conditioning ν ξ R sh hsh c
    (fun w r => ENNReal.ofReal (short r) / p w)
    (fun _ => hshortm.ennreal_ofReal.div measurable_const) hshort hc hbase
    (fun q => ENNReal.ofReal (∏ i, K i (q i.castSucc) (q i.succ)) / d)
    (fun q => ENNReal.ofReal (out q) * p (q (sh c)) / d) D
    (hfullm.ennreal_ofReal.div measurable_const) hD
    ((hshortm.ennreal_ofReal.comp hproj).div (hp.comp (measurable_pi_apply _)))
    hfactor hfixed B hB hRB

/-- The full-grid density proves the tested cylinder identity for the prefix
(`side = false`) or suffix (`side = true`) in the proof of `prop:KMG`
(PLAN-KMG, C8). -/
theorem m2m_one_sided_setIntegral_cylinders
    (z : NormalizedGreenFunction) (β s u t a b : ℝ) (hsu : s < u) (hut : u < t)
    (side : Bool) (he : if side then a = u ∧ b = t else a = s ∧ b = u)
    (hab : a < b) (hsa : s ≤ a) (hbt : b ≤ t) (μ ζ : ↥icm) (Q : PathLaw s t)
    (hQ : ∃ P, IsM2MPolymer z β s t (hsu.trans hut) μ.1 ζ.1 P Q)
    (R : ℝ → PathLaw a b)
    (hR : ∀ w, ∃ P, IsM2MPolymer z β a b hab
      (if side then Measure.dirac w else μ.1) (if side then ζ.1 else Measure.dirac w) P (R w))
    (hk : Measurable (fun w => (R w).toMeasure))
    (hgrid : ∀ (s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
      (hPair : (μ, ζ) ∈ icmm 4) (M : PathLaw s t),
      (∃ P, IsM2MPolymer z β s t h μ ζ P M) →
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
        (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t),
        ∃ hp hf hg hj, M.toMeasure.map (pathGrid τ) =
          m2mFiniteDimLaw z β s t h μ ζ hPair τ hτ hs ht hp hf hg hj)
    {nF nE : ℕ} (τF : Fin nF → ↥(Icc a b)) (BF : Set (Fin nF → ℝ)) (hBF : MeasurableSet BF)
    (τE : Fin nE → ↥(Icc s t)) (BE : Set (Fin nE → ℝ)) (hBE : MeasurableSet BE)
    (houtside : ∀ i, if side then (τE i).1 ≤ u else u ≤ (τE i).1) :
    let E := (pathGrid τE) ⁻¹' BE
    let A := (pathGrid τF) ⁻¹' BF
    (∫ X in E, A.indicator (fun _ => (1 : ℝ)) (restrictPath hsa hbt X) ∂Q.toMeasure) =
      ∫ X in E, ((R (X ⟨u, hsu.le, hut.le⟩)).toMeasure A).toReal ∂Q.toMeasure := by
  classical
  dsimp only
  have hμ : SigmaFinite μ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl μ.2)
  have hζ : SigmaFinite ζ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl ζ.2)
  have ha : a = if side then u else s := by cases side <;> exact he.1
  have hb : b = if side then t else u := by cases side <;> exact he.2
  -- Put both cylinder time lists and the cut on one ordered grid.
  let τF' : Fin nF → ↥(Icc s t) := fun i =>
    ⟨(τF i).1, hsa.trans (τF i).2.1, (τF i).2.2.trans hbt⟩
  obtain ⟨k, τ, hτ, hs, ht, j, ιF, ιE, hj0, hjt, hj, hιF, hιE⟩ :=
    exists_sorted_cut_grid hsu hut τF' τE
  let l : ℕ := if side then j.1 else 0
  let r : ℕ := if side then k + 1 else j.1
  let m := r - l - 1
  have hj0' : 0 < j.1 := hj0
  have hjt' : j.1 < k + 1 := hjt
  have hlr : l < r := by cases side <;> simp only [l, r, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hrk : r ≤ k + 1 := by cases side <;> simp only [r, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hlen : r = l + m + 1 := by dsimp only [m]; omega
  let sh : Fin (m + 2) → Fin (k + 2) := fun i => ⟨l + i.1, by omega⟩
  let ed : Fin (m + 1) → Fin (k + 1) := fun i => ⟨l + i.1, by omega⟩
  let c : Fin (m + 2) := if side then 0 else Fin.last (m + 1)
  -- Select the shorter block, keeping its cut coordinate fixed.
  have hsh : StrictMono sh := by
    intro i j hij
    change l + i.1 < l + j.1
    exact Nat.add_lt_add_left hij l
  have hed : Function.Injective ed := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    dsimp only [ed] at this
    omega
  have hleft : ∀ i, (ed i).castSucc = sh i.castSucc := fun _ => rfl
  have hright : ∀ i, (ed i).succ = sh i.succ := by intro i; apply Fin.ext; dsimp [ed, sh]; omega
  have hcut : sh c = j := by
    apply Fin.ext
    cases side <;> simp only [sh, c, l, r, Bool.false_eq_true, ite_false, ite_true,
      Fin.val_zero, Fin.val_last, Nat.add_zero] at hlen ⊢
    omega
  have hL : (τ (sh 0)).1 = a := by
    cases side
    · change (τ 0).1 = a
      exact hs.trans ha.symm
    · change (τ j).1 = a
      exact hj.trans ha.symm
  have hU : (τ (sh (Fin.last (m + 1)))).1 = b := by
    have hlast : sh (Fin.last (m + 1)) = ⟨r, by omega⟩ := Fin.ext (by dsimp [sh]; omega)
    rw [hlast]
    cases side
    · change (τ j).1 = b
      exact hj.trans hb.symm
    · change (τ (Fin.last (k + 1))).1 = b
      exact ht.trans hb.symm
  let σ : Fin (m + 2) → ↥(Icc a b) := fun i => ⟨(τ (sh i)).1,
    by rw [← hL]; exact hτ.monotone (hsh.monotone (Fin.zero_le i)),
    by rw [← hU]; exact hτ.monotone (hsh.monotone (Fin.le_last i))⟩
  have hσ : StrictMono σ := fun i j hij => hτ (hsh hij)
  have hσs : (σ 0).1 = a := hL
  have hσt : (σ (Fin.last (m + 1))).1 = b := hU
  have hFB (i : Fin nF) : l ≤ (ιF i).1 ∧ (ιF i).1 ≤ r := by
    have hv : (τ (ιF i)).1 = (τF i).1 := congrArg Subtype.val (hιF i)
    have hlow : sh 0 ≤ ιF i := hτ.le_iff_le.mp (by change (τ (sh 0)).1 ≤ (τ (ιF i)).1; rw [hL, hv]; exact (τF i).2.1)
    have hupp : ιF i ≤ sh (Fin.last (m + 1)) := hτ.le_iff_le.mp (by change (τ (ιF i)).1 ≤ (τ (sh (Fin.last (m + 1)))).1; rw [hU, hv]; exact (τF i).2.2)
    change l + 0 ≤ (ιF i).1 at hlow
    change (ιF i).1 ≤ l + (m + 1) at hupp
    omega
  let jF : Fin nF → Fin (m + 2) := fun i => ⟨(ιF i).1 - l, by have := hFB i; omega⟩
  have hshF (i : Fin nF) : sh (jF i) = ιF i := Fin.ext (by have := hFB i; dsimp [sh, jF]; omega)
  have hσF (i : Fin nF) : σ (jF i) = τF i := by
    apply Subtype.ext
    change (τ (sh (jF i))).1 = (τF i).1
    rw [hshF]
    exact congrArg Subtype.val (hιF i)
  let B : Set (Fin (m + 2) → ℝ) := (fun q => q ∘ jF) ⁻¹' BF
  let C : Set (Fin (k + 2) → ℝ) := (fun q => q ∘ ιE) ⁻¹' BE
  let A := (pathGrid τF) ⁻¹' BF
  let E := (pathGrid τE) ⁻¹' BE
  have hB : MeasurableSet B := hBF.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hC : MeasurableSet C := hBE.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hA : MeasurableSet A := hBF.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  have hE : MeasurableSet E := hBE.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  let ν : Fin (k + 2) → Measure ℝ := fun i => Fin.cases μ.1
    (fun i : Fin (k + 1) => Fin.lastCases ζ.1 (fun _ : Fin k => volume) i) i
  let ξ : ℝ → Fin (m + 2) → Measure ℝ := fun w i => Fin.cases
    (if side then Measure.dirac w else μ.1)
    (fun i : Fin (m + 1) => Fin.lastCases (if side then ζ.1 else Measure.dirac w)
      (fun _ : Fin m => volume) i) i
  -- Retain the original boundary measure and put a Dirac mass at the cut.
  have hν : ∀ i, SigmaFinite (ν i) := by
    intro i; dsimp only [ν]; rw [m2m_grid_base_measure_apply]; split_ifs <;> infer_instance
  have hξ : ∀ w i, SigmaFinite (ξ w i) := by
    intro w i; dsimp only [ξ]; rw [m2m_grid_base_measure_apply]
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> infer_instance
  have hξc (w : ℝ) : ξ w c = Measure.dirac w := by
    rw [show ξ w c = _ from m2m_grid_base_measure_apply _ _ c]
    cases side
    · have hn : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by intro heq; have := congrArg Fin.val heq; simp only [Fin.val_last, Fin.val_zero] at this; omega
      simp only [c, Bool.false_eq_true, ite_false, ite_true, hn]
    · simp only [c, ite_true]
  have hbase (w : ℝ) (i : Fin (m + 1)) : ξ w (c.succAbove i) = ν (sh (c.succAbove i)) := by
    have hz : sh (c.succAbove i) = 0 ↔ c.succAbove i = 0 := by
      cases side <;> simp only [sh, c, l, Bool.false_eq_true, ite_false, ite_true,
        Fin.succAbove_last, Fin.zero_succAbove, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ, Fin.val_zero] <;> omega
    have ht' : sh (c.succAbove i) = Fin.last (k + 1) ↔ c.succAbove i = Fin.last (m + 1) := by
      cases side <;> simp only [sh, c, l, r, Bool.false_eq_true, ite_false, ite_true,
        Fin.succAbove_last, Fin.zero_succAbove, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hlen ⊢ <;> omega
    dsimp only [ξ, ν]
    rw [m2m_grid_base_measure_apply, m2m_grid_base_measure_apply]
    simp only [hz, ht']
    cases side
    · have hn : c.succAbove i ≠ Fin.last (m + 1) := c.succAbove_ne i
      simp only [Bool.false_eq_true, ite_false, hn]
    · have hn : c.succAbove i ≠ 0 := c.succAbove_ne i
      simp only [ite_true, hn, ite_false]
  have hSbound (v : Fin (k + 2)) (hv : v ∈ Finset.univ.image (sh ∘ c.succAbove)) :
      if side then j.1 < v.1 else v.1 < j.1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    cases side <;> simp only [sh, c, l, r, Bool.false_eq_true, ite_false, ite_true,
      Fin.succAbove_last, Fin.zero_succAbove, Function.comp_apply, Fin.val_mk,
      Fin.val_castSucc, Fin.val_succ] at hlen ⊢ <;> omega
  -- The outside edges and the observed coordinates are fixed on every inside fiber.
  have hout (i : Fin (k + 1)) (hi : i ∉ Finset.univ.image ed) :
      i.castSucc ∉ Finset.univ.image (sh ∘ c.succAbove) ∧ i.succ ∉ Finset.univ.image (sh ∘ c.succAbove) := by
    have hn : ¬ (l ≤ i.1 ∧ i.1 < r) := by
      intro hh
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.1 - l, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp [ed]; omega
    constructor
    · intro hh; have hv := hSbound _ hh
      cases side <;> simp only [l, r, Bool.false_eq_true, ite_false, ite_true, Fin.val_castSucc] at hn hv <;> omega
    · intro hh; have hv := hSbound _ hh
      cases side <;> simp only [l, r, Bool.false_eq_true, ite_false, ite_true, Fin.val_succ] at hn hv <;> omega
  have hDfixed (q q' : Fin (k + 2) → ℝ)
      (hq' : ∀ i ∉ Finset.univ.image (sh ∘ c.succAbove), q' i = q i) :
      C.indicator (1 : (Fin (k + 2) → ℝ) → ℝ≥0∞) q' = C.indicator 1 q := by
    have hproj : q' ∘ ιE = q ∘ ιE := by
      funext i
      apply hq'
      intro hh
      have hv := hSbound _ hh
      have hobs := houtside i
      have htime : (τ (ιE i)).1 = (τE i).1 := congrArg Subtype.val (hιE i)
      have hidx : if side then ιE i ≤ j else j ≤ ιE i := by
        cases side
        · apply hτ.le_iff_le.mp; change (τ j).1 ≤ (τ (ιE i)).1; rw [hj, htime]; exact hobs
        · apply hτ.le_iff_le.mp; change (τ (ιE i)).1 ≤ (τ j).1; rw [hj, htime]; exact hobs
      cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hv hidx <;> omega
    change ((fun q => q ∘ ιE) ⁻¹' BE).indicator 1 q' = ((fun q => q ∘ ιE) ⁻¹' BE).indicator 1 q
    simp only [Set.indicator_apply, mem_preimage, hproj, Pi.one_apply]
  let K (i : Fin (k + 1)) (x y : ℝ) := greenFunction z β
    (τ i.castSucc).1 x (τ i.succ).1 y (hτ Fin.castSucc_lt_succ)
  let p (w : ℝ) := measureToMeasurePartitionFunction z β a b hab
    (if side then Measure.dirac w else μ.1) (if side then ζ.1 else Measure.dirac w)
  let ρ (q : Fin (k + 2) → ℝ) := ENNReal.ofReal (∏ i, K i (q i.castSucc) (q i.succ)) /
    measureToMeasurePartitionFunction z β s t (hsu.trans hut) μ.1 ζ.1
  have hp : Measurable p := by
    cases side
    · simp only [p, Bool.false_eq_true, ite_false, measureToMeasurePartitionFunction, lintegral_dirac]
      exact (measurable_segment_green z β a b hab (fun q : ℝ × ℝ => q.2)
        (fun q => q.1) measurable_snd measurable_fst).ennreal_ofReal.lintegral_prod_right
    · simp only [p, ite_true, measureToMeasurePartitionFunction, superposition, lintegral_dirac]
      exact (measurable_segment_green z β a b hab (fun q : ℝ × ℝ => q.1)
        (fun q => q.2) measurable_fst measurable_snd).ennreal_ofReal.lintegral_prod_right
  have hp0 (w : ℝ) : p w ≠ 0 := (hR w).choose_spec.2.2.1.ne'
  have hpf (w : ℝ) : p w ≠ ∞ := (hR w).choose_spec.2.2.2.1.ne
  have hKm (i : Fin (k + 1)) : Measurable (fun q : ℝ × ℝ => K i q.1 q.2) :=
    measurable_segment_green z β _ _ _ _ _ measurable_fst measurable_snd
  have hρ : Measurable ρ := ((Finset.measurable_prod _ fun i _ =>
    measurable_segment_green z β _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)).ennreal_ofReal).div measurable_const
  -- Read the actual full-grid density and the normalized shorter-grid law.
  obtain ⟨hd, hf, hg, hjg, hfull⟩ := hgrid s t (hsu.trans hut) μ.1 ζ.1 hQ.choose_spec.1 Q hQ k τ hτ hs ht
  have hfull' : Q.toMeasure.map (pathGrid τ) = (Measure.pi ν).withDensity ρ := hfull
  have hKpos (q : Fin (k + 2) → ℝ) (i : Fin (k + 1)) : 0 ≤ K i (q i.castSucc) (q i.succ) :=
    (segment_green_pos z β _ _ _ _ _ (hjg q i)).le
  have hgridm : Measurable (pathGrid σ) := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  let RG (w : ℝ) := (R w).toMeasure.map (pathGrid σ)
  have hRGprob : ∀ w, IsProbabilityMeasure (RG w) := fun w => (Measure.isProbabilityMeasure_map_iff hgridm.aemeasurable).mpr inferInstance
  have hshort (w : ℝ) : RG w = (Measure.pi (ξ w)).withDensity (fun q =>
      ENNReal.ofReal (∏ i : Fin (m + 1), K (ed i) (q i.castSucc) (q i.succ)) / p w) := by
    obtain ⟨_, _, _, _, hh⟩ := hgrid a b hab _ _ (hR w).choose_spec.1 (R w) (hR w) m σ hσ hσs hσt
    have hKeq (i : Fin (m + 1)) (x y : ℝ) : K (ed i) x y =
        greenFunction z β (σ i.castSucc).1 x (σ i.succ).1 y (hσ Fin.castSucc_lt_succ) := by
      apply segment_green_congr z β
      · exact congrArg (fun i => (τ i).1) (hleft i)
      · rfl
      · exact congrArg (fun i => (τ i).1) (hright i)
      · rfl
    simp_rw [hKeq]
    exact hh
  have hpre : (pathGrid σ) ⁻¹' B = A := by
    ext X
    change (fun i => X (σ (jF i))) ∈ BF ↔ pathGrid τF X ∈ BF
    simp_rw [hσF]
    rfl
  have hRB : Measurable (fun w => RG w B) := by
    have hv (w : ℝ) : RG w B = (R w).toMeasure A := by change (R w).toMeasure.map (pathGrid σ) B = _; rw [Measure.map_apply hgridm hB, hpre]
    simp_rw [hv]
    exact (Measure.measurable_coe hA).comp hk
  -- Split the Green product and cancel the shorter partition on each fiber.
  have hNN := one_sided_grid_product_conditioning ν ξ RG sh hsh.injective ed hed
    hleft hright c hξc hbase hout K hKm hKpos p hp hp0 hpf
    (measureToMeasurePartitionFunction z β s t (hsu.trans hut) μ.1 ζ.1) hshort
    (C.indicator 1) (measurable_const.indicator hC) hDfixed B hB hRB
  have hpathm : Measurable (pathGrid τ) := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hraw (H : (Fin (k + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ X, H (pathGrid τ X) ∂Q.toMeasure) = ∫⁻ q, ρ q * H q ∂Measure.pi ν := by
    rw [← lintegral_map hH hpathm, hfull', lintegral_withDensity_eq_lintegral_mul _ hρ hH]
    rfl
  have hBm : Measurable (fun q : Fin (k + 2) → ℝ => B.indicator (1 : (Fin (m + 2) → ℝ) → ℝ≥0∞) (q ∘ sh)) :=
    (measurable_const.indicator hB).comp (Measurable.of_eval fun i => measurable_pi_apply (sh i))
  have hPm : Measurable (fun q : Fin (k + 2) → ℝ => RG (q (sh c)) B) := hRB.comp (measurable_pi_apply _)
  have hCm : Measurable (C.indicator (1 : (Fin (k + 2) → ℝ) → ℝ≥0∞)) := measurable_const.indicator hC
  have hNNpath : (∫⁻ X, C.indicator 1 (pathGrid τ X) * B.indicator 1 (pathGrid τ X ∘ sh) ∂Q.toMeasure) =
      ∫⁻ X, C.indicator 1 (pathGrid τ X) * RG (pathGrid τ X (sh c)) B ∂Q.toMeasure := by
    rw [hraw (fun q => C.indicator 1 q * B.indicator 1 (q ∘ sh)) (hCm.mul hBm),
      hraw (fun q => C.indicator 1 q * RG (q (sh c)) B) (hCm.mul hPm)]
    simpa only [mul_assoc, ρ] using hNN
  have hDE (X : Path s t) : C.indicator (1 : (Fin (k + 2) → ℝ) → ℝ≥0∞) (pathGrid τ X) = E.indicator 1 X := by
    have hv : pathGrid τ X ∘ ιE = pathGrid τE X := by funext i; exact congrArg X (hιE i)
    simp only [C, E, Set.indicator_apply, mem_preimage, hv, Pi.one_apply]
  have hBF' (X : Path s t) : B.indicator (1 : (Fin (m + 2) → ℝ) → ℝ≥0∞) (pathGrid τ X ∘ sh) =
      A.indicator 1 (restrictPath hsa hbt X) := by
    have hv : (pathGrid τ X ∘ sh) ∘ jF = pathGrid τF (restrictPath hsa hbt X) := by
      funext i
      change X (τ (sh (jF i))) = X (τF' i)
      rw [hshF, hιF]
    simp only [B, A, Set.indicator_apply, mem_preimage, hv, Pi.one_apply]
  have hP (X : Path s t) : RG (pathGrid τ X (sh c)) B = (R (X ⟨u, hsu.le, hut.le⟩)).toMeasure A := by
    change (R _).toMeasure.map (pathGrid σ) B = _
    rw [Measure.map_apply hgridm hB, hpre]
    apply congrArg (fun w => (R w).toMeasure A)
    exact congrArg X (Subtype.ext (by rw [hcut]; exact hj))
  simp_rw [hDE, hBF', hP] at hNNpath
  -- Transfer the nonnegative cylinder identity back to real set integrals.
  let H : Path s t → ℝ≥0∞ := fun X => A.indicator 1 (restrictPath hsa hbt X)
  let P : Path s t → ℝ≥0∞ := fun X => (R (X ⟨u, hsu.le, hut.le⟩)).toMeasure A
  have hmul (f : Path s t → ℝ≥0∞) : (fun X => E.indicator 1 X * f X) = E.indicator f := by
    funext X; by_cases hh : X ∈ E <;> simp only [Set.indicator_apply, hh, ite_true, ite_false, Pi.one_apply, one_mul, zero_mul]
  change (∫⁻ X, E.indicator 1 X * H X ∂Q.toMeasure) = ∫⁻ X, E.indicator 1 X * P X ∂Q.toMeasure at hNNpath
  rw [hmul H, hmul P, lintegral_indicator hE, lintegral_indicator hE] at hNNpath
  have hHm : Measurable H := (measurable_const.indicator hA).comp (measurable_restrictPath hsa hbt)
  have hPm' : Measurable P := ((Measure.measurable_coe hA).comp hk).comp (ContinuousMap.measurable_eval _)
  have hHr (X : Path s t) : A.indicator (fun _ => (1 : ℝ)) (restrictPath hsa hbt X) = (H X).toReal := by
    by_cases hh : restrictPath hsa hbt X ∈ A <;> simp only [H, Set.indicator_apply, hh, ite_true, ite_false, Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero]
  have hHf (X : Path s t) : H X < ∞ := by
    by_cases hh : restrictPath hsa hbt X ∈ A
    · simpa only [H, Set.indicator_of_mem hh, Pi.one_apply] using ENNReal.one_lt_top
    · simpa only [H, Set.indicator_of_notMem hh] using ENNReal.zero_lt_top
  calc
    _ = ∫ X in E, (H X).toReal ∂Q.toMeasure := integral_congr_ae (Eventually.of_forall hHr)
    _ = (∫⁻ X in E, H X ∂Q.toMeasure).toReal := integral_toReal hHm.aemeasurable (Eventually.of_forall hHf)
    _ = (∫⁻ X in E, P X ∂Q.toMeasure).toReal := congrArg ENNReal.toReal hNNpath
    _ = _ := (integral_toReal hPm'.aemeasurable (Eventually.of_forall fun _ => lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)).symm

/-- In `prop:KMG`, conditioning on the future gives the characterized
prefix CDRP law at the cut, simultaneously for all parameters and bounded tests. -/
theorem m2mPolymer_condExp_prefix_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s u t : ℝ) (hsu : s < u) (hut : u < t) (μ ζ : ↥icm) (Q : PathLaw s t),
      (∃ P, IsM2MPolymer (Z ω) β s t (hsu.trans hut) μ.1 ζ.1 P Q) →
      ∀ R : ℝ → PathLaw s u,
        (∀ w, ∃ P, IsM2MPolymer (Z ω) β s u hsu μ.1 (Measure.dirac w) P (R w)) →
      ∀ F : Path s u → ℝ, Measurable F → (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      let r := (⟨u, hsu.le, hut.le⟩ : ↥(Icc s t))
      let f := fun X : Path s t => F (restrictPath le_rfl hut.le X)
      let g := fun w => pathExpectation (R w) F
      Integrable f Q.toMeasure ∧ (∀ w, Integrable F (R w).toMeasure) ∧ Measurable g ∧
      Integrable (fun X : Path s t => g (X r)) Q.toMeasure ∧
      condExp (⨆ v : {v : ↥(Icc s t) // r ≤ v},
        (borel ℝ).comap (fun X : Path s t => X v.1)) Q.toMeasure f =ᵐ[Q.toMeasure] fun X => g (X r) := by
  -- Keep the grid identities and cut-kernel measurability on one environment event.
  filter_upwards [m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ,
    measurable_m2mPolymer_one_sided_laws_ae Ω P W hW Z hZ] with ω hgrid hk
  intro β s u t hsu hut μ ζ Q hQ R hR F hF hb
  dsimp only
  let r : ↥(Icc s t) := ⟨u, hsu.le, hut.le⟩
  have hkernel := (hk β s u t hsu hut μ ζ).1 R hR
  -- Extend the finite-grid conditional identity from cylinders to bounded path tests.
  refine condExp_path_test_of_cylinders Q R hkernel (restrictPath le_rfl hut.le)
    (measurable_restrictPath le_rfl hut.le) (fun X => X r)
    (fun v : {v : ↥(Icc s t) // r ≤ v} => fun X => X v.1) ⟨r, le_rfl⟩ rfl
    (fun _ => ContinuousMap.measurable_eval _) ?_ F hF hb
  intro n τ B hB m σ D hD
  exact m2m_one_sided_setIntegral_cylinders (Z ω) β s u t s u hsu hut false ⟨rfl, rfl⟩ hsu le_rfl hut.le μ ζ Q hQ R hR
    hkernel (hgrid β) τ B hB (fun i => (σ i).1) D hD (fun i => (σ i).2)

/-- In `prop:KMG`, conditioning on the past gives the characterized
suffix CDRP law at the cut, simultaneously for all parameters and bounded tests. -/
theorem m2mPolymer_condExp_suffix_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s u t : ℝ) (hsu : s < u) (hut : u < t) (μ ζ : ↥icm) (Q : PathLaw s t),
      (∃ P, IsM2MPolymer (Z ω) β s t (hsu.trans hut) μ.1 ζ.1 P Q) →
      ∀ R : ℝ → PathLaw u t,
        (∀ w, ∃ P, IsM2MPolymer (Z ω) β u t hut (Measure.dirac w) ζ.1 P (R w)) →
      ∀ F : Path u t → ℝ, Measurable F → (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      let r := (⟨u, hsu.le, hut.le⟩ : ↥(Icc s t))
      let f := fun X : Path s t => F (restrictPath hsu.le le_rfl X)
      let g := fun w => pathExpectation (R w) F
      Integrable f Q.toMeasure ∧ (∀ w, Integrable F (R w).toMeasure) ∧ Measurable g ∧
      Integrable (fun X : Path s t => g (X r)) Q.toMeasure ∧
      condExp (⨆ v : {v : ↥(Icc s t) // v ≤ r},
        (borel ℝ).comap (fun X : Path s t => X v.1)) Q.toMeasure f =ᵐ[Q.toMeasure] fun X => g (X r) := by
  -- Keep the grid identities and cut-kernel measurability on one environment event.
  filter_upwards [m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ,
    measurable_m2mPolymer_one_sided_laws_ae Ω P W hW Z hZ] with ω hgrid hk
  intro β s u t hsu hut μ ζ Q hQ R hR F hF hb
  dsimp only
  let r : ↥(Icc s t) := ⟨u, hsu.le, hut.le⟩
  have hkernel := (hk β s u t hsu hut μ ζ).2 R hR
  -- Extend the finite-grid conditional identity from cylinders to bounded path tests.
  refine condExp_path_test_of_cylinders Q R hkernel (restrictPath hsu.le le_rfl)
    (measurable_restrictPath hsu.le le_rfl) (fun X => X r)
    (fun v : {v : ↥(Icc s t) // v ≤ r} => fun X => X v.1) ⟨r, le_rfl⟩ rfl
    (fun _ => ContinuousMap.measurable_eval _) ?_ F hF hb
  intro n τ B hB m σ D hD
  exact m2m_one_sided_setIntegral_cylinders (Z ω) β s u t u t hsu hut true ⟨rfl, rfl⟩ hut hsu.le le_rfl μ ζ Q hQ R hR
    hkernel (hgrid β) τ B hB (fun i => (σ i).1) D hD (fun i => (σ i).2)

end GreensCDRP
