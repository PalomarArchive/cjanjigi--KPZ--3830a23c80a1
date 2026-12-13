module

public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
import GreensCDRP.MeasureTheory.BoxDensity
import GreensCDRP.Walsh.Defs
import GreensCDRP.WalshChaos.SnocTransport

/-!
# The Walsh integral of the sectionwise `k`-fold integral is the `(k + 1)`-fold integral

Interface of helper item X3b (Run 035 plan revision 2.1, §4.3, row X3b; the Walsh form of the
queued helper H4, with its case `k = 0`, the queued H5). Let `F ∈ L²((ℝ²)^{k+1})` vanish off the
chronological set `{s < t_1 < ⋯ < t_{k+1}}` (time first in each pair). Its sectionwise `k`-fold
integral `(ω, y) ↦ I_k(F(Fin.snoc · y))(ω)`, the sections taken in the last (latest-time) pair `y`,
lies in the Walsh domain `𝒫₂` of every filtration `G` compatible with the noise from `s`, and its
Walsh integral is `I_{k+1}(F)`.

Proof (calibration): the map `Φ` of X3a; the set of `F` with `Φ F ∈ 𝒫₂` and `J(Φ F) = I_{k+1}(F)`
is a closed subspace (`Φ`, `J`, `I_{k+1}` are continuous and `𝒫₂` is closed), it contains the
indicators of boxes inside the chronological set (X3a), and these are dense in the `L²` functions
vanishing off that open set (X1b).
-/

public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- X3b (H4 in Walsh form). Let `I_k`, `I_{k+1}` be multiple Wiener–Itô integrals of orders `k`
and `k + 1`, `J` a Walsh integral from `s` for a filtration `G` compatible with `W`, and
`F ∈ L²((ℝ²)^{k+1})` vanishing almost everywhere off `{p : s < t_1 < ⋯ < t_{k+1}}`. Then some
`X ∈ 𝒫₂` has, for almost every `y ∈ ℝ²`, the section `X(·, y) = I_k(F_y)` almost surely, where
`F_y ∈ L²((ℝ²)^k)` is the section `u ↦ F(Fin.snoc u y)`, and `J X = I_{k+1}(F)`. -/
theorem exists_walsh_eq_multipleWienerIntegral_succ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J) (k : ℕ)
    (Ik : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hIk : IsMultipleWienerIntegral P W k Ik)
    (Ik1 : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hIk1 : IsMultipleWienerIntegral P W (k + 1) Ik1)
    (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (hF : ∀ᵐ p ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ (s < (p 0).1 ∧ StrictMono fun i => (p i).1) → F p = 0) :
    ∃ X : walshDomain P s G,
      (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
        ((Fy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
        ((fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
            Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (Ik Fy : Ω → ℝ))) ∧
      J X = Ik1 F := by
  obtain ⟨Φ, hsec, hbox⟩ :=
    exists_sectionLift_snoc_walsh_eq_on_box P W s G hG J hJ k Ik hIk Ik1 hIk1
  -- The chronological set is open.
  have hO : IsOpen {p : Fin (k + 1) → ℝ × ℝ | s < (p 0).1 ∧ StrictMono fun i => (p i).1} := by
    have h : {p : Fin (k + 1) → ℝ × ℝ | s < (p 0).1 ∧ StrictMono fun i => (p i).1} =
        {p | s < (p 0).1} ∩ ⋂ i : Fin k, {p | (p i.castSucc).1 < (p i.succ).1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Fin.strictMono_iff_lt_succ]
    rw [h]
    refine (isOpen_lt continuous_const ?_).inter (isOpen_iInter_of_finite fun i => isOpen_lt ?_ ?_)
    all_goals fun_prop
  -- The good kernels form a closed subspace.
  let S : Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))) :=
    { carrier := {g | ∃ X : walshDomain P s G,
        (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = Φ g ∧ J X = Ik1 g}
      add_mem' := by
        rintro g g' ⟨X, hX, hXJ⟩ ⟨X', hX', hXJ'⟩
        exact ⟨X + X', by rw [Submodule.coe_add, hX, hX', map_add], by
          rw [map_add, hXJ, hXJ', map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero]; rfl, by rw [map_zero, map_zero]⟩
      smul_mem' := by
        rintro c g ⟨X, hX, hXJ⟩
        exact ⟨c • X, by rw [Submodule.coe_smul, hX, map_smul], by
          rw [map_smul, hXJ, map_smul]⟩ }
  have hS_closed : IsClosed (S : Set (Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))) := by
    refine isClosed_of_closure_subset fun g hg => ?_
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hg
    choose X hXΦ hXJ using hu
    have hΦlim : Filter.Tendsto (fun n => Φ (u n)) Filter.atTop (nhds (Φ g)) :=
      (Φ.continuous.tendsto g).comp hlim
    have hmem : Φ g ∈ walshDomain P s G :=
      (isClosed_walshDomain P s G).mem_of_tendsto hΦlim
        (Filter.Eventually.of_forall fun n => by rw [← hXΦ n]; exact (X n).2)
    refine ⟨⟨Φ g, hmem⟩, rfl, ?_⟩
    have hXlim : Filter.Tendsto X Filter.atTop (nhds ⟨Φ g, hmem⟩) := by
      rw [tendsto_subtype_rng]
      simpa only [hXΦ] using hΦlim
    have h1 : Filter.Tendsto (fun n => J (X n)) Filter.atTop (nhds (J ⟨Φ g, hmem⟩)) :=
      (J.continuous.tendsto _).comp hXlim
    have h2 : Filter.Tendsto (fun n => Ik1 (u n)) Filter.atTop (nhds (Ik1 g)) :=
      (Ik1.continuous.tendsto g).comp hlim
    exact tendsto_nhds_unique (h1.congr hXJ) h2
  -- The indicators of boxes inside the chronological set are good (X3a), so `F` is (X1b).
  have hgen : {g : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)) |
      ∃ a b : Fin (k + 1) → ℝ × ℝ,
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
          {p | s < (p 0).1 ∧ StrictMono fun i => (p i).1} ∧
        (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) =ᵐ[volume]
          (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
            (fun _ => (1 : ℝ))} ⊆ S := by
    rintro g ⟨a, b, hsub, hg⟩
    exact hbox a b g hsub hg
  have hFS : F ∈ S := Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hgen)
    hS_closed (mem_topologicalClosure_span_box_indicator (k + 1) _ hO F hF)
  obtain ⟨X, hXΦ, hXJ⟩ := hFS
  refine ⟨X, ?_, hXJ⟩
  filter_upwards [hsec F] with y hy
  obtain ⟨Fy, h1, h2⟩ := hy
  refine ⟨Fy, h1, ?_⟩
  rw [hXΦ]
  exact h2

end GreensCDRP

end
