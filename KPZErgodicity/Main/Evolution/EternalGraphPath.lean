module

public import KPZErgodicity.Main.Evolution.EternalGraphRestart
public import KPZErgodicity.Main.Evolution.EternalWindowGlue
public import KPZErgodicity.Frozen.Main.EternalSolution.NormalizedEternalPath
import KPZErgodicity.State.ProfileBorelCoordinates
import GreensCDRP.Topology.Provider.CICMTopologyPolish
import GreensCDRP.Topology.CICM.Coordinates
import Mathlib

/-! The measurable normalized path constructed in `lm:u-f`, `f->u1`, and `u999`. -/

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory
open scoped ENNReal Topology

private noncomputable def divideProfile (c : ℝ) (hc : 0 < c) (f : Profile) : Profile :=
  ⟨fun x => f.1 x / c, by
    refine ⟨f.2.1.div_const _, (fun x => div_pos (f.2.2.1 x) hc), ?_⟩
    intro a ha
    simp_rw [div_eq_mul_inv, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (f.2.2.1 _).le)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (f.2.2.2 a ha) ENNReal.ofReal_lt_top⟩

private theorem continuous_divideProfile (c : ℝ) (hc : 0 < c) :
    Continuous (divideProfile c hc) := by
  -- The value, reciprocal, and Gaussian-mass coordinates scale continuously.
  have hv : Continuous (fun f : Profile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  have hi : Continuous (fun f : Profile =>
      (⟨fun x => (f.1 x)⁻¹, f.2.1.inv₀ (fun x => (f.2.2.1 x).ne')⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_inv
  change Continuous[instTopologicalSpaceProfile, GreensCDRP.cicmTopology]
    (divideProfile c hc)
  simp only [GreensCDRP.cicmTopology, continuous_iff_coinduced_le,
    le_inf_iff, le_iInf_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    convert (continuous_const (y := c⁻¹)).smul hv using 1
    ext f x
    exact div_eq_inv_mul _ _
  · rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    convert (continuous_const (y := c)).smul hi using 1
    ext f x
    change (f.1 x / c)⁻¹ = c * (f.1 x)⁻¹
    rw [inv_div, div_eq_mul_inv]
  · intro a
    rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    have hg : Continuous (fun f : Profile =>
        ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x) :=
      continuous_iff_le_induced.mpr (GreensCDRP.cicmTopology_le_induced_gauss a)
    convert hg.div_const c using 1
    funext f
    change (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * (f.1 x / c)) = _
    simp_rw [← mul_div_assoc]
    exact integral_div _ _

private theorem measurable_profile_iff {X : Type*} [mX : MeasurableSpace X]
    (F : X → Profile) :
    Measurable F ↔ ∀ q : ℚ, Measurable (fun x => (F x).1 (q : ℝ)) := by
  let : PolishSpace Profile := GreensCDRP.Provider.cicm_topology_polish.2
  let e : Profile → ℚ → ℝ := fun f q => f.1 (q : ℝ)
  have hc : Continuous e := continuous_pi fun _ =>
    continuous_profile_value_provider.comp (continuous_id.prodMk continuous_const)
  have hi : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    funext x
    exact Rat.denseRange_cast.induction_on x
      (isClosed_eq f.2.1 g.2.1) (fun q => congrFun h q)
  -- The Polish profile space embeds measurably into its rational evaluations.
  have he := (hc.measurableEmbedding hi).comap_eq
  have hb : borel Profile = ⨆ q : ℚ, MeasurableSpace.comap
      (fun f : Profile => f.1 (q : ℝ)) (borel ℝ) := by
    change MeasurableSpace.comap e inferInstance = borel Profile at he
    rw [← (BorelSpace.measurable_eq : Real.measurableSpace = borel ℝ)]
    simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def, e] using he.symm
  simp only [measurable_iff_comap_le, BorelSpace.measurable_eq, hb,
    MeasurableSpace.comap_iSup, iSup_le_iff,
    MeasurableSpace.comap_comp, Function.comp_def]

private theorem exp_readout_ratio
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (ω : Sample M) (g : ℕ → State) (p : Gamma)
    (hp : ∀ n : ℕ, restrictS (-(n : ℝ)) p =
      jointS M (-(n : ℝ)) (ω, g n))
    (n : ℕ) (t : ℝ) (ht : -(n : ℝ) ≤ t) (x : ℝ) :
    Real.exp (p.2 (0, 0, t, x)) =
      (physicalSolution M (-(n : ℝ)) ⟨t, ht⟩ ω.1 (g n).1 x).toReal /
        (physicalSolution M (-(n : ℝ)) ⟨0, by simp⟩ ω.1 (g n).1 0).toReal := by
  -- Restriction identifies the logarithmic readout on the entire closed window.
  have heq := congrArg (fun q : GammaS (-(n : ℝ)) =>
    q.2 ⟨(0, 0, t, x), by simp, ht⟩) (hp n)
  change p.2 (0, 0, t, x) =
    Real.log (physicalSolution M (-(n : ℝ)) ⟨t, ht⟩ ω.1 (g n).1 x).toReal -
      Real.log (physicalSolution M (-(n : ℝ)) ⟨0, by simp⟩ ω.1 (g n).1 0).toReal at heq
  -- Regularity includes the initial-time branch and gives positive real values.
  rw [heq, Real.exp_sub,
    Real.exp_log (((ω.2 (-(n : ℝ)) (g n).1).valid ⟨t, ht⟩).2.2.1 x),
    Real.exp_log (((ω.2 (-(n : ℝ)) (g n).1).valid ⟨0, by simp⟩).2.2.1 0)]

private theorem exists_path_of_windows
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (ω : Sample M) (g : ℕ → State) (p : Gamma)
    (hp : ∀ n : ℕ, restrictS (-(n : ℝ)) p =
      jointS M (-(n : ℝ)) (ω, g n)) :
    ∃ u : NormalizedEternalPath, ∀ t x, (u.1 t).1 x = Real.exp (p.2 (0, 0, t, x)) := by
  let v : ℝ → ℝ → ℝ := fun t x => Real.exp (p.2 (0, 0, t, x))
  have hden (n : ℕ) :
      0 < (physicalSolution M (-(n : ℝ)) ⟨0, by simp⟩ ω.1 (g n).1 0).toReal :=
    ((ω.2 (-(n : ℝ)) (g n).1).valid ⟨0, by simp⟩).2.2.1 0
  -- Every time belongs to a negative integer window, giving the literal CICM profile.
  have hmem (t : ℝ) : v t ∈ GreensCDRP.cicm := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    have ht : -(n : ℝ) ≤ t := by linarith only [hn]
    have heq : v t = (divideProfile _ (hden n)
        (solutionProfile M (-(n : ℝ)) ⟨t, ht⟩ ω.1 (g n).1
          ((ω.2 _ _).valid _))).1 := by
      funext x
      exact exp_readout_ratio M ω g p hp n t ht x
    rw [heq]
    exact (divideProfile _ (hden n) _).2
  let U : ℝ → Profile := fun t => ⟨v t, hmem t⟩
  have hagree (n : ℕ) (t : ℝ) (ht : -(n : ℝ) ≤ t) :
      U t = divideProfile _ (hden n)
        (solutionProfile M (-(n : ℝ)) ⟨t, ht⟩ ω.1 (g n).1
          ((ω.2 _ _).valid _)) := by
    apply Subtype.ext
    funext x
    exact exp_readout_ratio M ω g p hp n t ht x
  -- On a neighborhood of each time, divide one continuous physical path by its
  -- fixed value at (0,0). Clamping time only extends this local comparison path.
  have hcont : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    have ht : -(n : ℝ) < t := by linarith only [hn]
    let T : ℝ → Set.Ici (-(n : ℝ)) := fun s => ⟨max (-(n : ℝ)) s, le_max_left _ _⟩
    have hT : Continuous T := (continuous_const.max continuous_id).subtype_mk _
    have hc := (continuous_divideProfile _ (hden n)).comp
      ((ω.2 (-(n : ℝ)) (g n).1).continuous.comp hT)
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have heq : T s = (⟨s, hs.le⟩ : Set.Ici (-(n : ℝ))) :=
      Subtype.ext (max_eq_right hs.le)
    dsimp only [Function.comp_def]
    rw [heq]
    exact hagree n s hs.le
  have hzero : (U 0).1 0 = 1 := by
    rw [hagree 0 0 (by simp)]
    change _ / _ = 1
    exact div_self (hden 0).ne'
  exact ⟨⟨⟨U, hcont⟩, hzero⟩, fun _ _ => rfl⟩

/-- `lm:u-f`, `f->u1`, `u999` (KM-E7): an invariant profile gives a measurable
continuous eternal profile path, normalized at (0,0), whose physical ratios from
all negative integer starts hold on one common event. -/
theorem exists_normalized_path_of_invariant_graph
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D) (f : InvariantProfile D) :
    ∃ u : Ω → NormalizedEternalPath, Measurable u ∧
      ∀ᵐ ω ∂M.probability, ∀ (n : ℕ) (t : ℝ) (ht : -(n : ℝ) ≤ t) (x : ℝ),
        ((u ω).1 t).1 x =
          (physicalSolution M (-(n : ℝ)) ⟨t, ht⟩ ω
            (f.1 (B.theta (-(n : ℝ)) ω)).1 x).toReal /
          (physicalSolution M (-(n : ℝ)) ⟨0, by simp⟩ ω
            (f.1 (B.theta (-(n : ℝ)) ω)).1 0).toReal := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : PolishSpace Profile := GreensCDRP.Provider.cicm_topology_polish.2
  let g : ℕ → Ω → State := fun n ω => f.1 (B.theta (-(n : ℝ)) ω)
  have hg (n : ℕ) : Measurable (g n) :=
    f.2.1.comp (B.measure_preserving (-(n : ℝ))).measurable
  -- Adjacent invariant-graph restarts glue on the same original noise sample.
  have hstep (n : ℕ) : ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω,
      sols M (-((n + 1 : ℕ) : ℝ))
        ⟨-(n : ℝ), by
          change -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ)
          push_cast
          linarith⟩ ⟨ω, h⟩ (g (n + 1) ω) = g n ω :=
    sols_invariant_graph_restart_ae M B D hD f
      (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)) (by push_cast; linarith)
  obtain ⟨E, hEm, hE, reg, p, hp, hrest⟩ :=
    exists_glued_she_restart_windows M g hg hstep
  have hpaths (ω : E) := exists_path_of_windows M ⟨ω.1, reg ω⟩
    (fun n => g n ω.1) (p ω) (hrest ω)
  choose U hU using hpaths
  -- Rational spatial evaluations generate the Borel field of Profile, and time
  -- evaluations generate the Borel field of continuous paths.
  have hUm : Measurable U := by
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    apply (measurable_profile_iff _).mpr
    intro q
    simp_rw [hU]
    exact Real.continuous_exp.measurable.comp
      ((ContinuousMap.measurable_eval (0, 0, t, (q : ℝ))).comp hp.snd)
  -- Extend by a single existing path on the null complement of the measurable E.
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero (by rw [hE]; exact one_ne_zero)
  let u := Function.extend (Subtype.val : E → Ω) U (fun _ => U ⟨ω₀, hω₀⟩)
  have hum : Measurable u :=
    (MeasurableEmbedding.subtype_coe hEm).measurable_extend hUm measurable_const
  refine ⟨u, hum, ?_⟩
  have hEae : ∀ᵐ ω ∂M.probability, ω ∈ E := (mem_ae_iff_prob_eq_one hEm).mpr hE
  filter_upwards [hEae] with ω hω
  intro n t ht x
  have hext : u ω = U ⟨ω, hω⟩ :=
    Function.Injective.extend_apply Subtype.coe_injective _ _ ⟨ω, hω⟩
  rw [hext, hU]
  exact exp_readout_ratio M ⟨ω, reg ⟨ω, hω⟩⟩ (fun n => g n ω)
    (p ⟨ω, hω⟩) (hrest ⟨ω, hω⟩) n t ht x

end KPZErgodicity
