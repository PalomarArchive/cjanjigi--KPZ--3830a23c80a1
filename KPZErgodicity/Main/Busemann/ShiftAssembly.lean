module

public import KPZErgodicity.Main.Busemann.ShiftPhysicalSpecialization
public import KPZErgodicity.Main.Busemann.ShiftPhysicalQuotient
public import KPZErgodicity.Main.Busemann.ShiftEventAugment
public import KPZErgodicity.Main.Busemann.ShiftMixtureLimit
public import KPZErgodicity.Main.Busemann.ShiftEndpointExtension

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- CDRP Busemann shift covariance on one completed full event for each fixed shift.
This assembles `busemann_shift_common_event`, `busemann_shift_event_augment`,
`busemann_shift_physical_controls`, `shift_physical_quotient_limit`,
`point_source_ratio_quotient_limit`, `green_shift_mixture_limit` and
`cocycle_eq_of_rational_short_gap`, following steps 2–4 of
`runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md` and the shifted-frame
extension in `runs/KM-PROVE-SHIFT-FINAL/plan.md`. -/
theorem busemann_shift_covariance_assembly
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r z : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (ω : HermiteSobolev.HDual), ω ∈ E →
        signedCocycleShift r z (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
  classical
  -- Choose the event before any slope, sign or endpoint.
  obtain ⟨m, hm, E, hE, hEfull, hcommon⟩ :=
    busemann_shift_common_event ι U R P W hW hrecall Z hZ B hB r z
  obtain ⟨E', hsub, hE', hE'full, haug⟩ :=
    busemann_shift_event_augment ι U R P W hW Z hZ B hB r z E hE hEfull
  refine ⟨E', hE', hE'full, ?_⟩
  -- Fix a sample on the event; all subsequent parameter choices are pointwise.
  have hall (ω : HermiteSobolev.HDual) (hω : ω ∈ E')
      (lam : ℝ) (sig : BusemannSign) :
      ∀ a b : ℝ × ℝ,
        B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω) lam sig (a,b) =
          signedCocycleShift (-r) (-z) (B ω) lam sig (a,b) := by
    let θω := HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω
    obtain ⟨hfield, hshift, hbridge⟩ := hcommon ω (hsub hω)
    obtain ⟨hadd, htail⟩ := haug ω hω
    have hθ : θω ∈ ({ω, θω} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have h₀ : ω ∈ ({ω, θω} : Set _) := Set.mem_insert _ _
    have hrat (s x t y : ℚ) (hst' : 0 < (t : ℝ) - s)
        (hts : (t : ℝ) - s < 1) :
        B θω lam sig (((s : ℝ),(x : ℝ)),((t : ℝ),(y : ℝ))) =
          signedCocycleShift (-r) (-z) (B ω) lam sig
            (((s : ℝ),(x : ℝ)),((t : ℝ),(y : ℝ))) := by
      have hst : (s : ℝ) < t := by linarith only [hst']
      obtain ⟨e, hte, hes⟩ := exists_rat_btwn (show (t : ℝ) < (s : ℝ) + 1 by
        linarith only [hts])
      -- One physical diagonal retains both exterior errors and all ray tests.
      obtain ⟨K, lo, p, hi, N, v₀, v₁, _, _, _, _, horder, _, _, _, hctl⟩ :=
        busemann_shift_physical_controls ι U R Z B r z m hm ω
          (fun η hη => (hfield η hη).1)
          (fun η hη => (hfield η hη).2.1)
          (fun η hη => (hfield η hη).2.2.2.2.2) hbridge lam sig s x t y e
      let L : ℕ → ℝ := fun j => (N j : ℝ) + (K : ℝ) + 1
      let d : ℕ → ℝ := fun j => -L j
      let a : ℕ → ℝ := fun j => d j - ((m : ℝ) - r)
      let v : ℕ → ℝ := fun j => (p j : ℝ) * L j + ((p j : ℝ) * m + z)
      let low : ℕ → ℝ := fun j => (lo j : ℝ) * L j
      let high : ℕ → ℝ := fun j => (hi j : ℝ) * L j
      have had (j : ℕ) : a j < d j := sub_lt_self _ (sub_pos.mpr hm)
      rcases hctl with ⟨_, ⟨hguard, hexterior⟩, hsource, hsourceLim,
        hray, hrayLim, _, _⟩
      have hds (j : ℕ) : d j < (s : ℝ) := hguard j (s,x) (by simp)
      have hdt (j : ℕ) : d j < (t : ℝ) := (hds j).trans hst
      have hde (j : ℕ) : d j < (e : ℝ) := (hdt j).trans hte
      have hband (j : ℕ) : low j < high j := by
        have ho : (lo j : ℝ) < hi j := Rat.cast_lt.mpr ((horder j).1.trans (horder j).2.1)
        have hL : 0 < L j := by
          dsimp only [L]
          positivity
        exact mul_lt_mul_of_pos_right ho hL
      let α := B ω lam sig ((((s : ℝ)-r,(x : ℝ)-z),((t : ℝ)-r,(y : ℝ)-z)))
      let β := B θω lam sig (((s : ℝ),(x : ℝ)),((t : ℝ),(y : ℝ)))
      -- Literal finite-shift conversion keeps the original index N+K+m.
      have hfull := shift_physical_quotient_limit (Z ω) (Z θω)
        r z s x t y hst m K hm N p hds hshift
        (fun j => v₀ (p j) (N j)) (Real.exp α)
        (Eventually.of_forall fun j => (hsource j).1) hsourceLim
      have hfullLim : Tendsto (fun j =>
          AppendixC.green (Z θω) (a j) (v j) t y ((had j).trans (hdt j)) /
          AppendixC.green (Z θω) (a j) (v j) s x ((had j).trans (hds j)))
          atTop (𝓝 (Real.exp α)) := by
        simpa only [v, a, d, L, add_assoc] using hfull.2.2.2
      -- Each fixed endpoint eventually belongs to the growing finite test family.
      have hrayWitness (k : ℕ) (q : ℕ → ℚ) (hq : ∀ j, q j ∈ ({lo j, hi j} : Set ℚ)) :
          ∀ᶠ j in atTop,
            is_point_source_ratio (Z θω) (d j) ((q j : ℝ) * L j) s x
              (shiftPhysicalEndpoint s t y e k).1 (shiftPhysicalEndpoint s t y e k).2
              (v₁ (q j) (N j) k) := by
        filter_upwards [eventually_ge_atTop k] with j hj
        exact (hray j k (by omega) (q j) (hq j)).1
      have hrayLiteral (k : ℕ)
          (hk : ∀ j, d j < ((shiftPhysicalEndpoint s t y e k).1 : ℝ)) :
          Tendsto (fun j => AppendixC.green (Z θω) (d j) (low j)
            (shiftPhysicalEndpoint s t y e k).1 (shiftPhysicalEndpoint s t y e k).2 (hk j) /
            AppendixC.green (Z θω) (d j) (low j) s x (hds j)) atTop
            (𝓝 (Real.exp (B θω lam sig (((s : ℝ),(x : ℝ)),
              (((shiftPhysicalEndpoint s t y e k).1 : ℝ),
                ((shiftPhysicalEndpoint s t y e k).2 : ℝ)))))) ∧
          Tendsto (fun j => AppendixC.green (Z θω) (d j) (high j)
            (shiftPhysicalEndpoint s t y e k).1 (shiftPhysicalEndpoint s t y e k).2 (hk j) /
            AppendixC.green (Z θω) (d j) (high j) s x (hds j)) atTop
            (𝓝 (Real.exp (B θω lam sig (((s : ℝ),(x : ℝ)),
              (((shiftPhysicalEndpoint s t y e k).1 : ℝ),
                ((shiftPhysicalEndpoint s t y e k).2 : ℝ)))))) := by
        constructor
        · exact (point_source_ratio_quotient_limit (Z θω) d low _ _ _ _ _ hds hk _
            (hrayWitness k lo (by intro j; simp)) (hrayLim k).1).2
        · exact (point_source_ratio_quotient_limit (Z θω) d high _ _ _ _ _ hds hk _
            (hrayWitness k hi (by intro j; simp)) (hrayLim k).2).2
      obtain ⟨hzero, hone, hinteger⟩ := shift_physical_endpoint_family s t y e
      have htest := hrayLiteral 0 (by simpa only [hzero] using hdt)
      simp only [hzero] at htest
      have hmass := hrayLiteral 1 (by simpa only [hone] using hde)
      simp only [hone, Rat.cast_zero] at hmass
      -- At each integer radius both rays have one shared positive endpoint limit.
      have hend (J : ℕ) (hJ : 1 ≤ J) (u : ℝ)
          (hu : u ∈ ({-(J : ℝ), (J : ℝ)} : Set ℝ)) :
          ∃ c : ℝ, 0 < c ∧
            Tendsto (fun j => AppendixC.green (Z θω) (d j) (low j) s u (hds j) /
              AppendixC.green (Z θω) (d j) (low j) s x (hds j)) atTop (𝓝 c) ∧
            Tendsto (fun j => AppendixC.green (Z θω) (d j) (high j) s u (hds j) /
              AppendixC.green (Z θω) (d j) (high j) s x (hds j)) atTop (𝓝 c) := by
        refine ⟨Real.exp (B θω lam sig (((s : ℝ),(x : ℝ)),((s : ℝ),u))),
          Real.exp_pos _, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · have hj := hrayLiteral (2 * J) (by simpa only [(hinteger J hJ).1] using hds)
          simpa only [(hinteger J hJ).1, Rat.cast_neg, Rat.cast_natCast] using hj
        · have hj := hrayLiteral (2 * J + 1) (by
            simpa only [(hinteger J hJ).2.1] using hds)
          simpa only [(hinteger J hJ).2.1, Rat.cast_natCast] using hj
      -- The augmented event supplies the fixed-time kernel tail used by the mixture.
      have hkernel (ε : ℝ) (hε : 0 < ε) :
          ∃ J : ℕ, 1 ≤ J ∧ ∀ u ∉ Set.Icc (-(J : ℝ)) (J : ℝ),
            AppendixC.green (Z θω) s u t y hst /
              AppendixC.green (Z θω) s u e 0 (hst.trans hte) ≤ ε := by
        obtain ⟨δ, A, hδ, hA⟩ := htail s t e y hst hte (by linarith only [hes]) ε hε
        obtain ⟨J, hJ⟩ := exists_nat_gt (max A 1)
        have hJA : A ≤ (J : ℝ) := (le_max_left A 1).trans hJ.le
        have hJ1 : 1 ≤ J := by exact_mod_cast (le_max_right A 1).trans hJ.le
        refine ⟨J, hJ1, ?_⟩
        intro u hu
        have huJ : (J : ℝ) ≤ |u| := by
          by_contra hn
          have hab : |u| ≤ (J : ℝ) := (not_le.mp hn).le
          exact hu (abs_le.mp hab)
        exact (hA u t hst (by simpa only [sub_self, abs_zero] using hδ)
          (hJA.trans huJ)).le
      -- The mixture identifies the original full-source and shifted signed limits.
      have hmix := green_shift_mixture_limit (Z θω) (hfield θω hθ).2.2.2.1
        (hfield θω hθ).2.2.2.2.1 s x t y e hst hte hes
        a d v low high had hds hband α β
        (hexterior (s,x) (by simp)).2 (hexterior (t,y) (by simp)).2
        hfullLim htest.1 htest.2 ⟨_, _, hmass.1, hmass.2⟩ hend hkernel
      change β = B ω lam sig
        (((s : ℝ) + -r,(x : ℝ) + -z),((t : ℝ) + -r,(y : ℝ) + -z))
      simpa only [α, sub_eq_add_neg] using hmix.2.2.2.symm
    -- Extend in the shifted frame; arbitrary real translations need not be rational.
    apply cocycle_eq_of_rational_short_gap
      (signedCocycleShift (-r) (-z) (B ω) lam sig) (B θω lam sig) ?_ ?_ hrat
    · intro a c d
      exact hadd ω h₀ lam sig (a.1-r) (a.2-z) (c.1-r) (c.2-z) (d.1-r) (d.2-z)
    · intro a c d
      exact hadd θω hθ lam sig a.1 a.2 c.1 c.2 d.1 d.2
  intro s x t y lam sig ω hω
  -- Translate the now arbitrary real endpoints by (+r,+z).
  have h := hall ω hω lam sig (s+r,x+z) (t+r,y+z)
  change B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω) lam sig
    ((s+r,x+z),(t+r,y+z)) = B ω lam sig
      ((s+r+-r,x+z+-z),(t+r+-r,y+z+-z)) at h
  change B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω) lam sig
    ((s+r,x+z),(t+r,y+z)) = B ω lam sig ((s,x),(t,y))
  simpa only [add_neg_cancel_right] using h

end KPZErgodicity

end
