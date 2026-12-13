module

public import KPZHorizon.Frozen.SemiDiscrete.ExpProfile
public import KPZHorizon.Frozen.SemiDiscrete.IsNormalizedSdBoundary
public import KPZHorizon.Frozen.SemiDiscrete.SdLayerWeight
public import KPZHorizon.Frozen.SemiDiscrete.SdQueueInputs
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection

public import KPZHorizon.SemiDiscreteAux
public import KPZHorizon.Horizon
public import KPZHorizon.QueueChain
public import PathLaws.Queues.SimplexFormula

@[expose] public section

/-! # Semi-discrete boundary queues

Source: H `Zf`, `Zcomp`, Proposition 4.1 `prop:OCYinvar`, and `OCYZinvar`.
The level-zero calculation and final-layer convolution identify normalized
boundary profiles with successive common-driver queues. Left slopes give
the positive finite integrals required at every step.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws PathLaws.Queues PathLaws.Polymer.SemiDiscrete

universe u

namespace KPZHorizon

/-- H `prop:OCYinvar`, first displayed computation: at level zero, `Zf`
is the half-line integral of `exp(β(Y(x)+B_0(x,y)))`. -/
-- ERRATUM KH-E52: the level-zero kernel is the semi-discrete kernel.
theorem zBoundary_zero_exp_provider (β : PositiveTemperature) (B : Environment)
    (Y : C(ℝ, ℝ)) (h : boundary_path_domain B β 0 (expProfile β Y)) (y : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (β.1 * (Y x + B 0 y - B 0 x))) (Set.Iic y) ∧
      (zBoundary B β 0 (expProfile β Y) y (h y)).1 =
        ∫ x in Set.Iic y, Real.exp (β.1 * (Y x + B 0 y - B 0 x)) := by
  -- Equal inclusive levels give the single Brownian exponential increment.
  have he : boundaryWeight B β 0 (by omega) (expProfile β Y) y =
      (fun x : ℝ => Real.exp (β.1 * (Y x + B 0 y - B 0 x))) ∘ Subtype.val := by
    funext x
    dsimp only [boundaryWeight, expProfile, ContinuousMap.coe_mk, Function.comp_apply]
    rw [zSd_same_level_provider B β 0 ⟨(x.1, y), x.2⟩, ← Real.exp_add]
    congr 1
    ring
  -- Transfer the guarded subtype integral back to the half-line integral.
  constructor
  · rw [integrableOn_iff_comap_subtypeVal measurableSet_Iic, ← he]
    exact (h y).2 (by omega)
  · rw [(zBoundary B β 0 (expProfile β Y) y (h y)).2.2 (by omega) |>.2, he]
    exact integral_subtype_comap measurableSet_Iic (fun x : ℝ => Real.exp (β.1 * (Y x + B 0 y - B 0 x)))

/-- H `prop:OCYinvar`, base case using `Did`: the normalized level-zero
boundary partition profile is `exp(β D_β(B_0,Y))` on the queue's domain. -/
-- ERRATUM KH-E52: retain the temperature subscript and the guarded queue graph.
theorem normalized_sd_boundary_zero_queue_provider (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (Y η : PinnedPath) (hη : is_d β (B 0) Y η) :
    is_normalized_sd_boundary β (fun j => (B j).1) 0
      (expProfile β Y.1) (expProfile β η.1) := by
  obtain ⟨p, hp, hη⟩ := hη
  have hB : p.1.1 = B 0 := congrArg Prod.fst hp
  have hY : p.1.2 = Y := congrArg Prod.snd hp
  -- Separate the endpoint exponential from the integrable queue weight.
  have he (y : ℝ) : boundaryWeight (fun j => (B j).1) β 0 (by omega)
      (expProfile β Y.1) y =
      (fun x : ℝ => Real.exp (β.1 * B 0 y) * queueWeight β p.1.1 p.1.2 x) ∘
        Subtype.val := by
    funext x
    dsimp only [boundaryWeight, expProfile, ContinuousMap.coe_mk, Function.comp_apply]
    rw [zSd_same_level_provider (fun j => (B j).1) β 0 ⟨(x.1, y), x.2⟩]
    dsimp only [queueWeight]
    rw [hB, hY, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h : boundary_path_domain (fun j => (B j).1) β 0 (expProfile β Y.1) := by
    intro y
    refine ⟨by omega, fun hn => ?_⟩
    rw [he, ← integrableOn_iff_comap_subtypeVal measurableSet_Iic]
    exact ((p.2.2 y).2.1).const_mul _
  have hz (y : ℝ) : (zBoundary (fun j => (B j).1) β 0
      (expProfile β Y.1) y (h y)).1 =
      Real.exp (β.1 * B 0 y) * queueWeightIntegral β p y := by
    rw [(zBoundary _ β 0 _ y (h y)).2.2 (by omega) |>.2, he]
    simp only [Function.comp_apply]
    rw [integral_const_mul]
    congr 1
    exact integral_subtype_comap measurableSet_Iic (queueWeight β p.1.1 p.1.2)
  -- Normalize at zero, then apply the approved departure exponential formula.
  refine ⟨h, zBoundary_pos_provider _ β 0 _ 0 (h 0) (fun x => Real.exp_pos _), ?_⟩
  intro y
  change Real.exp (β.1 * η y) = _
  rw [hη y, d_exponential_formula, hB, hz y, hz 0, (B 0).2, mul_zero,
    Real.exp_zero, one_mul, mul_div_assoc]

/-- H `prop:OCYinvar`, induction computation: `Zcomp` and Tonelli give
the convolution with the final Brownian increment, with its absolute integrability. -/
-- ERRATUM KH-E52: split the inclusive levels at n+1 and use integer levels throughout.
theorem zBoundary_succ_exp_provider (β : PositiveTemperature) (B : Environment) (n : ℕ)
    (Y : C(ℝ, ℝ)) (h : boundary_path_domain B β (n : ℤ) (expProfile β Y))
    (hnext : boundary_path_domain B β ((n : ℤ) + 1) (expProfile β Y)) (y : ℝ) :
    Integrable (sdLayerWeight β B n (expProfile β Y) h y)
        (volume.comap (Subtype.val : Set.Iic y → ℝ)) ∧
      (zBoundary B β ((n : ℤ) + 1) (expProfile β Y) y (hnext y)).1 =
        ∫ w : Set.Iic y, sdLayerWeight β B n (expProfile β Y) h y w
          ∂(volume.comap (Subtype.val : Set.Iic y → ℝ)) := by
  -- `Zcomp` splits off the final level; Tonelli gives its integrability guard,
  -- and Fubini identifies the convolution in the same half-line coordinates.
  have hc := boundary_succ_convolution β B n (expProfile β Y)
    (fun x => (Real.exp_pos _).le) h y
  constructor
  · exact (integrableOn_iff_comap_subtypeVal measurableSet_Iic).mp (hc.1.mp (hnext y))
  · exact (hc.2 (hnext y)).trans (integral_subtype_comap measurableSet_Iic _).symm

/-- H `prop:OCYinvar`, induction after normalization: one more layer is
the departure driven by `B_(n+1)`. Its integral domain is concluded. -/
-- ERRATUM KH-E52: use D_β with the fresh driver first, and conclude finite integrals.
theorem normalized_sd_boundary_succ_queue_provider (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (n : ℕ) (Y η ζ : PinnedPath)
    (hη : is_normalized_sd_boundary β (fun j => (B j).1) (n : ℤ)
      (expProfile β Y.1) (expProfile β η.1))
    (hζ : is_d β (B ((n : ℤ) + 1)) η ζ) :
    is_normalized_sd_boundary β (fun j => (B j).1) ((n : ℤ) + 1)
      (expProfile β Y.1) (expProfile β ζ.1) := by
  obtain ⟨h, hc, hη⟩ := hη
  obtain ⟨p, hp, hζ⟩ := hζ
  have hB : p.1.1 = B ((n : ℤ) + 1) := congrArg Prod.fst hp
  have hY : p.1.2 = η := congrArg Prod.snd hp
  let c := (zBoundary (fun j => (B j).1) β n (expProfile β Y.1) 0 (h 0)).1
  have hc0 : c ≠ 0 := hc.ne'
  -- Undo the previous normalization using its strictly positive denominator.
  have hz (w : ℝ) : (zBoundary (fun j => (B j).1) β n
      (expProfile β Y.1) w (h w)).1 = c * Real.exp (β.1 * η w) := by
    have he := (eq_div_iff hc0).mp (hη w)
    exact he.symm.trans (mul_comm _ _)
  -- The next-layer weight is a positive constant times the new queue weight.
  have he (y w : ℝ) : Real.exp (β.1 * (B ((n : ℤ) + 1) y - B ((n : ℤ) + 1) w)) *
      (zBoundary (fun j => (B j).1) β n (expProfile β Y.1) w (h w)).1 =
      (c * Real.exp (β.1 * B ((n : ℤ) + 1) y)) * queueWeight β p.1.1 p.1.2 w := by
    rw [hz]
    dsimp only [queueWeight]
    rw [hB, hY]
    calc
      _ = c * (Real.exp (β.1 * (B ((n : ℤ) + 1) y - B ((n : ℤ) + 1) w)) *
          Real.exp (β.1 * η w)) := by ring
      _ = _ := by rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hi (y : ℝ) : IntegrableOn (fun w : ℝ =>
      Real.exp (β.1 * (B ((n : ℤ) + 1) y - B ((n : ℤ) + 1) w)) *
        (zBoundary (fun j => (B j).1) β n (expProfile β Y.1) w (h w)).1) (Set.Iic y) := by
    simp_rw [he]
    exact ((p.2.2 y).2.1).const_mul _
  -- The queue weight is integrable, so the converse Tonelli implication
  -- constructs the next boundary domain before evaluating its integral.
  have hn : boundary_path_domain (fun j => (B j).1) β ((n : ℤ) + 1)
      (expProfile β Y.1) := fun y =>
    (boundary_succ_convolution β (fun j => (B j).1) n (expProfile β Y.1)
      (fun x => (Real.exp_pos _).le) h y).1.mpr (hi y)
  have hnval (y : ℝ) : (zBoundary (fun j => (B j).1) β ((n : ℤ) + 1)
      (expProfile β Y.1) y (hn y)).1 =
      (c * Real.exp (β.1 * B ((n : ℤ) + 1) y)) * queueWeightIntegral β p y := by
    rw [(boundary_succ_convolution β (fun j => (B j).1) n (expProfile β Y.1)
      (fun x => (Real.exp_pos _).le) h y).2 (hn y)]
    simp_rw [he]
    exact integral_const_mul _ _
  -- The positive common constant cancels in normalization; `Did` identifies the departure.
  refine ⟨hn, zBoundary_pos_provider _ β _ _ 0 (hn 0) (fun x => Real.exp_pos _), ?_⟩
  intro y
  change Real.exp (β.1 * ζ y) = _
  rw [hζ y, d_exponential_formula, hB, hnval y, hnval 0,
    (B ((n : ℤ) + 1)).2, mul_zero, Real.exp_zero, mul_one]
  field_simp [hc0, (p.2.2 0).2.2.ne']

/-- H `prop:OCYinvar`: the same next-layer driver updates every projected
drift by the already specified common-driver queue rule `eqn:OCYMC`. -/
-- ERRATUM KH-E52: keep one environment and one fresh driver for the entire vector.
theorem normalized_sd_boundary_common_driver_provider (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (n k : ℕ) (Y η ζ : Fin k → PinnedPath)
    (hη : ∀ i : Fin k, is_normalized_sd_boundary β (fun j => (B j).1) (n : ℤ)
      (expProfile β (Y i).1) (expProfile β (η i).1))
    (hζ : is_queue_update β (B ((n : ℤ) + 1)) η ζ) :
    ∀ i : Fin k, is_normalized_sd_boundary β (fun j => (B j).1) ((n : ℤ) + 1)
      (expProfile β (Y i).1) (expProfile β (ζ i).1) := by
  -- Apply the scalar recursion with precisely the same fresh driver in each coordinate.
  intro i
  exact normalized_sd_boundary_succ_queue_provider β B n (Y i) (η i) (ζ i) (hη i) (hζ i)

/-- H `prop:OCYinvar`: the first input of the level-`n` queue is `B_n`. -/
theorem sdQueueInputs_head (B : ℤ → PinnedPath) (n : ℕ) (Y : PinnedPath) :
    sdQueueInputs B n Y 0 = B (n : ℤ) := by
  simp only [sdQueueInputs, Fin.snoc_apply_zero, Fin.val_zero, Nat.sub_zero]

/-- H `prop:OCYinvar`: removing the fresh driver leaves the preceding layer's inputs. -/
theorem sdQueueInputs_tail (B : ℤ → PinnedPath) (n : ℕ) (Y : PinnedPath) :
    (fun i => sdQueueInputs B (n + 1) Y i.succ) = sdQueueInputs B n Y := by
  funext i
  cases i using Fin.lastCases with
  | last => simp only [Fin.succ_last, sdQueueInputs, Fin.snoc_last]
  | cast i =>
    rw [← Fin.castSucc_succ]
    simp only [sdQueueInputs, Fin.snoc_castSucc, Fin.val_succ, Nat.add_sub_add_right]

/-- H `prop:OCYinvar`, iterated base and induction steps: the normalized
boundary profile is the exponential of the right-nested queue `(B_n,...,B_0,Y)`. -/
-- ERRATUM KH-E52: the layer count n means n+1 queues, including level zero.
theorem normalized_sd_boundary_queue_iterate_provider (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (n : ℕ) (Y η : PinnedPath)
    (hη : is_d_iterate β (n + 1) (sdQueueInputs B n Y) η) :
    is_normalized_sd_boundary β (fun j => (B j).1) (n : ℤ)
      (expProfile β Y.1) (expProfile β η.1) := by
  induction n generalizing η with
  | zero =>
    -- Level zero is a single departure, whose inner iterate is the boundary input.
    obtain ⟨Z, hZ, hd⟩ := hη
    have hZY : Z = Y := hZ.trans (Fin.snoc_last _ _)
    subst Z
    rw [sdQueueInputs_head] at hd
    exact normalized_sd_boundary_zero_queue_provider β B Y η hd
  | succ n ih =>
    -- Peel the fresh driver and apply the preceding layer's normalization.
    obtain ⟨Z, hZ, hd⟩ := hη
    rw [sdQueueInputs_tail] at hZ
    rw [sdQueueInputs_head, Nat.cast_add, Nat.cast_one] at hd
    exact normalized_sd_boundary_succ_queue_provider β B n Y Z η (ih Z hZ) hd

/-- H `lem:OCYlim`, used in `prop:OCYinvar`: a guarded departure inherits
the arrival slope when the driver's left slope is smaller. -/
theorem sd_departure_left_slope (β : PositiveTemperature) (B Y D : PinnedPath)
    (a b : ℝ) (hB : has_left_slope B a) (hY : has_left_slope Y b) (hab : a < b)
    (hD : is_d β B Y D) : has_left_slope D b := by
  obtain ⟨_, p, hp, _, hd⟩ := queue_preserves_left_slopes_provider β B Y a b hB hY hab
  obtain ⟨p', hp', hD⟩ := hD
  have he : p' = p := Subtype.ext (hp'.trans hp.symm)
  subst p'
  have heq : (fun x => D x / x) = (fun x => d β p x / x) := by
    funext x
    rw [hD x]
  change Tendsto (fun x => D x / x) atBot (𝓝 b)
  rw [heq]
  exact hd

/-- H `prop:OCYinvar`, analytic domain used at every induction step:
zero driver slopes and a positive boundary slope give unique successive queues,
preserve that slope, and give all boundary-integral and normalization guards. -/
-- ERRATUM KH-E52: prove the domains from slopes instead of assuming integral finiteness.
theorem sd_boundary_queues_of_left_slopes_provider (β : PositiveTemperature)
    (B : ℤ → PinnedPath) (n : ℕ) (Y : PinnedPath) (l : ℝ) (hl : 0 < l)
    (hB : ∀ j : Fin (n + 1), has_left_slope (B (j.1 : ℤ)) 0)
    (hY : has_left_slope Y l) :
    (∃! η : PinnedPath, is_d_iterate β (n + 1) (sdQueueInputs B n Y) η) ∧
      ∀ η : PinnedPath, is_d_iterate β (n + 1) (sdQueueInputs B n Y) η →
        has_left_slope η l ∧ is_normalized_sd_boundary β (fun j => (B j).1) (n : ℤ)
          (expProfile β Y.1) (expProfile β η.1) := by
  -- Each induction stage keeps slope l; repeated zero driver slopes need no strict ordering.
  induction n with
  | zero =>
    have hb : has_left_slope (B 0) 0 := hB 0
    have hdom := (queue_preserves_left_slopes_provider β (B 0) Y 0 l hb hY hl).1
    obtain ⟨D, hD, huniq⟩ := (queue_outputs_exists_unique_provider β (B 0) Y hdom).2.1
    have hiter (η : PinnedPath) : is_d_iterate β 1 (sdQueueInputs B 0 Y) η ↔
        is_d β (B 0) Y η := by
      constructor
      · rintro ⟨Z, hZ, hd⟩
        have hZY : Z = Y := hZ.trans (Fin.snoc_last _ _)
        subst Z
        rw [sdQueueInputs_head] at hd
        exact hd
      · intro hd
        exact ⟨Y, rfl, by rw [sdQueueInputs_head]; exact hd⟩
    refine ⟨⟨D, (hiter D).mpr hD, fun η hη => huniq η ((hiter η).mp hη)⟩, ?_⟩
    intro η hη
    exact ⟨sd_departure_left_slope β (B 0) Y η 0 l hb hY hl ((hiter η).mp hη),
      normalized_sd_boundary_queue_iterate_provider β B 0 Y η hη⟩
  | succ n ih =>
    have hBold : ∀ j : Fin (n + 1), has_left_slope (B (j.1 : ℤ)) 0 := fun j =>
      hB ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    obtain ⟨⟨Z, hZ, _⟩, hprop⟩ := ih hBold
    have hb : has_left_slope (B ((n : ℤ) + 1)) 0 := by
      simpa only [Fin.val_last, Nat.cast_add, Nat.cast_one] using hB (Fin.last (n + 1))
    have hZl := (hprop Z hZ).1
    have hdom := (queue_preserves_left_slopes_provider β (B ((n : ℤ) + 1)) Z 0 l hb hZl hl).1
    obtain ⟨D, hD, _⟩ := (queue_outputs_exists_unique_provider β (B ((n : ℤ) + 1)) Z hdom).2.1
    have hDiter : is_d_iterate β (n + 1 + 1) (sdQueueInputs B (n + 1) Y) D := by
      refine ⟨Z, ?_, ?_⟩
      · rw [sdQueueInputs_tail]; exact hZ
      · rw [sdQueueInputs_head, Nat.cast_add, Nat.cast_one]; exact hD
    refine ⟨⟨D, hDiter, fun η hη => is_d_iterate_unique β _ _ η D hη hDiter⟩, ?_⟩
    intro η hη
    have heq := is_d_iterate_unique β _ _ η D hη hDiter
    rw [heq]
    exact ⟨sd_departure_left_slope β (B ((n : ℤ) + 1)) Z D 0 l hb hZl hl hD,
      normalized_sd_boundary_queue_iterate_provider β B (n + 1) Y D hDiter⟩

/-- H `OCYZinvar`: the exponentiated horizon projection is measurable on
H's coordinate sigma-field and the continuous vector-path carrier. -/
theorem measurable_horizonExpProjection (β : PositiveTemperature) {k : ℕ}
    (lam : Fin k → ℝ) : Measurable (horizonExpProjection β lam) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  apply Measurable.of_eval
  intro i
  exact (measurable_const.mul ((ContinuousMap.measurable_eval y).comp
    (PathLaws.Cadlag.measurable_eval_provider (lam i)))).exp

/-- H `OCYZinvar`: the guarded normalization determines the entire continuous
boundary profile uniquely, independently of the chosen integral certificates. -/
theorem normalized_sd_boundary_unique (β : PositiveTemperature) (B : Environment)
    (n : ℤ) (f Z Z' : C(ℝ, ℝ))
    (hZ : is_normalized_sd_boundary β B n f Z)
    (hZ' : is_normalized_sd_boundary β B n f Z') : Z = Z' := by
  obtain ⟨_, _, hZ⟩ := hZ
  obtain ⟨_, _, hZ'⟩ := hZ'
  exact ContinuousMap.ext fun y => (hZ y).trans (hZ' y).symm

end KPZHorizon
