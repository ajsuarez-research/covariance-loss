import Mathlib.NumberTheory.Real.Irrational
import CovarianceLoss.PersistentCoverage.RefreshFamily






















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.PersistentSmoother
open CovarianceLoss.SpectralCollapse CovarianceLoss.PersistentCoverage
open scoped Topology ENNReal

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {a : ℝ}

section Smoother

open Classical in
 
noncomputable def trap (r : openSimplex E) : PersistentSmoother E where
  kernel q := if q = r then refreshMatrix 0 (r : EuclideanSpace ℝ E) else 1
  measurable_kernel :=
    Measurable.ite (measurableSet_singleton r) measurable_const measurable_const
  rowStochastic q := by
    split_ifs
    · exact (refresh (E := E) 0 le_rfl zero_le_one).rowStochastic r
    · exact one_mem _
  invariant q := by
    split_ifs with h
    · rw [h]
      exact (refresh (E := E) 0 le_rfl zero_le_one).invariant r
    · rw [transpose_one, one_mulVec]

variable {r : openSimplex E}

theorem kernel_trap_of_ne {q : openSimplex E} (h : q ≠ r) : (trap r).kernel q = 1 :=
  ite_eq_right h

 
theorem eventually_kernel_trap {p : openSimplex E} (h : p ≠ r) :
    ∀ᶠ q in 𝓝 p, (trap r).kernel q = 1 := by
  filter_upwards [isOpen_ne.mem_nhds h] with q hq
  exact kernel_trap_of_ne hq

 
theorem step_congr {S T : PersistentSmoother E} {q : openSimplex E}
    (h : S.kernel q = T.kernel q) (n : ℕ) (y : E) : S.step a n q y = T.step a n q y := by
  simp only [step, PersistentSmoother.row, h]

theorem step_trap_self (n : ℕ) (y : E) : (trap r).step a n r y = r := by
  rw [step_congr (T := refresh 0 le_rfl zero_le_one) (ite_eq_left rfl), step_refresh, zero_div,
    zero_smul, add_zero]

theorem step_trap_of_ne {q : openSimplex E} (h : q ≠ r) (n : ℕ) (y : E) :
    (trap r).step a n q y = (refresh 1 zero_le_one le_rfl).step a n q y := by
  refine step_congr ?_ n y
  rw [kernel_trap_of_ne h, kernel_refresh]
  simp [refreshMatrix]

end Smoother

section Path

variable {r : openSimplex E} (ha : 0 < a) (q₀ : openSimplex E) {x₀ : E}



theorem mul_state_identity (n : ℕ) (ω : ℕ → E) :
    (a + n) * ((refresh (E := E) 1 zero_le_one le_rfl).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) x₀ =
      a * (q₀ : EuclideanSpace ℝ E) x₀ + ((range n).filter fun i => ω i = x₀).card := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have h1 : a + n + 1 ≠ 0 := by positivity
    rw [samplePrefix_succ, state_snoc, step_refresh, range_add_one, filter_insert]
    set q := (refresh (E := E) 1 zero_le_one le_rfl).state ha q₀ n (samplePrefix n ω)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply,
      eq_comm (a := x₀)]
    have h2 : (a + ((n + 1 : ℕ) : ℝ)) * ((q : EuclideanSpace ℝ E) x₀ +
        1 / (a + n + 1) * ((if ω n = x₀ then 1 else 0) - (q : EuclideanSpace ℝ E) x₀)) =
        (a + n) * (q : EuclideanSpace ℝ E) x₀ + if ω n = x₀ then 1 else 0 := by
      push_cast
      field_simp
      ring
    rw [h2, ih]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
      push_cast
      ring
    · rw [add_zero]

 
theorem state_trap_of_eq (h0 : q₀ ≠ r)
    (hr : (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀) {ω : ℕ → E}
    (hω : ω 0 = x₀) (n : ℕ) :
    (trap r).state ha q₀ (n + 1) (samplePrefix (n + 1) ω) = r := by
  induction n with
  | zero =>
    refine Subtype.ext ?_
    rw [samplePrefix_succ, state_snoc, hω, hr]
    exact step_trap_of_ne h0 0 x₀
  | succ n ih =>
    refine Subtype.ext ?_
    rw [samplePrefix_succ, state_snoc, ih, step_trap_self]



theorem state_identity_ne (h0 : q₀ ≠ r)
    (hr : (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀)
    (hirr : Irrational ((r : EuclideanSpace ℝ E) x₀)) {ω : ℕ → E} (hω : ω 0 ≠ x₀) (n : ℕ) :
    (refresh (E := E) 1 zero_le_one le_rfl).state ha q₀ n (samplePrefix n ω) ≠ r := by
  have h1 : (a + 1) * (r : EuclideanSpace ℝ E) x₀ = a * (q₀ : EuclideanSpace ℝ E) x₀ + 1 := by
    have h2 : a + 1 ≠ 0 := by positivity
    rw [hr, step_refresh]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply,
      Nat.cast_zero, add_zero, ite_true]
    field_simp
    ring
  rcases n with _ | n
  · exact h0
  intro h
  have h2 := mul_state_identity ha q₀ (x₀ := x₀) (n + 1) ω
  rw [h] at h2
  push_cast at h2
  set N := ((range (n + 1)).filter fun i => ω i = x₀).card with hN
  have h3 : (n : ℝ) * (r : EuclideanSpace ℝ E) x₀ = N - 1 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h4 : N = 0 := by
      rw [hN, card_eq_zero, filter_eq_empty_iff]
      intro i hi
      obtain rfl : i = 0 := by simpa using hi
      exact hω
    rw [h4] at h3
    norm_num at h3
  · refine hirr ⟨((N : ℚ) - 1) / n, ?_⟩
    have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    rw [← h3]
    field_simp

 
theorem state_trap_of_ne (h0 : q₀ ≠ r)
    (hr : (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀)
    (hirr : Irrational ((r : EuclideanSpace ℝ E) x₀)) {ω : ℕ → E} (hω : ω 0 ≠ x₀) (n : ℕ) :
    (trap r).state ha q₀ n (samplePrefix n ω) =
      (refresh (E := E) 1 zero_le_one le_rfl).state ha q₀ n (samplePrefix n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Subtype.ext ?_
    rw [samplePrefix_succ, state_snoc, state_snoc, ih,
      step_trap_of_ne (state_identity_ne ha q₀ h0 hr hirr hω n)]

end Path

omit [DecidableEq E] in
 
theorem coord_lt_one [Nontrivial E] (p : openSimplex E) (x₀ : E) :
    (p : EuclideanSpace ℝ E) x₀ < 1 := by
  obtain ⟨y, hy⟩ := exists_ne x₀
  have h1 := add_le_sum (f := fun i => (p : EuclideanSpace ℝ E) i) (s := univ)
    (fun i _ => (p.2.1 i).le) (mem_univ x₀) (mem_univ y) hy.symm
  rw [p.2.2] at h1
  linarith [p.2.1 y]




theorem exists_start [Nontrivial E] (ha : 0 < a) (p : openSimplex E) (x₀ : E) :
    ∃ (q₀ r : openSimplex E) (t : ℝ), 0 < t ∧ q₀ ≠ r ∧
      (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀ ∧
      Irrational ((r : EuclideanSpace ℝ E) x₀) ∧
      ∀ x, (r : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x =
        t * ((if x = x₀ then 1 else 0) - (p : EuclideanSpace ℝ E) x) := by
  have hp1 := coord_lt_one p x₀
  set b := (p : EuclideanSpace ℝ E) x₀
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_irrational_btwn
    (show b + (1 - b) / (a + 1) < 1 by
      have h1 : (1 - b) / (a + 1) < 1 - b := div_lt_self (by linarith) (by linarith)
      linarith)
  have hb : 0 < 1 - b := by linarith
  set t := (ρ - b) / (1 - b) with ht
  have ht1 : 1 / (a + 1) < t := by
    rw [ht, lt_div_iff₀ hb, div_mul_eq_mul_div, one_mul]
    linarith
  have ht2 : t < 1 := by
    rw [ht, div_lt_one hb]
    linarith
  have ht0 : 0 < t := (div_pos one_pos ha1).trans ht1
  have ht3 : 1 < (a + 1) * t := by rwa [div_lt_iff₀' ha1] at ht1
  set s := ((a + 1) * t - 1) / a with hs
  have hs0 : 0 < s := div_pos (by linarith) ha
  have hs1 : s < t := by
    rw [hs, div_lt_iff₀ ha]
    nlinarith
  have hmem (w : ℝ) (h0 : 0 ≤ w) (h1 : w < 1) : WithLp.toLp 2 (fun x =>
      (p : EuclideanSpace ℝ E) x + w * ((if x = x₀ then 1 else 0) - (p : EuclideanSpace ℝ E) x)) ∈
        openSimplex E := by
    refine ⟨fun i => ?_, ?_⟩
    · have h2 := mul_pos (sub_pos.2 h1) (p.2.1 i)
      have h3 : 0 ≤ w * (if i = x₀ then (1 : ℝ) else 0) := by split_ifs <;> simp [h0]
      change 0 < (p : EuclideanSpace ℝ E) i + _
      linarith
    · change ∑ x, ((p : EuclideanSpace ℝ E) x + _) = 1
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, p.2.2]
      simp
  refine ⟨⟨_, hmem s hs0.le (hs1.trans ht2)⟩, ⟨_, hmem t ht0.le ht2⟩, t, ht0, fun h => ?_, ?_, ?_,
    fun x => ?_⟩
  · have h1 := congrFun (congrArg
      (fun q : openSimplex E => ((q : EuclideanSpace ℝ E) : E → ℝ)) h) x₀
    change b + s * ((if x₀ = x₀ then 1 else 0) - b) =
      b + t * ((if x₀ = x₀ then 1 else 0) - b) at h1
    rw [ite_eq_left rfl] at h1
    have h2 : (t - s) * (1 - b) = 0 := by linarith
    exact (mul_pos (sub_pos.2 hs1) hb).ne' h2
  · ext x
    rw [step_refresh]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply,
      Nat.cast_zero, add_zero]
    rw [hs]
    field_simp
    ring
  · change Irrational (b + t * ((if x₀ = x₀ then 1 else 0) - b))
    rw [ite_eq_left rfl, ht, div_mul_cancel₀ _ hb.ne', add_sub_cancel]
    exact hρ
  · change (p : EuclideanSpace ℝ E) x + _ - (p : EuclideanSpace ℝ E) x = _
    rw [add_sub_cancel_left]

section Sampling

 
noncomputable def contrastError (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (u : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∑ x, u x * ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) x -
    (p : EuclideanSpace ℝ E) x)

variable [MeasurableSpace E] [MeasurableSingletonClass E]

omit [DecidableEq E] in
 
theorem measureReal_first_draw (p : openSimplex E) (x₀ : E) :
    (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real {ω | ω 0 = x₀} =
      (p : EuclideanSpace ℝ E) x₀ := by
  have h1 := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) 0).measure_preimage
      (measurableSet_singleton x₀).nullMeasurableSet
  rw [vecLaw_singleton] at h1
  rw [measureReal_def]
  change ((Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
    ((fun ω : ℕ → E => ω 0) ⁻¹' {x₀})).toReal = _
  rw [h1, ENNReal.toReal_ofReal (p.2.1 x₀).le]

theorem integrable_contrastError_sq (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (u : E → ℝ) (n : ℕ) : Integrable (fun ω => contrastError S ha q₀ p u n ω ^ 2)
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) := by
  have h1 : Integrable (fun z : Fin n → E => (∑ x, u x * ((S.state ha q₀ n z :
      EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)) ^ 2)
        ((Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).map (samplePrefix n)) :=
    Integrable.of_finite
  exact h1.comp_measurable (measurable_samplePrefix n)

variable {r : openSimplex E} (ha : 0 < a) (q₀ p : openSimplex E) {x₀ : E} (u : E → ℝ)



theorem tendsto_second_moment_trap (h0 : q₀ ≠ r)
    (hr : (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀)
    (hu : ∑ x, u x * ((r : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) ≠ 0) :
    Tendsto (fun n : ℕ => n * ∫ ω, contrastError (trap r) ha q₀ p u n ω ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))) atTop atTop := by
  set c := ∑ x, u x * ((r : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)
  have hset : MeasurableSet {ω : ℕ → E | ω 0 = x₀} :=
    (measurableSet_singleton x₀).preimage (measurable_pi_apply 0)
  have h1 (n : ℕ) (hn : 1 ≤ n) : (p : EuclideanSpace ℝ E) x₀ * c ^ 2 ≤
      ∫ ω, contrastError (trap r) ha q₀ p u n ω ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) := by
    rw [← measureReal_first_draw p x₀, ← smul_eq_mul, ← integral_indicator_const _ hset]
    refine integral_mono ((integrable_const _).indicator hset)
      (integrable_contrastError_sq _ ha q₀ p u n) fun ω => ?_
    by_cases hω : ω 0 = x₀
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Set.indicator, Set.mem_ofPred_eq, hω, ite_true, contrastError]
      rw [state_trap_of_eq ha q₀ h0 hr hω k]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ite_false]
      exact sq_nonneg _
  have h2 : 0 < (p : EuclideanSpace ℝ E) x₀ * c ^ 2 :=
    mul_pos (p.2.1 x₀) (pow_two_pos_of_ne_zero hu)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const h2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mul_le_mul_of_nonneg_left (h1 n hn) n.cast_nonneg



theorem exists_eventually_le_trap [Nontrivial E] (h0 : q₀ ≠ r)
    (hr : (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀)
    (hirr : Irrational ((r : EuclideanSpace ℝ E) x₀)) :
    ∃ R η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      η ≤ (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * |contrastError (trap r) ha q₀ p u n ω| ≤ R} := by
  set P := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)
  have hlim := refresh_sampling_limit (c := 1) zero_le_one le_rfl ha (by norm_num) q₀ p u
  set ν := gaussianReal 0 (1 ^ 2 / (2 * 1 - 1) *
    Var[u; vecLaw (p : EuclideanSpace ℝ E)]).toNNReal
  obtain ⟨β, hβ1, hβ2⟩ := exists_between (coord_lt_one p x₀)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ENNReal.ofReal β < ν (Metric.ball (0 : ℝ) R) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) (s := fun R : ℕ => Metric.ball (0 : ℝ) R)
      fun i j hij => Metric.ball_subset_ball (by exact_mod_cast hij)
    rw [Metric.iUnion_ball_nat, measure_univ] at h1
    exact (h1.eventually_const_lt (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hβ2)).exists
  refine ⟨R, β - (p : EuclideanSpace ℝ E) x₀, sub_pos.2 hβ1, ?_⟩
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.tendsto
    (Metric.isOpen_ball (x := (0 : ℝ)) (ε := (R : ℝ)))
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h1
  filter_upwards [eventually_lt_of_lt_liminf (hR.trans_le h1)] with n hn
  rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable n) measurableSet_ball] at hn
  have h2 : (fun ω : ℕ → E => √n * ∑ x, u x *
      (((refresh (E := E) 1 zero_le_one le_rfl).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x)) ⁻¹' Metric.ball 0 R ⊆
      {ω | √n * |contrastError (trap r) ha q₀ p u n ω| ≤ R} ∪ {ω | ω 0 = x₀} := by
    intro ω hω
    by_cases h3 : ω 0 = x₀
    · exact Or.inr h3
    · left
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)] at hω
      rw [Set.mem_ofPred_eq, contrastError, state_trap_of_ne ha q₀ h0 hr hirr h3 n]
      exact hω.le
  have h3 := ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).1 hn.le).trans
    ((measureReal_mono h2 (measure_ne_top P _)).trans (measureReal_union_le _ _))
  rw [measureReal_first_draw p x₀] at h3
  linarith

 
theorem not_ae_tendsto_trap (hpr : p ≠ r) (h0 : q₀ ≠ r)
    (hr : (r : EuclideanSpace ℝ E) = (refresh 1 zero_le_one le_rfl).step a 0 q₀ x₀) :
    ¬∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => ((trap r).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop
        (𝓝 p) := by
  intro h
  have h1 : (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      {ω : ℕ → E | ω 0 = x₀} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro ω hω hlim
    have h2 : Tendsto (fun n => ((trap r).state ha q₀ (n + 1) (samplePrefix (n + 1) ω) :
        EuclideanSpace ℝ E)) atTop (𝓝 p) := (tendsto_add_atTop_iff_nat 1).2 hlim
    simp_rw [state_trap_of_eq ha q₀ h0 hr hω] at h2
    exact hpr (Subtype.ext (tendsto_nhds_unique h2 tendsto_const_nhds))
  have h2 := measureReal_first_draw p x₀
  rw [measureReal_def, h1, ENNReal.toReal_zero] at h2
  exact (p.2.1 x₀).ne h2










theorem exists_second_moment_without_escape (hu : ∃ x y, u x ≠ u y) :
    ∃ (S : PersistentSmoother E) (q₀ : openSimplex E), (∀ᶠ q in 𝓝 p, S.kernel q = 1) ∧
      Tendsto (fun n : ℕ => n * ∫ ω, contrastError S ha q₀ p u n ω ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))) atTop atTop ∧
      (∃ R η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
        η ≤ (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
          {ω | √n * |contrastError S ha q₀ p u n ω| ≤ R}) ∧
      ¬∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
        Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop
          (𝓝 p) := by
  set m := ∑ x, u x * (p : EuclideanSpace ℝ E) x
  obtain ⟨x, y, hxy⟩ := hu
  have : Nontrivial E := ⟨x, y, fun h => hxy (congrArg u h)⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, u x ≠ m := by
    by_contra hcon
    push Not at hcon
    exact hxy ((hcon x).trans (hcon y).symm)
  obtain ⟨q₀, r, t, ht, h0, hr, hirr, hrp⟩ := exists_start ha p x₀
  have h1 : ∑ x, u x * ((r : EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) =
      t * (u x₀ - m) := by
    have h2 (x : E) : u x * (t * ((if x = x₀ then 1 else 0) - (p : EuclideanSpace ℝ E) x)) =
        t * ((if x = x₀ then u x else 0) - u x * (p : EuclideanSpace ℝ E) x) := by
      split_ifs <;> ring
    simp_rw [hrp, h2]
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq' univ x₀ u, ite_eq_left (mem_univ x₀)]
  have h2 : t * (u x₀ - m) ≠ 0 := mul_ne_zero ht.ne' (sub_ne_zero.2 hx₀)
  have hpr : p ≠ r := by
    rintro rfl
    simp only [sub_self, mul_zero, sum_const_zero] at h1
    exact h2 h1.symm
  exact ⟨trap r, q₀, eventually_kernel_trap hpr,
    tendsto_second_moment_trap ha q₀ p u h0 hr (by rwa [h1]),
    exists_eventually_le_trap ha q₀ p u h0 hr hirr, not_ae_tendsto_trap ha q₀ p hpr h0 hr⟩

end Sampling

end CovarianceLoss.PrintedSteps
