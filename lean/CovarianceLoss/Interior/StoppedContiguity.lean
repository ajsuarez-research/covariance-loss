import CovarianceLoss.Interior.ExitBounds
import CovarianceLoss.Interior.InProbability
import CovarianceLoss.Interior.StartedLaw



















namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section Support

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
theorem stateVec_pos (ha : 0 < a) (h0 : ∀ y, 0 < (R.opinion 0 Fin.elim0).real {y}) (m : ℕ)
    (z : Fin m → E) (y : E) : 0 < R.stateVec m z y := by
  have h1 := R.monotone_mul_stateVec ha.le (joinedPath z fun _ => y) y (Nat.zero_le m)
  have h2 : samplePrefix 0 (joinedPath z fun _ => y) = Fin.elim0 := Subsingleton.elim _ _
  simp only [samplePrefix_joinedPath_self, Nat.cast_zero, add_zero, h2] at h1
  have h3 : 0 < a * R.stateVec 0 Fin.elim0 y := mul_pos ha (h0 y)
  have h4 : (0 : ℝ) < a + m := by positivity
  exact (mul_pos_iff_of_pos_left h4).1 (h3.trans_le h1)

variable [Fintype E] (P : Measure E) {p₀ r : ℝ} {m : ℕ} {z : Fin m → E}

 
theorem half_mass_le_stateVec (hP : ∀ y, p₀ ≤ massVec P y) (hr : r ≤ p₀ / 2)
    (h : ‖forecastError R P m z‖ ≤ r) (y : E) : massVec P y / 2 ≤ massVec (R.opinion m z) y := by
  have h1 := (PiLp.norm_apply_le (forecastError R P m z) y).trans h
  rw [forecastError, PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h1
  have h2 : R.stateVec m z y = massVec (R.opinion m z) y := rfl
  linarith [h1.1, hP y]

 
theorem chiSquare_opinion_le (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    (h : ‖forecastError R P m z‖ ≤ r) : chiSquare (R.opinion m z) P ≤ r ^ 2 / p₀ :=
  (chiSquare_le hp₀ hP).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) hp₀.le)

 
theorem chiSquare_external_le (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y) (hr : r ≤ p₀ / 2)
    (h : ‖forecastError R P m z‖ ≤ r) : chiSquare P (R.opinion m z) ≤ 2 * r ^ 2 / p₀ := by
  have h1 : ∀ y, p₀ / 2 ≤ massVec (R.opinion m z) y := fun y =>
    (div_le_div_of_nonneg_right (hP y) zero_le_two).trans (half_mass_le_stateVec R P hP hr h y)
  refine (chiSquare_le (half_pos hp₀) h1).trans ?_
  rw [norm_sub_rev, div_div_eq_mul_div, mul_comm]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) zero_le_two) hp₀.le

end Support

section Window

variable {E : Type u} [MeasurableSpace E] [Fintype E] {a : ℝ} (R : HarmonicRule E a)
  (P : Measure E)

 
noncomputable def forecastExit (n : ℕ) (M : ℝ) : (ℕ → E) → WithTop ℕ :=
  exitTime (fun m z => ‖forecastError R P m z‖) n (M / √n)



noncomputable def continuationRatio (n j : ℕ) (ω : ℕ → E) : ℝ :=
  likelihoodRatio R.opinion (fun m => Kernel.const (Fin m → E) P) n j ω

omit [Fintype E] in
theorem continuationRatio_eq (n j : ℕ) (ω : ℕ → E) : continuationRatio R P n j ω =
    ∏ i ∈ Ico n j, R.stateVec i (samplePrefix i ω) (ω i) / massVec P (ω i) :=
  rfl

theorem inv_stoppedProcess_continuationRatio (n N : ℕ) (M : ℝ) (ω : ℕ → E) :
    (stoppedProcess (continuationRatio R P n) (forecastExit R P n M) N ω)⁻¹ =
      stoppedProcess (likelihoodRatio (fun m => Kernel.const (Fin m → E) P) R.opinion n)
        (forecastExit R P n M) N ω :=
  inv_likelihoodRatio _ _

 
theorem one_add_div_pow_le_exp {c t : ℝ} (hc : 0 ≤ c) {n K : ℕ} (hn : 0 < n)
    (hK : (K : ℝ) ≤ t * n) : (1 + c / n) ^ K ≤ Real.exp (t * c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + c / n ≤ Real.exp (c / n) := by linarith [Real.add_one_le_exp (c / n)]
  refine (pow_le_pow_left₀ (by positivity) h1 K).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hn']
  nlinarith [mul_le_mul_of_nonneg_right hK hc]

variable [MeasurableSingletonClass E] [IsProbabilityMeasure P] {ν ρ : Measure (ℕ → E)}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {n K : ℕ} {p₀ M t b : ℝ}



theorem second_moment_external (hρ : DrawsFrom ρ (fun m => Kernel.const (Fin m → E) P) n)
    (hn : 0 < n) (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y) :
    ∫ ω, stoppedProcess (continuationRatio R P n) (forecastExit R P n M) (n + K) ω ^ 2 ∂ρ ≤
      (1 + M ^ 2 / p₀ / n) ^ K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (M / √n) ^ 2 / p₀ = M ^ 2 / p₀ / n := by
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
  have h2 := integral_sq_stoppedProcess_le (α := R.opinion) hρ
    (fun m _ z y => hp₀.trans_le (hP y)) (V := fun m z => ‖forecastError R P m z‖) (r := M / √n)
    (χ := M ^ 2 / p₀ / n) (by positivity)
    (fun m _ z hz => (chiSquare_opinion_le R P hp₀ hP hz).trans_eq h1) K
  exact h2



theorem second_moment_continuation (hν : DrawsFrom ν R.opinion n)
    (hq : ∀ m, n ≤ m → ∀ z y, 0 < massVec (R.opinion m z) y) (hn : 0 < n) (hp₀ : 0 < p₀)
    (hP : ∀ y, p₀ ≤ massVec P y) (hM : M / √n ≤ p₀ / 2) :
    ∫ ω, (stoppedProcess (continuationRatio R P n) (forecastExit R P n M) (n + K) ω)⁻¹ ^ 2 ∂ν ≤
      (1 + 2 * M ^ 2 / p₀ / n) ^ K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 2 * (M / √n) ^ 2 / p₀ = 2 * M ^ 2 / p₀ / n := by
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
  have h2 := integral_sq_stoppedProcess_le (α := fun m => Kernel.const (Fin m → E) P) hν hq
    (V := fun m z => ‖forecastError R P m z‖) (r := M / √n) (χ := 2 * M ^ 2 / p₀ / n)
    (by positivity) (fun m _ z hz => (chiSquare_external_le R P hp₀ hP hM hz).trans_eq h1) K
  simp only [inv_stoppedProcess_continuationRatio]
  exact h2



theorem continuation_le_external (hν : DrawsFrom ν R.opinion n)
    (hρ : DrawsFrom ρ (fun m => Kernel.const (Fin m → E) P) n)
    (h0 : ν.map (samplePrefix n) = ρ.map (samplePrefix n)) (hn : 0 < n) (hp₀ : 0 < p₀)
    (hP : ∀ y, p₀ ≤ massVec P y) (hK : (K : ℝ) ≤ t * n) {F : (Fin (n + K) → E) → ℝ}
    (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b) :
    ∫ ω, F (samplePrefix (n + K) ω) ∂ν ≤
      Real.exp (t * M ^ 2 / (2 * p₀)) * √(b * ∫ ω, F (samplePrefix (n + K) ω) ∂ρ) +
        b * ν.real {ω | forecastExit R P n M ω ≤ WithTop.some (n + K)} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (integral_le_sqrt_mul_sqrt_add_exit hν hρ h0 (fun m _ z y => hp₀.trans_le (hP y))
    (V := fun m z => ‖forecastError R P m z‖) (r := M / √n) (χ := M ^ 2 / p₀ / n) (by positivity)
    (fun m _ z hz => (chiSquare_opinion_le R P hp₀ hP hz).trans (le_of_eq ?_)) K hF0 hFb).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) le_rfl)
  · rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
  · refine (Real.sqrt_le_sqrt (one_add_div_pow_le_exp (by positivity) hn hK)).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp



theorem external_le_continuation (hν : DrawsFrom ν R.opinion n)
    (hρ : DrawsFrom ρ (fun m => Kernel.const (Fin m → E) P) n)
    (h0 : ν.map (samplePrefix n) = ρ.map (samplePrefix n))
    (hq : ∀ m, n ≤ m → ∀ z y, 0 < massVec (R.opinion m z) y) (hn : 0 < n) (hp₀ : 0 < p₀)
    (hP : ∀ y, p₀ ≤ massVec P y) (hM : M / √n ≤ p₀ / 2) (hK : (K : ℝ) ≤ t * n)
    {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b) :
    ∫ ω, F (samplePrefix (n + K) ω) ∂ρ ≤
      Real.exp (t * M ^ 2 / p₀) * √(b * ∫ ω, F (samplePrefix (n + K) ω) ∂ν) +
        b * ρ.real {ω | forecastExit R P n M ω ≤ WithTop.some (n + K)} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (integral_le_sqrt_mul_sqrt_add_exit hρ hν h0.symm hq
    (V := fun m z => ‖forecastError R P m z‖) (r := M / √n) (χ := 2 * M ^ 2 / p₀ / n)
    (by positivity) (fun m _ z hz => (chiSquare_external_le R P hp₀ hP hM hz).trans
      (le_of_eq ?_)) K hF0 hFb).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) le_rfl)
  · rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
  · refine (Real.sqrt_le_sqrt (one_add_div_pow_le_exp (by positivity) hn hK)).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp

end Window

section Conditional

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (P : Measure E)

 
noncomputable def externalMean (N : ℕ) (F : (Fin N → E) → ℝ) {n : ℕ} (x : Fin n → E) : ℝ :=
  ∫ y, F (samplePrefix N (joinedPath x y)) ∂(Measure.infinitePi fun _ : ℕ => P)

 
noncomputable def continuationMean (N : ℕ) (F : (Fin N → E) → ℝ) {n : ℕ} (x : Fin n → E) : ℝ :=
  ∫ y, F (samplePrefix N (joinedPath x y)) ∂(continuation (R.future n) x)

variable [Fintype E]

 
noncomputable def externalExit (M : ℝ) (N : ℕ) {n : ℕ} (x : Fin n → E) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => P).real
    {y | forecastExit R P n M (joinedPath x y) ≤ WithTop.some N}

 
noncomputable def continuationExit (M : ℝ) (N : ℕ) {n : ℕ} (x : Fin n → E) : ℝ :=
  (continuation (R.future n) x).real {y | forecastExit R P n M (joinedPath x y) ≤ WithTop.some N}

variable [MeasurableSingletonClass E] [IsProbabilityMeasure P] {n K : ℕ} {p₀ M t b : ℝ}

omit [IsProbabilityMeasure P] in
theorem measurableSet_forecastExit_le (N : ℕ) :
    MeasurableSet {ω : ℕ → E | forecastExit R P n M ω ≤ WithTop.some N} :=
  (prefixFiltration E).le _ _ (isStoppingTime_exitTime
    (fun m => measurable_of_countable fun z => ‖forecastError R P m z‖) n (M / √n) N)

omit [Fintype E] [MeasurableSingletonClass E] in
theorem started_sameStart (x : Fin n → E) (μ ν : Measure (ℕ → E)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    (startedLaw x μ).map (samplePrefix n) = (startedLaw x ν).map (samplePrefix n) := by
  rw [map_prefix_startedLaw, map_prefix_startedLaw]

theorem integral_startedLaw_prefix (x : Fin n → E) (μ : Measure (ℕ → E)) (N : ℕ)
    (F : (Fin N → E) → ℝ) :
    ∫ ω, F (samplePrefix N ω) ∂(startedLaw x μ) = ∫ y, F (samplePrefix N (joinedPath x y)) ∂μ :=
  integral_startedLaw x μ (g := fun ω => F (samplePrefix N ω))
    ((measurable_of_countable F).comp (measurable_samplePrefix N)).stronglyMeasurable

 
theorem real_startedLaw_prefix (x : Fin n → E) (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ]
    (S : Set (Fin n → E)) :
    (startedLaw x μ).real {ω | samplePrefix n ω ∈ S} = S.indicator (fun _ => (1 : ℝ)) x := by
  have hS : MeasurableSet {ω : ℕ → E | samplePrefix n ω ∈ S} :=
    measurable_samplePrefix n (Set.toFinite S).measurableSet
  rw [real_startedLaw x μ hS]
  simp only [Set.mem_ofPred_eq, samplePrefix_joinedPath_self]
  by_cases h : x ∈ S
  · simp [h]
  · simp [h]

variable [Nonempty E]



theorem continuationMean_le (hn : 0 < n) (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    (hK : (K : ℝ) ≤ t * n) {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b)
    (x : Fin n → E) :
    continuationMean R (n + K) F x ≤
      Real.exp (t * M ^ 2 / (2 * p₀)) * √(b * externalMean P (n + K) F x) +
        b * continuationExit R P M (n + K) x := by
  have h := continuation_le_external R P (M := M) (drawsFrom_started_continuation x R)
    (drawsFrom_started_external x P) (started_sameStart x _ _) hn hp₀ hP hK hF0 hFb
  rw [integral_startedLaw_prefix, integral_startedLaw_prefix,
    real_startedLaw _ _ (measurableSet_forecastExit_le R P _)] at h
  exact h



theorem externalMean_le (hq : ∀ m, n ≤ m → ∀ z y, 0 < massVec (R.opinion m z) y) (hn : 0 < n)
    (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y) (hM : M / √n ≤ p₀ / 2) (hK : (K : ℝ) ≤ t * n)
    {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b) (x : Fin n → E) :
    externalMean P (n + K) F x ≤
      Real.exp (t * M ^ 2 / p₀) * √(b * continuationMean R (n + K) F x) +
        b * externalExit R P M (n + K) x := by
  have h := external_le_continuation R P (M := M) (drawsFrom_started_continuation x R)
    (drawsFrom_started_external x P) (started_sameStart x _ _) hq hn hp₀ hP hM hK hF0 hFb
  rw [integral_startedLaw_prefix, integral_startedLaw_prefix,
    real_startedLaw _ _ (measurableSet_forecastExit_le R P _)] at h
  exact h

omit [IsProbabilityMeasure P] in


theorem continuationExit_le (ha : 0 ≤ a) (hn : 0 < n) (hM : 0 < M) (x : Fin n → E) :
    continuationExit R P M (n + K) x ≤
      {x : Fin n → E | M / 2 < √n * ‖forecastError R P n x‖}.indicator (fun _ => (1 : ℝ)) x +
        16 / M ^ 2 := by
  have h := exit_continuation_le R ha hn (drawsFrom_started_continuation x R) P hM K
  have h1 := real_startedLaw_prefix x (continuation (R.future n) x)
    {x : Fin n → E | M / 2 < √n * ‖forecastError R P n x‖}
  have h2 : continuationExit R P M (n + K) x = (startedLaw x (continuation (R.future n) x)).real
      {ω | forecastExit R P n M ω ≤ WithTop.some (n + K)} :=
    (real_startedLaw _ _ (measurableSet_forecastExit_le R P _)).symm
  rw [← h1, h2]
  exact h



theorem externalExit_le (ha : 0 ≤ a) (hn : 0 < n) (hM : 0 < M) (hK : (K : ℝ) ≤ t * n)
    (x : Fin n → E) :
    externalExit R P M (n + K) x ≤
      {x : Fin n → E | M * Real.exp (-(√(Fintype.card E) * t)) / 2 <
        √n * ‖forecastError R P n x‖}.indicator (fun _ => (1 : ℝ)) x +
          8 / (M * Real.exp (-(√(Fintype.card E) * t)) / 2) ^ 2 := by
  have h := exit_external_le R P ha hn (drawsFrom_started_external x P) hM hK
  have h1 := real_startedLaw_prefix x (Measure.infinitePi fun _ : ℕ => P)
    {x : Fin n → E | M * Real.exp (-(√(Fintype.card E) * t)) / 2 <
      √n * ‖forecastError R P n x‖}
  have h2 : externalExit R P M (n + K) x = (startedLaw x (Measure.infinitePi fun _ : ℕ => P)).real
      {ω | forecastExit R P n M ω ≤ WithTop.some (n + K)} :=
    (real_startedLaw _ _ (measurableSet_forecastExit_le R P _)).symm
  rw [← h1, h2]
  exact h

end Conditional

section Conclusion



theorem integral_le_of_forall_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S) {D b c B : ℝ}
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hU : Integrable U μ) (hV : AEStronglyMeasurable V μ)
    (hV0 : ∀ ω, 0 ≤ V ω) (hVB : ∀ ω, V ω ≤ B)
    (h : ∀ ω, U ω ≤ D * √(b * V ω) + b * (S.indicator (fun _ => (1 : ℝ)) ω + c)) :
    ∫ ω, U ω ∂μ ≤ D * √(b * ∫ ω, V ω ∂μ) + b * (μ.real S + c) := by
  have hm : AEStronglyMeasurable (fun ω => √(b * V ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hV.const_mul b)
  have hr : MemLp (fun ω => √(b * V ω)) 2 μ :=
    MemLp.of_bound hm (√(b * B)) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hVB ω) hb))
  have h1 : ∫ ω, √(b * V ω) ∂μ ≤ √(b * ∫ ω, V ω ∂μ) := by
    refine Real.le_sqrt_of_sq_le ((sq_integral_le_integral_sq hr).trans (le_of_eq ?_))
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => Real.sq_sqrt (mul_nonneg hb (hV0 ω)))
  have hi1 : Integrable (fun ω => D * √(b * V ω)) μ :=
    (hr.integrable one_le_two).const_mul D
  have hi2 : Integrable (S.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hS
  have hi3 : Integrable (fun ω => b * (S.indicator (fun _ => (1 : ℝ)) ω + c)) μ :=
    (hi2.add (integrable_const c)).const_mul b
  refine (integral_mono hU (hi1.add hi3) h).trans ?_
  have h2 : ∫ ω, (D * √(b * V ω) + b * (S.indicator (fun _ => (1 : ℝ)) ω + c)) ∂μ =
      D * ∫ ω, √(b * V ω) ∂μ + b * (μ.real S + c) := by
    rw [integral_add hi1 hi3, integral_const_mul, integral_const_mul,
      integral_add hi2 (integrable_const c), integral_indicator_const _ hS, integral_const,
      probReal_univ, one_smul, smul_eq_mul, mul_one]
  exact h2.trans_le (add_le_add (mul_le_mul_of_nonneg_left h1 hD) le_rfl)

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] [Nonempty E]
  {a : ℝ} {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P] {n K : ℕ} {b : ℝ}

omit [Fintype E] [MeasurableSingletonClass E] [Nonempty E] in
theorem externalMean_mem {N : ℕ} {F : (Fin N → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b)
    (x : Fin n → E) : 0 ≤ externalMean P N F x ∧ externalMean P N F x ≤ b := by
  refine ⟨integral_nonneg fun y => hF0 _, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := Measure.infinitePi fun _ : ℕ => P)
    (f := fun y => F (samplePrefix N (joinedPath x y))) (C := b) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hF0 _)]
      exact hFb _)
  rw [probReal_univ, mul_one] at h
  exact (Real.le_norm_self _).trans h

omit [Fintype E] [MeasurableSingletonClass E] [Nonempty E] in
theorem continuationMean_mem {N : ℕ} {F : (Fin N → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFb : ∀ z, F z ≤ b) (x : Fin n → E) :
    0 ≤ continuationMean R N F x ∧ continuationMean R N F x ≤ b := by
  refine ⟨integral_nonneg fun y => hF0 _, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := continuation (R.future n) x)
    (f := fun y => F (samplePrefix N (joinedPath x y))) (C := b) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hF0 _)]
      exact hFb _)
  rw [probReal_univ, mul_one] at h
  exact (Real.le_norm_self _).trans h

omit [Nonempty E] in
 
theorem integral_externalMean (F : (Fin (n + K) → E) → ℝ) :
    ∫ ω, externalMean P (n + K) F (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ ω, F (samplePrefix (n + K) ω) ∂(Measure.infinitePi fun _ : ℕ => P) := by
  obtain ⟨C, hC⟩ := exists_abs_bound F
  exact integral_integral_started P K F (measurable_of_countable F).stronglyMeasurable hC

 
theorem integral_continuationMean_le (ha : 0 ≤ a) (hn : 0 < n) {p₀ M t : ℝ} (hp₀ : 0 < p₀)
    (hP : ∀ y, p₀ ≤ massVec P y) (hM : 0 < M) (hK : (K : ℝ) ≤ t * n) {F : (Fin (n + K) → E) → ℝ}
    (hF0 : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b) (hb : 0 ≤ b) :
    ∫ ω, continuationMean R (n + K) F (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      Real.exp (t * M ^ 2 / (2 * p₀)) *
        √(b * ∫ ω, F (samplePrefix (n + K) ω) ∂(Measure.infinitePi fun _ : ℕ => P)) +
      b * ((Measure.infinitePi fun _ : ℕ => P).real
        {ω | M / 2 < √n * ‖forecastError R P n (samplePrefix n ω)‖} + 16 / M ^ 2) := by
  rw [← integral_externalMean F]
  refine integral_le_of_forall_le
    (S := {ω : ℕ → E | M / 2 < √n * ‖forecastError R P n (samplePrefix n ω)‖})
    (measurable_samplePrefix n
      (Set.toFinite {x : Fin n → E | M / 2 < √n * ‖forecastError R P n x‖}).measurableSet)
    (Real.exp_pos _).le hb (integrable_samplePrefix fun x => continuationMean R (n + K) F x)
    (integrable_samplePrefix fun x => externalMean P (n + K) F x).aestronglyMeasurable
    (fun ω => (externalMean_mem hF0 hFb _).1) (fun ω => (externalMean_mem hF0 hFb _).2) fun ω => ?_
  exact (continuationMean_le R P hn hp₀ hP hK hF0 hFb (samplePrefix n ω)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (continuationExit_le R P ha hn hM (samplePrefix n ω)) hb))

 
theorem integral_external_le (ha : 0 ≤ a)
    (hq : ∀ m, n ≤ m → ∀ z y, 0 < massVec (R.opinion m z) y) (hn : 0 < n) {p₀ M t : ℝ}
    (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y) (hM : 0 < M) (hMn : M / √n ≤ p₀ / 2)
    (hK : (K : ℝ) ≤ t * n) {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFb : ∀ z, F z ≤ b) (hb : 0 ≤ b) :
    ∫ ω, F (samplePrefix (n + K) ω) ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      Real.exp (t * M ^ 2 / p₀) * √(b * ∫ ω, continuationMean R (n + K) F (samplePrefix n ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) +
      b * ((Measure.infinitePi fun _ : ℕ => P).real
        {ω | M * Real.exp (-(√(Fintype.card E) * t)) / 2 <
          √n * ‖forecastError R P n (samplePrefix n ω)‖} +
            8 / (M * Real.exp (-(√(Fintype.card E) * t)) / 2) ^ 2) := by
  rw [← integral_externalMean F]
  refine integral_le_of_forall_le
    (S := {ω : ℕ → E | M * Real.exp (-(√(Fintype.card E) * t)) / 2 <
      √n * ‖forecastError R P n (samplePrefix n ω)‖})
    (measurable_samplePrefix n
      (Set.toFinite {x : Fin n → E | M * Real.exp (-(√(Fintype.card E) * t)) / 2 <
        √n * ‖forecastError R P n x‖}).measurableSet)
    (Real.exp_pos _).le hb (integrable_samplePrefix fun x => externalMean P (n + K) F x)
    (integrable_samplePrefix fun x => continuationMean R (n + K) F x).aestronglyMeasurable
    (fun ω => (continuationMean_mem hF0 hFb _).1) (fun ω => (continuationMean_mem hF0 hFb _).2)
    fun ω => ?_
  exact (externalMean_le R P hq hn hp₀ hP hMn hK hF0 hFb (samplePrefix n ω)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (externalExit_le R P ha hn hM hK (samplePrefix n ω)) hb))

omit [MeasurableSingletonClass E] [Nonempty E] in
 
theorem exists_radius (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    {δ : ℝ} (hδ : 0 < δ) : ∃ M₁ : ℝ, 0 < M₁ ∧ 8 / M₁ ^ 2 ≤ δ ∧ ∀ᶠ n : ℕ in atTop,
      (Measure.infinitePi fun _ : ℕ => P).real
        {ω | M₁ < √n * ‖forecastError R P n (samplePrefix n ω)‖} ≤ δ := by
  obtain ⟨M₀, hM₀, hM⟩ := ht.exists_nonneg hδ
  have h1 : 0 < √(8 / δ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨M₀ + √(8 / δ), by linarith, ?_, hM.mono fun n hn =>
    (measureReal_mono fun ω hω => ?_).trans hn⟩
  · have h2 : 8 / δ ≤ (M₀ + √(8 / δ)) ^ 2 := by
      have h3 := Real.sq_sqrt (show 0 ≤ 8 / δ by positivity)
      nlinarith [mul_nonneg hM₀ h1.le, sq_nonneg M₀]
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at h2
    linarith
  · have h2 : M₀ + √(8 / δ) < √n * ‖forecastError R P n (samplePrefix n ω)‖ := hω
    rw [Set.mem_ofPred_eq, abs_of_nonneg (by positivity)]
    exact (by linarith : M₀ < √n * ‖forecastError R P n (samplePrefix n ω)‖)





theorem mutual_contiguity_of_stoppedRatio (ha : 0 < a)
    (h0 : ∀ y, 0 < (R.opinion 0 Fin.elim0).real {y}) (hP : ∀ y, 0 < P.real {y}) {κ : ℝ}
    (hκ : 1 < κ) (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    {F : ∀ n : ℕ, (Fin ⌊κ * n⌋₊ → E) → ℝ} (hF0 : ∀ n z, 0 ≤ F n z) (hFb : ∀ n z, F n z ≤ b) :
    ConvergesInProbability P (fun n x => continuationMean R ⌊κ * n⌋₊ (F n) x) 0 ↔
      Tendsto (fun n : ℕ => ∫ ω, F n (samplePrefix ⌊κ * n⌋₊ ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have hb : 0 ≤ b := (hF0 0 fun _ => Classical.arbitrary E).trans (hFb 0 _)
  obtain ⟨y₀, hy₀⟩ := Finite.exists_min fun y => massVec P y
  have hp₀ : 0 < massVec P y₀ := hP y₀
  set p₀ := massVec P y₀ with hp₀def
  set t := κ - 1 with htdef
  have hN (n : ℕ) : ∃ K : ℕ, ⌊κ * n⌋₊ = n + K ∧ (K : ℝ) ≤ t * n := by
    have h1 : n ≤ ⌊κ * n⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) hκ.le)
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le h1
    refine ⟨K, hK, ?_⟩
    have h2 : ((⌊κ * n⌋₊ : ℕ) : ℝ) ≤ κ * n := Nat.floor_le (by positivity)
    rw [hK] at h2
    push_cast at h2
    rw [htdef]
    linarith
  have hiff : ConvergesInProbability P (fun n x => continuationMean R ⌊κ * n⌋₊ (F n) x) 0 ↔
      Tendsto (fun n : ℕ => ∫ ω, continuationMean R ⌊κ * n⌋₊ (F n) (samplePrefix n ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
    rw [convergesInProbability_iff]
    exact tendstoInMeasure_zero_iff_integral (C := b)
      (fun n => (integrable_samplePrefix fun x : Fin n → E =>
        continuationMean R ⌊κ * n⌋₊ (F n) x).aestronglyMeasurable)
      (fun n ω => (continuationMean_mem (hF0 n) (hFb n) _).1)
      fun n ω => (continuationMean_mem (hF0 n) (hFb n) _).2
  have hsmall (M : ℝ) : ∀ᶠ n : ℕ in atTop, M / √n ≤ p₀ / 2 := by
    have h1 : Tendsto (fun n : ℕ => M / √n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact h1.eventually_le_const (by positivity)
  have hδ {ε : ℝ} (hε : 0 < ε) : 0 < ε / (2 * (b + 1)) ∧
      ∀ u v : ℝ, u ≤ ε / (2 * (b + 1)) → v ≤ ε / (2 * (b + 1)) → b * (u + v) ≤ ε := by
    refine ⟨by positivity, fun u v hu hv => ?_⟩
    have h1 : b * (u + v) ≤ b * (ε / (b + 1)) := by
      refine mul_le_mul_of_nonneg_left ((add_le_add hu hv).trans (le_of_eq ?_)) hb
      field_simp
      ring
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [hiff]
  constructor
  · refine fun h => tendsto_zero_of_le_mul_sqrt_add
      (fun n => integral_nonneg fun ω => hF0 n _) (fun ε hε => ?_) h
    obtain ⟨hδ0, hδ1⟩ := hδ hε
    obtain ⟨M₁, hM₁, h8, hev⟩ := exists_radius (R := R) ht hδ0
    set M := 2 * M₁ * Real.exp (√(Fintype.card E) * t) with hMdef
    have hM : 0 < M := by positivity
    have hM' : M * Real.exp (-(√(Fintype.card E) * t)) / 2 = M₁ := by
      rw [hMdef, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    refine ⟨Real.exp (t * M ^ 2 / p₀) * √b, ?_⟩
    filter_upwards [hev, hsmall M, eventually_gt_atTop 0] with n h1 h2 h3
    obtain ⟨K, hK, hKt⟩ := hN n
    have h5 : ∀ (N : ℕ), N = n + K → ∀ F : (Fin N → E) → ℝ, (∀ z, 0 ≤ F z) → (∀ z, F z ≤ b) →
        ∫ ω, F (samplePrefix N ω) ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          Real.exp (t * M ^ 2 / p₀) * √b * √(∫ ω, continuationMean R N F (samplePrefix n ω)
            ∂(Measure.infinitePi fun _ : ℕ => P)) + ε := by
      rintro N rfl F hF0 hFb
      have h6 := integral_external_le (R := R) ha.le (fun m _ z y => stateVec_pos R ha h0 m z y) h3
        hp₀ hy₀ hM h2 hKt hF0 hFb hb
      rw [hM', Real.sqrt_mul hb, ← mul_assoc] at h6
      exact h6.trans (add_le_add le_rfl (hδ1 _ _ h1 h8))
    exact h5 _ hK (F n) (hF0 n) (hFb n)
  · refine fun h => tendsto_zero_of_le_mul_sqrt_add
      (fun n => integral_nonneg fun ω => (continuationMean_mem (hF0 n) (hFb n) _).1)
      (fun ε hε => ?_) h
    obtain ⟨hδ0, hδ1⟩ := hδ hε
    obtain ⟨M₁, hM₁, h8, hev⟩ := exists_radius (R := R) ht hδ0
    have hM : 0 < 2 * M₁ := by positivity
    have hM' : 2 * M₁ / 2 = M₁ := by ring
    have h16 : 16 / (2 * M₁) ^ 2 ≤ ε / (2 * (b + 1)) := by
      refine le_trans ?_ h8
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg M₁]
    refine ⟨Real.exp (t * (2 * M₁) ^ 2 / (2 * p₀)) * √b, ?_⟩
    filter_upwards [hev, eventually_gt_atTop 0] with n h1 h3
    obtain ⟨K, hK, hKt⟩ := hN n
    have h5 : ∀ (N : ℕ), N = n + K → ∀ F : (Fin N → E) → ℝ, (∀ z, 0 ≤ F z) → (∀ z, F z ≤ b) →
        ∫ ω, continuationMean R N F (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          Real.exp (t * (2 * M₁) ^ 2 / (2 * p₀)) * √b *
            √(∫ ω, F (samplePrefix N ω) ∂(Measure.infinitePi fun _ : ℕ => P)) + ε := by
      rintro N rfl F hF0 hFb
      have h6 := integral_continuationMean_le (R := R) ha.le h3 hp₀ hy₀ hM hKt hF0 hFb hb
      rw [hM', Real.sqrt_mul hb, ← mul_assoc] at h6
      exact h6.trans (add_le_add le_rfl (hδ1 _ _ h1 h16))
    exact h5 _ hK (F n) (hF0 n) (hFb n)

end Conclusion

end CovarianceLoss.Interior
