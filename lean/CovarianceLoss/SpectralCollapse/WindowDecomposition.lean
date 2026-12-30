import Mathlib.Probability.Process.HittingTime
import CovarianceLoss.SpectralCollapse.GainRecursion


















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset Filter CovarianceLoss.GaussianInterval
open scoped Topology

universe u

section Unroll

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (A : H →L[ℝ] H) {k n : ℕ}

 
theorem eq_windowProd_add_sum {θ w : ℕ → H} (hkn : k ≤ n)
    (h : ∀ i, k ≤ i → i < n → θ (i + 1) = θ i - ((i : ℝ) + 1)⁻¹ • A (θ i) + w i) :
    θ n = windowProd A k n (θ k) + ∑ i ∈ Ico k n, windowProd A (i + 1) n (w i) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have ih' := ih fun i h1 h2 => h i h1 (h2.trans n.lt_succ_self)
    have h1 (v : H) : (1 - ((n : ℝ) + 1)⁻¹ • A) v = v - ((n : ℝ) + 1)⁻¹ • A v := by
      simp
    have h2 : θ n - ((n : ℝ) + 1)⁻¹ • A (θ n) = windowProd A k (n + 1) (θ k) +
        ∑ i ∈ Ico k n, windowProd A (i + 1) (n + 1) (w i) := by
      rw [← h1, windowProd_succ A hkn, mul_apply_eq_comp]
      nth_rw 1 [ih']
      rw [map_add, map_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [windowProd_succ A (Nat.succ_le_of_lt (mem_Ico.1 hi).2), mul_apply_eq_comp]
    rw [h n hkn n.lt_succ_self, h2, sum_Ico_succ_top hkn, windowProd_self,
      one_apply_eq_self, add_assoc]

end Unroll

namespace GainRecursion

variable {E : Type u} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (R : GainRecursion P H) (A : H →L[ℝ] H) {k n : ℕ} {M : ℝ}

 
noncomputable def pastTerm (k n : ℕ) (ω : ℕ → E) : H := √n • windowProd A k n (R.path k ω)

 
noncomputable def freshTerm (k n : ℕ) (ω : ℕ → E) : H :=
  √n • ∑ i ∈ Ico k n, ((i : ℝ) + 1)⁻¹ • windowProd A (i + 1) n (A (R.noise (ω i)))

 
noncomputable def driftTerm (k n : ℕ) (ω : ℕ → E) : H :=
  √n • ∑ i ∈ Ico k n,
    ((i : ℝ) + 1)⁻¹ • windowProd A (i + 1) n ((A - R.gainAt i ω) (R.path i ω))

 
noncomputable def gainTerm (k n : ℕ) (ω : ℕ → E) : H :=
  √n • ∑ i ∈ Ico k n,
    ((i : ℝ) + 1)⁻¹ • windowProd A (i + 1) n ((R.gainAt i ω - A) (R.noise (ω i)))

 
theorem sqrt_smul_path_eq (hkn : k ≤ n) (ω : ℕ → E) :
    √n • R.path n ω = R.pastTerm A k n ω + R.freshTerm A k n ω + R.driftTerm A k n ω +
      R.gainTerm A k n ω := by
  have h1 := eq_windowProd_add_sum A (θ := fun i => R.path i ω)
    (w := fun i => ((i : ℝ) + 1)⁻¹ • (A (R.noise (ω i)) + (A - R.gainAt i ω) (R.path i ω) +
      (R.gainAt i ω - A) (R.noise (ω i)))) hkn fun i _ _ => by
        rw [R.path_succ]
        simp only [map_sub, sub_apply, smul_add, smul_sub]
        abel
  rw [h1, pastTerm, freshTerm, driftTerm, gainTerm, ← smul_add, ← smul_add, ← smul_add]
  congr 1
  rw [add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_add, map_add, smul_add, smul_add, add_assoc]

 
noncomputable def exitTime (k n : ℕ) (M : ℝ) (ω : ℕ → E) : WithTop ℕ :=
  Function.hittingAfter (fun i => √n * ‖R.path i ω‖) (Set.Ioi M) k

theorem lt_exitTime_iff {i : ℕ} (ω : ℕ → E) :
    (i : WithTop ℕ) < R.exitTime k n M ω ↔ ∀ l, k ≤ l → l ≤ i → √n * ‖R.path l ω‖ ≤ M := by
  have h := Function.hittingAfter_le_iff (f := fun i => √n * ‖R.path i ω‖) (A := Set.Ioi M)
    (t₀ := k) (t := i)
  rw [← not_le]
  refine (not_congr h).trans ?_
  simp only [Set.mem_Icc, Set.mem_Ioi, not_exists, not_and, not_lt, and_imp]

theorem le_exitTime_iff (ω : ℕ → E) :
    (n : WithTop ℕ) ≤ R.exitTime k n M ω ↔ ∀ l, k ≤ l → l < n → √n * ‖R.path l ω‖ ≤ M := by
  have h := Function.hittingAfter_lt_iff (f := fun i => √n * ‖R.path i ω‖) (A := Set.Ioi M)
    (t₀ := k) (t := n)
  rw [← not_lt]
  refine (not_congr h).trans ?_
  simp only [Set.mem_Ico, Set.mem_Ioi, not_exists, not_and, not_lt, and_imp]

variable {A} {D ε : ℝ}



theorem norm_driftTerm_le (hk : 0 < k) (hkn : k ≤ n) (hε : 0 ≤ ε)
    (hD : ∀ i, k ≤ i → i < n → ‖windowProd A (i + 1) n‖ ≤ D)
    (hgap : ∀ i, k ≤ i → i < n → ∀ x : Fin i → E, √n * ‖R.state i x‖ ≤ M → ‖R.gain i x - A‖ ≤ ε)
    {ω : ℕ → E} (hω : (n : WithTop ℕ) ≤ R.exitTime k n M ω) :
    ‖R.driftTerm A k n ω‖ ≤ D * M * ε * Real.log ((n : ℝ) / k) := by
  rw [le_exitTime_iff] at hω
  rcases hkn.eq_or_lt with rfl | hlt
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [driftTerm, div_self hk']
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD k le_rfl hlt)
  have hM0 : 0 ≤ M :=
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans (hω k le_rfl hlt)
  rw [driftTerm, smul_sum]
  calc ‖∑ i ∈ Ico k n, √n • ((i : ℝ) + 1)⁻¹ •
        windowProd A (i + 1) n ((A - R.gainAt i ω) (R.path i ω))‖
      ≤ ∑ i ∈ Ico k n, ((i : ℝ) + 1)⁻¹ * (D * M * ε) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        obtain ⟨hki, hin⟩ := mem_Ico.1 hi
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (by positivity)]
        have h1 : ‖(A - R.gainAt i ω) (R.path i ω)‖ ≤ ε * ‖R.path i ω‖ := by
          refine ((A - R.gainAt i ω).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_sub_rev]
          exact hgap i hki hin _ (hω i hki hin)
        have h2 : ‖windowProd A (i + 1) n ((A - R.gainAt i ω) (R.path i ω))‖ ≤
            D * (ε * ‖R.path i ω‖) :=
          ((windowProd A (i + 1) n).le_opNorm _).trans
            (mul_le_mul (hD i hki hin) h1 (norm_nonneg _) hD0)
        calc √n * (((i : ℝ) + 1)⁻¹ * ‖windowProd A (i + 1) n ((A - R.gainAt i ω) (R.path i ω))‖)
            ≤ √n * (((i : ℝ) + 1)⁻¹ * (D * (ε * ‖R.path i ω‖))) := by gcongr
          _ = ((i : ℝ) + 1)⁻¹ * (D * ε * (√n * ‖R.path i ω‖)) := by ring
          _ ≤ ((i : ℝ) + 1)⁻¹ * (D * ε * M) := by
              gcongr
              exact hω i hki hin
          _ = _ := by ring
    _ = D * M * ε * ∑ i ∈ Ico k n, ((i : ℝ) + 1)⁻¹ := by rw [← sum_mul, mul_comm]
    _ ≤ D * M * ε * Real.log ((n : ℝ) / k) :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_le_log hk hkn) (by positivity)

variable (A)

 
noncomputable def stoppedStep (k n : ℕ) (M : ℝ) (i : ℕ) (x : Fin i → E) (y : E) : H :=
  open Classical in
  if k ≤ i ∧ i < n ∧
      ∀ l (hl : l ≤ i), k ≤ l → √n * ‖R.state l fun j => x (Fin.castLE hl j)‖ ≤ M then
    (√n * ((i : ℝ) + 1)⁻¹) • windowProd A (i + 1) n ((R.gain i x - A) (R.noise y))
  else 0



noncomputable def stoppedGainTerm (k n : ℕ) (M : ℝ) (ω : ℕ → E) : H :=
  open Classical in
  √n • ∑ i ∈ Ico k n, if (i : WithTop ℕ) < R.exitTime k n M ω then
    ((i : ℝ) + 1)⁻¹ • windowProd A (i + 1) n ((R.gainAt i ω - A) (R.noise (ω i))) else 0

 
theorem stoppedGainTerm_eq {ω : ℕ → E} (hω : (n : WithTop ℕ) ≤ R.exitTime k n M ω) :
    R.stoppedGainTerm A k n M ω = R.gainTerm A k n ω := by
  rw [stoppedGainTerm, gainTerm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  exact ite_eq_left (lt_of_lt_of_le (by exact_mod_cast (mem_Ico.1 hi).2) hω)

section Finite

variable [Fintype E] [MeasurableSingletonClass E]

 
theorem isStoppingTime_exitTime (k n : ℕ) (M : ℝ) :
    IsStoppingTime (prefixFiltration E) (R.exitTime k n M) := by
  refine Adapted.isStoppingTime_hittingAfter (u := fun i ω => √n * ‖R.path i ω‖)
    (fun i => ?_) measurableSet_Ioi
  have h : Measurable fun x : Fin i → E => √(n : ℝ) * ‖R.state i x‖ := measurable_of_countable _
  exact h.comp (comap_measurable (samplePrefix i))

variable [IsProbabilityMeasure P] [CompleteSpace H]

theorem nextMean_stoppedStep (k n : ℕ) (M : ℝ) (i : ℕ) (x : Fin i → E) :
    nextMean P (R.stoppedStep A k n M) i x = 0 := by
  unfold nextMean stoppedStep
  split_ifs
  · have h1 := ((windowProd A (i + 1) n).comp (R.gain i x - A)).integral_comp_comm
      (μ := P) (φ := R.noise) Integrable.of_finite
    rw [integral_smul]
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, R.integral_noise, map_zero, map_zero, smul_zero]
  · rw [integral_zero]

theorem centredSum_stoppedStep (k n : ℕ) (M : ℝ) (ω : ℕ → E) :
    centredSum P (R.stoppedStep A k n M) n ω = R.stoppedGainTerm A k n M ω := by
  classical
  have h1 : (range n).filter (fun i => k ≤ i) = Ico k n := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    exact and_comm
  rw [centredSum, stoppedGainTerm, ← h1, sum_filter, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [R.nextMean_stoppedStep, sub_zero, stoppedStep]
  by_cases hki : k ≤ i
  · rw [ite_eq_left hki]
    by_cases hcase : (i : WithTop ℕ) < R.exitTime k n M ω
    · rw [ite_eq_left hcase, ite_eq_left, smul_smul]
      · rfl
      · exact ⟨hki, mem_range.1 hi, fun l hl hkl => (R.lt_exitTime_iff ω).1 hcase l hkl hl⟩
    · rw [ite_eq_right hcase, ite_eq_right, smul_zero]
      rintro ⟨-, -, h2⟩
      exact hcase ((R.lt_exitTime_iff ω).2 fun l hkl hl => h2 l hl hkl)
  · rw [ite_eq_right hki, ite_eq_right fun h => hki h.1, smul_zero]

variable {A}

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] [CompleteSpace H] in
theorem norm_stoppedStep_le [Nonempty E] (hε : 0 ≤ ε) (hD0 : 0 ≤ D)
    (hD : ∀ i, k ≤ i → i < n → ‖windowProd A (i + 1) n‖ ≤ D)
    (hgap : ∀ i, k ≤ i → i < n → ∀ x : Fin i → E, √n * ‖R.state i x‖ ≤ M → ‖R.gain i x - A‖ ≤ ε)
    (i : ℕ) (x : Fin i → E) (y : E) :
    ‖R.stoppedStep A k n M i x y‖ ≤
      if k ≤ i then ((i : ℝ) + 1)⁻¹ * (√n * (D * ε * R.noiseBound)) else 0 := by
  have hZ := R.noiseBound_nonneg
  unfold stoppedStep
  split_ifs with h1 h2 h2
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖(R.gain i x - A) (R.noise y)‖ ≤ ε * R.noiseBound :=
      ((R.gain i x - A).le_opNorm _).trans
        (mul_le_mul (hgap i h1.1 h1.2.1 x (h1.2.2 i le_rfl h1.1)) (R.norm_noise_le y)
          (norm_nonneg _) hε)
    have h4 : ‖windowProd A (i + 1) n ((R.gain i x - A) (R.noise y))‖ ≤ D * (ε * R.noiseBound) :=
      ((windowProd A (i + 1) n).le_opNorm _).trans
        (mul_le_mul (hD i h1.1 h1.2.1) h3 (norm_nonneg _) hD0)
    calc √n * ((i : ℝ) + 1)⁻¹ * ‖windowProd A (i + 1) n ((R.gain i x - A) (R.noise y))‖
        ≤ √n * ((i : ℝ) + 1)⁻¹ * (D * (ε * R.noiseBound)) := by gcongr
      _ = _ := by ring
  · exact absurd h1.1 h2
  · rw [norm_zero]
    positivity
  · rw [norm_zero]

theorem memLp_stoppedGainTerm (hε : 0 ≤ ε) (hD0 : 0 ≤ D)
    (hD : ∀ i, k ≤ i → i < n → ‖windowProd A (i + 1) n‖ ≤ D)
    (hgap : ∀ i, k ≤ i → i < n → ∀ x : Fin i → E, √n * ‖R.state i x‖ ≤ M →
      ‖R.gain i x - A‖ ≤ ε) :
    MemLp (R.stoppedGainTerm A k n M) 2 (Measure.infinitePi fun _ : ℕ => P) := by
  have : Nonempty E := P.nonempty_of_neZero
  have hZ := R.noiseBound_nonneg
  have hB : 0 ≤ √n * (D * ε * R.noiseBound) := by positivity
  have h := boundedMartingale_centredSum (P := P) (g := R.stoppedStep A k n M)
    (C := √n * (D * ε * R.noiseBound)) (fun i => StronglyMeasurable.of_discrete) fun i x y => by
      refine (R.norm_stoppedStep_le hε hD0 hD hgap i x y).trans ?_
      split_ifs
      · exact mul_le_of_le_one_left hB
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      · exact hB
  have h1 := h.memLp n 2
  rwa [show centredSum P (R.stoppedStep A k n M) n = R.stoppedGainTerm A k n M from
    funext fun ω => R.centredSum_stoppedStep A k n M ω] at h1



theorem integral_sq_stoppedGainTerm_le (hk : 0 < k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hD0 : 0 ≤ D)
    (hD : ∀ i, k ≤ i → i < n → ‖windowProd A (i + 1) n‖ ≤ D)
    (hgap : ∀ i, k ≤ i → i < n → ∀ x : Fin i → E, √n * ‖R.state i x‖ ≤ M →
      ‖R.gain i x - A‖ ≤ ε) :
    ∫ ω, ‖R.stoppedGainTerm A k n M ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      (n : ℝ) / k * (D * ε * R.noiseBound) ^ 2 := by
  have : Nonempty E := P.nonempty_of_neZero
  have hZ := R.noiseBound_nonneg
  have hB : 0 ≤ √n * (D * ε * R.noiseBound) := by positivity
  have h := integral_sq_centredSum_le (P := P) (g := R.stoppedStep A k n M)
    (c := fun i => if k ≤ i then ((i : ℝ) + 1)⁻¹ * (√n * (D * ε * R.noiseBound)) else 0)
    (C := √n * (D * ε * R.noiseBound)) (fun i => StronglyMeasurable.of_discrete)
    (fun i => by
      split_ifs
      · exact mul_le_of_le_one_left hB
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      · exact hB) (R.norm_stoppedStep_le hε hD0 hD hgap) n
  simp only [R.centredSum_stoppedStep] at h
  refine h.trans ?_
  rw [sum_range_eq_sum_Ico hkn fun i hi => by simp [not_le.2 hi]]
  have h1 := sum_gain_sq_le (a := 0) (by simpa using hk) hkn
  simp only [zero_add] at h1
  calc ∑ i ∈ Ico k n,
        (if k ≤ i then ((i : ℝ) + 1)⁻¹ * (√n * (D * ε * R.noiseBound)) else 0) ^ 2
      = n * (D * ε * R.noiseBound) ^ 2 * ∑ i ∈ Ico k n, (((i : ℝ) + 1)⁻¹) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_left (mem_Ico.1 hi).1, mul_pow, mul_pow (√(n : ℝ)),
          Real.sq_sqrt n.cast_nonneg]
        ring
    _ ≤ n * (D * ε * R.noiseBound) ^ 2 * (k : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

variable {L : ℝ}



theorem eventually_measureReal_exitTime_lt_le (hL : 1 ≤ L) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ᶠ n : ℕ in atTop, (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖R.path n ω‖ ≤ r ∧ R.exitTime ⌊(n : ℝ) / L⌋₊ n M ω < n} ≤ δ := by
  obtain ⟨M₀, hM₀⟩ := R.backward_localization hL r hδ
  refine ⟨M₀, fun M hM => ?_⟩
  filter_upwards [hM₀] with n hn
  refine (measureReal_mono ?_).trans hn
  rintro ω ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  by_contra hcon
  push Not at hcon
  exact not_le.2 h2 ((R.le_exitTime_iff ω).2 fun l hkl hln => (hcon l hkl hln.le).trans hM)

 
def HasLocalGain (A : H →L[ℝ] H) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∃ N : ℕ, ∀ i, N ≤ i → ∀ x : Fin i → E, ‖R.state i x‖ ≤ ρ → ‖R.gain i x - A‖ ≤ ε

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] [CompleteSpace H] in
 
theorem HasLocalGain.eventually {R : GainRecursion P H} (h : R.HasLocalGain A) (hL : 1 ≤ L) (M : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, ⌊(n : ℝ) / L⌋₊ ≤ i → i < n → ∀ x : Fin i → E,
      √n * ‖R.state i x‖ ≤ M → ‖R.gain i x - A‖ ≤ ε := by
  obtain ⟨ρ, hρ, N, hN⟩ := h ε hε
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_floor_div hL).eventually_ge_atTop N, h1.eventually_ge_atTop (M / ρ),
    h1.eventually_gt_atTop 0] with n hn hMρ h0 i hi _ x hx
  refine hN i (hn.trans hi) x ?_
  rw [div_le_iff₀ hρ] at hMρ
  exact le_of_mul_le_mul_left (hx.trans hMρ) h0



theorem tendsto_measureReal_remainder (h : R.HasLocalGain A) (hL : 1 ≤ L) (r : ℝ) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖R.path n ω‖ ≤ r ∧ η ≤ ‖R.driftTerm A ⌊(n : ℝ) / L⌋₊ n ω‖ +
        ‖R.gainTerm A ⌊(n : ℝ) / L⌋₊ n ω‖}) atTop (𝓝 0) := by
  have : Nonempty E := P.nonempty_of_neZero
  have hZ := R.noiseBound_nonneg
  set D : ℝ := (2 * L) ^ ‖A‖ with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hlog : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  rw [tendsto_order]
  refine ⟨fun c hc => Eventually.of_forall fun n => hc.trans_le measureReal_nonneg, fun δ hδ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := R.eventually_measureReal_exitTime_lt_le hL r (half_pos (half_pos hδ))
  set M := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ D * M * ε * Real.log (2 * L) < η / 2 ∧
      2 * L * (D * ε * R.noiseBound) ^ 2 / (η / 2) ^ 2 < δ / 2 := by
    have h1 : Tendsto (fun ε : ℝ => D * M * ε * Real.log (2 * L)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => D * M * ε * Real.log (2 * L) := by fun_prop
      simpa using h.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => 2 * L * (D * ε * R.noiseBound) ^ 2 / (η / 2) ^ 2) (𝓝 0)
        (𝓝 0) := by
      have h : Continuous fun ε : ℝ => 2 * L * (D * ε * R.noiseBound) ^ 2 / (η / 2) ^ 2 := by
        fun_prop
      simpa using h.tendsto 0
    have h3 := ((h1.eventually (eventually_lt_nhds (half_pos hη))).and
      (h2.eventually (eventually_lt_nhds (half_pos hδ)))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨ε, h5, h4.1, h4.2⟩
  filter_upwards [hM₀ M (le_max_left _ _), h.eventually hL M hε, eventually_window L] with n h1 h2 hn
  set k := ⌊(n : ℝ) / L⌋₊ with hk
  have hk0 := floor_pos hL hn
  have hkn := floor_le_self hL n
  have hn0 : (0 : ℝ) < n := by linarith
  have hratio := div_le_of_floor_le hL hn (le_refl ⌊(n : ℝ) / L⌋₊)
  have hprod : ∀ i, k ≤ i → i < n → ‖windowProd A (i + 1) n‖ ≤ D := fun i hki hin =>
    norm_windowProd_le_of_floor_le ContinuousLinearMap.norm_id_le hL hn (by omega) hin
  have hint : Integrable (fun ω => ‖R.stoppedGainTerm A k n M ω‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    (R.memLp_stoppedGainTerm hε.le hD0 hprod h2).norm.integrable_sq
  have hsub : {ω | √n * ‖R.path n ω‖ ≤ r ∧ η ≤ ‖R.driftTerm A k n ω‖ + ‖R.gainTerm A k n ω‖} ⊆
      {ω | √n * ‖R.path n ω‖ ≤ r ∧ R.exitTime k n M ω < n} ∪
        {ω | (η / 2) ^ 2 ≤ ‖R.stoppedGainTerm A k n M ω‖ ^ 2} := by
    rintro ω ⟨h3, h4⟩
    rcases lt_or_ge (R.exitTime k n M ω) n with h5 | h5
    · exact Or.inl ⟨h3, h5⟩
    · right
      have h6 := R.norm_driftTerm_le hk0 hkn hε.le hprod h2 h5
      have h7 : D * M * ε * Real.log ((n : ℝ) / k) ≤ D * M * ε * Real.log (2 * L) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hratio) (by positivity)
      rw [Set.mem_ofPred_eq, R.stoppedGainTerm_eq A h5]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hmarkov : (Measure.infinitePi fun _ : ℕ => P).real
      {ω | (η / 2) ^ 2 ≤ ‖R.stoppedGainTerm A k n M ω‖ ^ 2} ≤
        2 * L * (D * ε * R.noiseBound) ^ 2 / (η / 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint _).trans ?_
    refine (R.integral_sq_stoppedGainTerm_le hk0 hkn hε.le hD0 hprod h2).trans ?_
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  calc (Measure.infinitePi fun _ : ℕ => P).real
        {ω | √n * ‖R.path n ω‖ ≤ r ∧ η ≤ ‖R.driftTerm A k n ω‖ + ‖R.gainTerm A k n ω‖}
      ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ / 2 / 2 + 2 * L * (D * ε * R.noiseBound) ^ 2 / (η / 2) ^ 2 := add_le_add h1 hmarkov
    _ < δ := by linarith

end Finite

end GainRecursion

end CovarianceLoss.SpectralCollapse
