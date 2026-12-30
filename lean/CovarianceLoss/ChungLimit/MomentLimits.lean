import CovarianceLoss.ChungLimit.MomentBounds
import CovarianceLoss.ChungLimit.NormalMoments
















namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.DriftConvergence
open CovarianceLoss.ExternalLimit Asymptotics
open scoped Topology ENNReal NNReal Nat

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

theorem tendsto_inv_sqrt : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa using tendsto_inv_succ.sqrt
  exact h1.congr fun n => Real.sqrt_inv _



theorem tendsto_integral_pow_mul [IsFiniteMeasure μ] {x : ℕ → Ω → ℝ} {θ : ℝ}
    (hm : ∀ n, ∀ p : ℕ, MemLp (normalizedError x θ n) p μ)
    (hB : ∀ k : ℕ, ∃ B, ∀ n, ∫ ω, |normalizedError x θ n ω| ^ k ∂μ ≤ B) {ρ : ℝ → ℝ} {A : ℝ}
    {p : ℕ} (hA : ∀ x, |ρ x| ≤ A * (1 + |x - θ| ^ p)) (hρ : Tendsto ρ (𝓝 θ) (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => ∫ ω, normalizedError x θ n ω ^ k * ρ (x n ω) ∂μ) atTop (𝓝 0) := by
  obtain ⟨B₀, hB₀⟩ := hB k
  obtain ⟨B₁, hB₁⟩ := hB (k + 1)
  obtain ⟨B₂, hB₂⟩ := hB (k + (p + 1))
  have hA0 : 0 ≤ A := by
    have h1 := (abs_nonneg _).trans (hA θ)
    by_contra h2
    have h3 : 0 < 1 + |θ - θ| ^ p := by positivity
    nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (|B₀| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨d, hd, hdρ⟩ := Metric.tendsto_nhds_nhds.1 hρ η hη0
  have h1 : ∀ t, |ρ t| ≤ η + A / d * (|t - θ| + |t - θ| ^ (p + 1)) := by
    intro t
    rcases lt_or_ge |t - θ| d with h2 | h2
    · have h3 := hdρ (show dist t θ < d by rwa [Real.dist_eq])
      rw [Real.dist_eq, sub_zero] at h3
      have h4 : 0 ≤ A / d * (|t - θ| + |t - θ| ^ (p + 1)) := by positivity
      linarith
    · have h3 : 1 ≤ |t - θ| / d := (one_le_div hd).2 h2
      have h4 : 0 ≤ A * (1 + |t - θ| ^ p) := by positivity
      calc |ρ t| ≤ A * (1 + |t - θ| ^ p) := hA t
        _ ≤ A * (1 + |t - θ| ^ p) * (|t - θ| / d) := le_mul_of_one_le_right h4 h3
        _ = A / d * (|t - θ| + |t - θ| ^ (p + 1)) := by
          rw [pow_succ]
          ring
        _ ≤ _ := by linarith
  have h2 : ∀ n : ℕ, |∫ ω, normalizedError x θ n ω ^ k * ρ (x n ω) ∂μ| ≤
      η * |B₀| + A / d * (|B₁| + |B₂|) * (√((n : ℝ) + 1))⁻¹ := by
    intro n
    set ν : ℝ := (√((n : ℝ) + 1))⁻¹ with hν
    have hν0 : 0 < ν := by positivity
    have hν1 : ν ≤ 1 := inv_sqrt_le_one n
    have h3 : ∀ ω, |x n ω - θ| = ν * |normalizedError x θ n ω| := fun ω => by
      have h4 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      rw [normalizedError, abs_mul, abs_of_pos h4, hν, inv_mul_cancel_left₀ h4.ne']
    have i0 := integrable_abs_pow (hm n) k
    have i1 := integrable_abs_pow (hm n) (k + 1)
    have i2 := integrable_abs_pow (hm n) (k + (p + 1))
    have h4 : ‖∫ ω, normalizedError x θ n ω ^ k * ρ (x n ω) ∂μ‖ ≤
        ∫ ω, (η * |normalizedError x θ n ω| ^ k + A / d * ν *
          (|normalizedError x θ n ω| ^ (k + 1) +
            |normalizedError x θ n ω| ^ (k + (p + 1)))) ∂μ := by
      refine norm_integral_le_of_norm_le ((i0.const_mul η).add ((i1.add i2).const_mul _))
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left (h1 (x n ω)) (by positivity)).trans ?_
      rw [h3, mul_pow]
      have h5 : ν ^ (p + 1) ≤ ν := pow_le_of_le_one hν0.le hν1 (by omega)
      have h6 : 0 ≤ A / d * |normalizedError x θ n ω| ^ (k + (p + 1)) := by positivity
      have h7 := mul_le_mul_of_nonneg_right h5 h6
      rw [pow_add _ k (p + 1)] at h7 ⊢
      rw [pow_add _ k 1, pow_one]
      nlinarith
    have h5 : ∫ ω, (η * |normalizedError x θ n ω| ^ k + A / d * ν *
          (|normalizedError x θ n ω| ^ (k + 1) +
            |normalizedError x θ n ω| ^ (k + (p + 1)))) ∂μ =
        η * ∫ ω, |normalizedError x θ n ω| ^ k ∂μ + A / d * ν *
          (∫ ω, |normalizedError x θ n ω| ^ (k + 1) ∂μ +
            ∫ ω, |normalizedError x θ n ω| ^ (k + (p + 1)) ∂μ) := by
      have i3 : Integrable (fun ω => |normalizedError x θ n ω| ^ (k + 1) +
        |normalizedError x θ n ω| ^ (k + (p + 1))) μ := i1.add i2
      rw [integral_add (i0.const_mul η) (i3.const_mul _), integral_const_mul,
        integral_const_mul, integral_add i1 i2]
    rw [h5, Real.norm_eq_abs] at h4
    refine h4.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left ((hB₀ n).trans (le_abs_self _)) hη0.le
    · have h6 : ∫ ω, |normalizedError x θ n ω| ^ (k + 1) ∂μ +
          ∫ ω, |normalizedError x θ n ω| ^ (k + (p + 1)) ∂μ ≤ |B₁| + |B₂| :=
        add_le_add ((hB₁ n).trans (le_abs_self _)) ((hB₂ n).trans (le_abs_self _))
      calc _ ≤ A / d * ν * (|B₁| + |B₂|) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
  have h3 : Tendsto (fun n : ℕ => A / d * (|B₁| + |B₂|) * (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt.const_mul (A / d * (|B₁| + |B₂|))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h3.eventually_lt_const (show 0 < ε / 2 by positivity))
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h4 : η * |B₀| < ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg B₀]
  linarith [h2 n, hn₀ n hn]

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {α θ K L c α₁ σsq : ℝ} {x y : ℕ → Ω → ℝ}

namespace ResponseBounds

omit [IsMarkovKernel κ] in
theorem upper_nonneg (h : ResponseBounds κ α θ K L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.upper (θ + 1))

omit [IsMarkovKernel κ] in
 
theorem lower_le_slope (h : ResponseBounds κ α θ K L)
    (hslope : (fun x => meanResponse κ x - α - α₁ * (x - θ)) =o[𝓝 θ] fun x => x - θ) :
    K ≤ α₁ := by
  have h1 : Tendsto (fun x => (meanResponse κ x - α - α₁ * (x - θ)) / (x - θ) + α₁) (𝓝[≠] θ)
      (𝓝 (0 + α₁)) :=
    (hslope.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).add_const α₁
  rw [zero_add] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h2 : t - θ ≠ 0 := sub_ne_zero.2 ht
  have h3 : (meanResponse κ t - α - α₁ * (t - θ)) / (t - θ) + α₁ =
      (t - θ) * (meanResponse κ t - α) / (t - θ) ^ 2 := by
    field_simp
    ring
  rw [h3, le_div_iff₀ (by positivity)]
  exact h.lower t

 
theorem tendsto_responseMoment_two (h : ResponseBounds κ α θ K L)
    (hvar : Tendsto (fun x => ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x)) (𝓝 θ) (𝓝 σsq)) :
    Tendsto (responseMoment κ α 2) (𝓝 θ) (𝓝 σsq) := by
  have h1 : Tendsto (fun x => L * |x - θ|) (𝓝 θ) (𝓝 0) := by
    have h2 : Continuous fun x : ℝ => L * |x - θ| := by fun_prop
    simpa using h2.tendsto θ
  have h2 : Tendsto (fun x => meanResponse κ x - α) (𝓝 θ) (𝓝 0) :=
    squeeze_zero_norm (fun x => h.upper x) h1
  have h3 := hvar.add (h2.pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
  exact h3.congr fun x => (h.responseMoment_two x).symm

end ResponseBounds

 
noncomputable def tangentDeviation (κ : Kernel ℝ ℝ) (α θ α₁ t : ℝ) : ℝ :=
  (meanResponse κ t - α - α₁ * (t - θ)) / (t - θ)

omit [IsMarkovKernel κ] in
theorem abs_tangentDeviation_le (h : ResponseBounds κ α θ K L) (α₁ t : ℝ) :
    |tangentDeviation κ α θ α₁ t| ≤ L + |α₁| := by
  have hL := h.upper_nonneg
  rw [tangentDeviation, abs_div]
  refine div_le_of_le_mul₀ (abs_nonneg _) (by positivity) ?_
  calc |meanResponse κ t - α - α₁ * (t - θ)| ≤ |meanResponse κ t - α| + |α₁ * (t - θ)| :=
        abs_sub _ _
    _ ≤ L * |t - θ| + |α₁| * |t - θ| := by
        rw [abs_mul]
        exact add_le_add (h.upper t) le_rfl
    _ = _ := by ring

omit [IsMarkovKernel κ] in
theorem meanResponse_sub_eq (h : ResponseBounds κ α θ K L) (α₁ t : ℝ) :
    meanResponse κ t - α = (t - θ) * (α₁ + tangentDeviation κ α θ α₁ t) := by
  rcases eq_or_ne t θ with rfl | ht
  · have h1 := h.upper t
    rw [sub_self, abs_zero, mul_zero] at h1
    rw [abs_nonpos_iff.1 h1, sub_self, zero_mul]
  · have h1 : t - θ ≠ 0 := sub_ne_zero.2 ht
    rw [tangentDeviation]
    field_simp
    ring

namespace RobbinsMonro

variable [IsProbabilityMeasure μ]

 
theorem integral_pow_mul_responseMoment_one (hx : RobbinsMonro μ κ α c x y)
    (h : ResponseBounds κ α θ K L) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (α₁ : ℝ) (n j : ℕ) :
    ∫ ω, normalizedError x θ n ω ^ j * responseMoment κ α 1 (x n ω) ∂μ =
      (√((n : ℝ) + 1))⁻¹ * (α₁ * ∫ ω, normalizedError x θ n ω ^ (j + 1) ∂μ +
        ∫ ω, normalizedError x θ n ω ^ (j + 1) * tangentDeviation κ α θ α₁ (x n ω) ∂μ) := by
  have hm := hx.memLp_normalizedError h h0 n
  have i1 : Integrable (fun ω => normalizedError x θ n ω ^ (j + 1)) μ := by
    simpa using integrable_pow_mul_pow hm hm (j + 1) 0
  have hd : Measurable (tangentDeviation κ α θ α₁) :=
    (((measurable_meanResponse κ).sub_const α).sub
      ((measurable_id.sub_const θ).const_mul α₁)).div (measurable_id.sub_const θ)
  have i2 : Integrable (fun ω => normalizedError x θ n ω ^ (j + 1) *
      tangentDeviation κ α θ α₁ (x n ω)) μ := by
    refine i1.mul_bdd (c := L + |α₁|)
      (hd.comp_aemeasurable (hx.aemeasurable_state n)).aestronglyMeasurable
      (ae_of_all _ fun ω => abs_tangentDeviation_le h α₁ _)
  rw [← integral_const_mul, ← integral_add (i1.const_mul α₁) i2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h1 : (√((n : ℝ) + 1))⁻¹ * normalizedError x θ n ω = x n ω - θ := by
    rw [normalizedError, inv_mul_cancel_left₀ (Real.sqrt_pos.2 (by positivity)).ne']
  simp only
  rw [h.responseMoment_one, meanResponse_sub_eq h α₁, ← h1]
  ring





theorem tendsto_integral_normalizedError_pow (hx : RobbinsMonro μ κ α c x y)
    (h : ResponseBounds κ α θ K L) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (hc : 1 / 2 < c * K)
    (hslope : (fun x => meanResponse κ x - α - α₁ * (x - θ)) =o[𝓝 θ] fun x => x - θ)
    (hvar : Tendsto (fun x => ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x)) (𝓝 θ) (𝓝 σsq)) (r : ℕ) :
    Tendsto (fun n => ∫ ω, normalizedError x θ n ω ^ r ∂μ) atTop
      (𝓝 (normalMoment (σsq * c ^ 2 / (2 * α₁ * c - 1)) r)) := by
  have hc0 : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c * K) h.lower_pos.le
  have hcα : 1 / 2 < c * α₁ :=
    hc.trans_le (mul_le_mul_of_nonneg_left (h.lower_le_slope hslope) hc0.le)
  have hm := hx.memLp_normalizedError h h0
  have hB := hx.exists_integral_abs_normalizedError_pow_le h h0 hc
  have hdev : ∀ k, Tendsto (fun n => ∫ ω, normalizedError x θ n ω ^ k *
      tangentDeviation κ α θ α₁ (x n ω) ∂μ) atTop (𝓝 0) := fun k => by
    refine tendsto_integral_pow_mul hm hB (A := L + |α₁|) (p := 0) (fun t => ?_)
      hslope.tendsto_div_nhds_zero k
    have h1 := abs_tangentDeviation_le h α₁ t
    have h2 := (abs_nonneg _).trans h1
    rw [pow_zero]
    change |tangentDeviation κ α θ α₁ t| ≤ _
    linarith
  induction r using Nat.twoStepInduction with
  | zero => simp [normalMoment]
  | one =>
    have h1 := tendsto_of_moment_recursion (r := 1)
      (Z := fun n => ∫ ω, normalizedError x θ n ω ^ 1 ∂μ) (C := c * α₁)
      (D := fun n => -c * ∫ ω, normalizedError x θ n ω ^ 1 *
        tangentDeviation κ α θ α₁ (x n ω) ∂μ) (d := 0) (by simpa using hcα)
      (by simpa using (hdev 1).const_mul (-c)) fun n => by
        rw [hx.integral_normalizedError_succ_pow h h0, sum_range_succ', sum_range_one]
        have h2 := hx.integral_pow_mul_responseMoment_one h h0 α₁ n 0
        rw [zero_add] at h2
        simp only [zero_add, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, pow_one,
          Nat.sub_zero, Nat.choose_zero_right, pow_zero, responseMoment_zero, mul_one] at h2 ⊢
        rw [h2, ← inv_sqrt_sq]
        ring
    simpa [normalMoment] using h1
  | more j ih _ =>
    set v : ℝ := σsq * c ^ 2 / (2 * α₁ * c - 1) with hv
    have hS : Tendsto (fun n => ∫ ω, normalizedError x θ n ω ^ j *
        responseMoment κ α 2 (x n ω) ∂μ) atTop (𝓝 (σsq * normalMoment v j)) := by
      obtain ⟨A, hA0, hA⟩ := h.exists_integral_abs_sub_pow_le 2
      have h1 : Tendsto (fun t => responseMoment κ α 2 t - σsq) (𝓝 θ) (𝓝 0) := by
        simpa using (h.tendsto_responseMoment_two hvar).sub_const σsq
      have h2 := tendsto_integral_pow_mul hm hB (ρ := fun t => responseMoment κ α 2 t - σsq)
        (A := A + |σsq|) (p := 2) (fun t => by
          have h3 := abs_responseMoment_le hA t
          have h4 : 0 ≤ |σsq| * |t - θ| ^ 2 := by positivity
          calc |responseMoment κ α 2 t - σsq| ≤ |responseMoment κ α 2 t| + |σsq| := abs_sub _ _
            _ ≤ _ := by nlinarith) h1 j
      have h3 := h2.add (ih.const_mul σsq)
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      have i1 : Integrable (fun ω => normalizedError x θ n ω ^ j) μ := by
        simpa using integrable_pow_mul_pow (hm n) (hm n) j 0
      have i2 := integrable_pow_mul_responseMoment hA (hx.memLp_error h h0 n)
        (hx.aemeasurable_state n) (√((n : ℝ) + 1)) j
      have i3 : Integrable (fun ω => normalizedError x θ n ω ^ j *
          (responseMoment κ α 2 (x n ω) - σsq)) μ := by
        have := i2.sub (i1.mul_const σsq)
        refine this.congr (ae_of_all _ fun ω => ?_)
        simp only [Pi.sub_apply, normalizedError]
        ring
      rw [← integral_const_mul, ← integral_add i3 (i1.const_mul σsq)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      ring
    have hT : ∀ m ∈ range j, Tendsto (fun n : ℕ => ((j + 2).choose (m + 3) : ℝ) *
        (-c) ^ (m + 3) * ((√((n : ℝ) + 1))⁻¹ ^ (m + 1) *
          ∫ ω, normalizedError x θ n ω ^ (j + 2 - (m + 3)) *
            responseMoment κ α (m + 3) (x n ω) ∂μ)) atTop (𝓝 0) := by
      intro m _
      obtain ⟨A, hA0, hA⟩ := h.exists_integral_abs_sub_pow_le (m + 3)
      obtain ⟨B₁, hB₁⟩ := hB (j + 2 - (m + 3))
      obtain ⟨B₂, hB₂⟩ := hB (j + 2 - (m + 3) + (m + 3))
      have h1 : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹ ^ (m + 1) *
          ∫ ω, normalizedError x θ n ω ^ (j + 2 - (m + 3)) *
            responseMoment κ α (m + 3) (x n ω) ∂μ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => (√((n : ℝ) + 1))⁻¹ * (A * (|B₁| + |B₂|)))
          (fun n => ?_) (by simpa using tendsto_inv_sqrt.mul_const (A * (|B₁| + |B₂|)))
        have hν0 : 0 < (√((n : ℝ) + 1))⁻¹ := by positivity
        have hν1 := inv_sqrt_le_one n
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul (pow_le_of_le_one hν0.le hν1 (by omega)) ?_ (abs_nonneg _) hν0.le
        refine (abs_integral_pow_mul_responseMoment_le hA (hx.memLp_error h h0 n)
          (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)) _).trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add ((hB₁ n).trans (le_abs_self _)) ?_) hA0
        have h2 : (√((n : ℝ) + 1))⁻¹ ^ (m + 3) ≤ 1 := pow_le_one₀ hν0.le hν1
        have h3 : 0 ≤ ∫ ω, |normalizedError x θ n ω| ^ (j + 2 - (m + 3) + (m + 3)) ∂μ :=
          integral_nonneg fun ω => by positivity
        exact (mul_le_of_le_one_left h3 h2).trans ((hB₂ n).trans (le_abs_self _))
      simpa using h1.const_mul (((j + 2).choose (m + 3) : ℝ) * (-c) ^ (m + 3))
    have hD := (((hdev (j + 2)).const_mul (-((j + 2 : ℕ) : ℝ) * c)).add
      (hS.const_mul (((j + 2).choose 2 : ℝ) * c ^ 2))).add (tendsto_finsetSum (range j) hT)
    simp only [mul_zero, zero_add, sum_const_zero, add_zero] at hD
    have h1 := tendsto_of_moment_recursion (r := j + 2)
      (Z := fun n => ∫ ω, normalizedError x θ n ω ^ (j + 2) ∂μ)
      (C := ((j + 2 : ℕ) : ℝ) * (c * α₁)) (by
        push_cast
        nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hD fun n => by
        rw [hx.integral_normalizedError_succ_pow h h0, sum_range_succ', sum_range_succ',
          sum_range_succ']
        have h2 := hx.integral_pow_mul_responseMoment_one h h0 α₁ n (j + 1)
        have h3 : ∀ m : ℕ, ((j + 2).choose (m + 1 + 1 + 1) : ℝ) *
            (-(c * (√((n : ℝ) + 1))⁻¹)) ^ (m + 1 + 1 + 1) *
              ∫ ω, normalizedError x θ n ω ^ (j + 2 - (m + 1 + 1 + 1)) *
                responseMoment κ α (m + 1 + 1 + 1) (x n ω) ∂μ =
            ((j + 2).choose (m + 3) : ℝ) * (-c) ^ (m + 3) * ((√((n : ℝ) + 1))⁻¹ ^ (m + 1) *
              ∫ ω, normalizedError x θ n ω ^ (j + 2 - (m + 3)) *
                responseMoment κ α (m + 3) (x n ω) ∂μ) * ((n : ℝ) + 1)⁻¹ := fun m => by
          rw [← inv_sqrt_sq, neg_pow, mul_pow, neg_pow c]
          ring
        simp only [h3]
        rw [← sum_mul]
        have h4 : j + 2 - (0 + 1) = j + 1 := by omega
        have h5 : j + 2 - (0 + 1 + 1) = j := by omega
        rw [h4, h5, zero_add, h2, Nat.sub_zero]
        simp only [Nat.choose_one_right, pow_one, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          one_mul, responseMoment_zero, mul_one]
        rw [← inv_sqrt_sq]
        ring
    refine h1.trans (le_of_eq ?_)
    congr 1
    have h6 : 2 * α₁ * c - 1 ≠ 0 := by nlinarith
    have h7 : ((j + 2 : ℕ) : ℝ) * (c * α₁) - ((j + 2 : ℕ) : ℝ) / 2 =
        ((j : ℝ) + 2) * (2 * α₁ * c - 1) / 2 := by
      push_cast
      ring
    have h8 : ((j : ℝ) + 2) ≠ 0 := by positivity
    rw [h7, normalMoment_add_two, Nat.cast_choose_two, hv]
    push_cast
    field_simp
    ring

end RobbinsMonro

end CovarianceLoss.ChungLimit
