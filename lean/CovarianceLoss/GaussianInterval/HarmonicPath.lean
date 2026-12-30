import CovarianceLoss.ForwardCost
import CovarianceLoss.GaussianInterval.MartingaleMoments
import CovarianceLoss.GaussianInterval.MartingaleCLT















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

section Gains

 
theorem sum_inv_sq_le {s : ℝ} (hs : 0 < s) (K : ℕ) :
    ∑ k ∈ range K, ((s + k + 1) ^ 2)⁻¹ ≤ s⁻¹ - (s + K)⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : 0 < s + K := by positivity
    have h2 : ((s + K + 1) ^ 2)⁻¹ ≤ (s + K)⁻¹ - (s + K + 1)⁻¹ := by
      rw [inv_sub_inv h1.ne' (by positivity), inv_eq_one_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [sum_range_succ]
    push_cast
    rw [← add_assoc]
    linarith

 
theorem le_sum_inv_sq {s : ℝ} (hs : 0 < s) (K : ℕ) :
    (s + 1)⁻¹ - (s + K + 1)⁻¹ ≤ ∑ k ∈ range K, ((s + k + 1) ^ 2)⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : 0 < s + K := by positivity
    have h2 : (s + K + 1)⁻¹ - (s + (K + 1) + 1)⁻¹ ≤ ((s + K + 1) ^ 2)⁻¹ := by
      rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [sum_range_succ]
    push_cast
    linarith

end Gains

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ}

 
theorem BoundedMartingale.condExp_add (h : BoundedMartingale μ ℱ S b) (k j : ℕ) :
    μ[S (k + j) | ℱ k] =ᵐ[μ] S k := by
  induction j with
  | zero =>
    rw [add_zero, condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted k)
      ((h.memLp k 1).integrable le_rfl)]
  | succ j ih =>
    have hi (i : ℕ) : Integrable (S i) μ := (h.memLp i 1).integrable le_rfl
    have h1 : μ[S (k + (j + 1)) | ℱ (k + j)] =ᵐ[μ] S (k + j) := by
      have h2 := condExp_sub (hi (k + j + 1)) (hi (k + j)) (ℱ (k + j))
      have h3 := condExp_of_stronglyMeasurable (ℱ.le (k + j)) (h.adapted (k + j)) (hi (k + j))
      filter_upwards [h2, h.centred (k + j)] with ω h4 h5
      have h6 := h4.symm.trans h5
      rw [Pi.sub_apply, h3, Pi.zero_apply, sub_eq_zero] at h6
      exact h6
    exact ((condExp_condExp_of_le (ℱ.mono (Nat.le_add_right k j)) (ℱ.le _)).symm.trans
      (condExp_congr_ae h1)).trans ih

 
theorem BoundedMartingale.eq_condExp_limit (h : BoundedMartingale μ ℱ S b) {C : ℝ}
    (hC : ∀ k, ∀ᵐ ω ∂μ, ‖S k ω‖ ≤ C) {T : Ω → H}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k => S k ω) atTop (𝓝 (T ω))) (k : ℕ) :
    S k =ᵐ[μ] μ[T | ℱ k] := by
  have hi (i : ℕ) : Integrable (S i) μ := (h.memLp i 1).integrable le_rfl
  have h1 := tendsto_condExp_unique (m := ℱ k) (fun j => S (k + j)) (fun _ => S k) T (S k)
    (fun j => hi _) (fun _ => hi k)
    (by
      filter_upwards [hT] with ω hω
      exact hω.comp (tendsto_add_atTop_nat k |>.congr fun j => add_comm j k))
    (Eventually.of_forall fun _ => tendsto_const_nhds) (fun _ => C) (integrable_const C)
    (fun _ => C) (integrable_const C) (fun j => hC _) (fun _ => hC k)
    (fun j => by
      rw [condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted k) (hi k)]
      exact h.condExp_add k j)
  rw [condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted k) (hi k)] at h1
  exact h1.symm

theorem BoundedMartingale.martingale (h : BoundedMartingale μ ℱ S b) : Martingale S ℱ μ :=
  martingale_nat h.adapted (fun k => (h.memLp k 1).integrable le_rfl) fun k =>
    (h.condExp_add k 1).symm

 
theorem BoundedMartingale.exists_limit {S : ℕ → Ω → ℝ} (h : BoundedMartingale μ ℱ S b) {C : ℝ}
    (hC : ∀ k, ∀ᵐ ω ∂μ, ‖S k ω‖ ≤ C) :
    ∃ T : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun k => S k ω) atTop (𝓝 (T ω)) := by
  refine ⟨_, h.martingale.submartingale.ae_tendsto_limitProcess ?_⟩
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (ENNReal.ofReal_lt_top (r := C))
  refine (eLpNorm_le_of_ae_bound (h.aestronglyMeasurable k) (hC k)).trans (le_of_eq ?_)
  simp

end Limit




structure HarmonicPath (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (X Y D : ℕ → Ω → ℝ)
    (s B c w : ℝ) : Prop where
  mean_start : ∀ᵐ ω ∂μ, X 0 ω = c
  square_start : ∀ᵐ ω ∂μ, Y 0 ω = w
  mean_adapted : ∀ k, StronglyMeasurable[ℱ k] (X k)
  square_adapted : ∀ k, StronglyMeasurable[ℱ k] (Y k)
  mean_bound : ∀ k, ∀ᵐ ω ∂μ, |X k ω| ≤ B
  square_nonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ Y k ω
  square_bound : ∀ k, ∀ᵐ ω ∂μ, Y k ω ≤ B ^ 2
  loss_nonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ D k ω
  mean_step : ∀ k, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ 2 * B / (s + k + 1)
  square_step : ∀ k, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ B ^ 2 / (s + k + 1)
  mean_centred : ∀ k, μ[fun ω => X (k + 1) ω - X k ω | ℱ k] =ᵐ[μ] 0
  square_centred : ∀ k, μ[fun ω => Y (k + 1) ω - Y k ω | ℱ k] =ᵐ[μ] 0
  variance : ∀ k, μ[fun ω => (X (k + 1) ω - X k ω) ^ 2 | ℱ k] =ᵐ[μ]
    fun ω => (Y k ω - X k ω ^ 2 - D k ω) / (s + k + 1) ^ 2

 
noncomputable def pathLoss (μ : Measure Ω) (D : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  n * ∑' k : ℕ, (∫ ω, D k ω ∂μ) / ((s + k + 1) * (s + k + 2))

namespace HarmonicPath

variable {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ} {Θ : Ω → ℝ}

theorem meanMartingale (h : HarmonicPath μ ℱ X Y D s B c w) :
    BoundedMartingale μ ℱ (fun k ω => X k ω - c) fun k => 2 * B / (s + k + 1) where
  start := h.mean_start.mono fun ω hω => by rw [hω, sub_self]
  adapted k := (h.mean_adapted k).sub stronglyMeasurable_const
  bound k := (h.mean_step k).mono fun ω hω => by
    rwa [sub_sub_sub_cancel_right, Real.norm_eq_abs]
  centred k := by simpa only [sub_sub_sub_cancel_right] using h.mean_centred k

theorem squareMartingale (h : HarmonicPath μ ℱ X Y D s B c w) :
    BoundedMartingale μ ℱ (fun k ω => Y k ω - w) fun k => B ^ 2 / (s + k + 1) where
  start := h.square_start.mono fun ω hω => by rw [hω, sub_self]
  adapted k := (h.square_adapted k).sub stronglyMeasurable_const
  bound k := (h.square_step k).mono fun ω hω => by
    rwa [sub_sub_sub_cancel_right, Real.norm_eq_abs]
  centred k := by simpa only [sub_sub_sub_cancel_right] using h.square_centred k

variable [IsProbabilityMeasure μ]

theorem bound_nonneg (h : HarmonicPath μ ℱ X Y D s B c w) : 0 ≤ B := by
  obtain ⟨ω, hω⟩ := (h.mean_bound 0).exists
  exact (abs_nonneg _).trans hω

theorem abs_center_le (h : HarmonicPath μ ℱ X Y D s B c w) : |c| ≤ B := by
  obtain ⟨ω, h1, h2⟩ := ((h.mean_bound 0).and h.mean_start).exists
  rwa [h2] at h1

theorem second_moment_mem (h : HarmonicPath μ ℱ X Y D s B c w) : 0 ≤ w ∧ w ≤ B ^ 2 := by
  obtain ⟨ω, h1, h2, h3⟩ :=
    ((h.square_nonneg 0).and ((h.square_bound 0).and h.square_start)).exists
  rw [h3] at h1 h2
  exact ⟨h1, h2⟩

 
theorem sum_mean_bound_le (hs : 0 < s) (K : ℕ) :
    ∑ k ∈ range K, (2 * B / (s + k + 1)) ^ 2 ≤ 4 * B ^ 2 / s := by
  have h1 : ∑ k ∈ range K, (2 * B / (s + k + 1)) ^ 2 =
      4 * B ^ 2 * ∑ k ∈ range K, ((s + k + 1) ^ 2)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [div_pow, div_eq_mul_inv]
    ring
  have h2 : 0 ≤ (s + K)⁻¹ := by positivity
  rw [h1, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((sum_inv_sq_le hs K).trans (by linarith)) (by positivity)



theorem lintegral_terminal_pow_four_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) :
    ∫⁻ ω, ENNReal.ofReal ((√n * (Θ ω - c)) ^ 4) ∂μ ≤ ENNReal.ofReal (64 * B ^ 4) := by
  have h1 := h.meanMartingale.lintegral_limit_pow_four_le (T := fun ω => Θ ω - c)
    (hΘ.mono fun ω hω => hω.sub_const c) (A := 4 * B ^ 2 / s) (sum_mean_bound_le hs)
  have h2 : ∀ ω, ENNReal.ofReal ((√n * (Θ ω - c)) ^ 4) =
      ENNReal.ofReal ((n : ℝ) ^ 2) * ENNReal.ofReal (‖Θ ω - c‖ ^ 4) := fun ω => by
    have h3 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    have h4 : ‖Θ ω - c‖ ^ 4 = (Θ ω - c) ^ 4 := by
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [← ENNReal.ofReal_mul (by positivity), h4, mul_pow, h3]
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (n : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
  calc (n : ℝ) ^ 2 * (4 * (4 * B ^ 2 / s) ^ 2) = (n : ℝ) ^ 2 / s ^ 2 * (64 * B ^ 4) := by
        rw [div_pow]
        ring
    _ ≤ 1 * (64 * B ^ 4) := by
        refine mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 h5) (by positivity)
    _ = 64 * B ^ 4 := one_mul _

 
theorem integral_terminal (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) : ∫ ω, Θ ω ∂μ = c := by
  have h1 := h.meanMartingale.eq_condExp_limit (C := 2 * B) (T := fun ω => Θ ω - c)
    (fun k => by
      filter_upwards [h.mean_bound k] with ω hω
      rw [Real.norm_eq_abs]
      have h2 := h.abs_center_le
      linarith [abs_sub (X k ω) c])
    (hΘ.mono fun ω hω => hω.sub_const c) 0
  have h3 : ∫ ω, (Θ ω - c) ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le 0), ← integral_congr_ae h1]
    exact integral_eq_zero_of_ae h.meanMartingale.start
  have hb : ∀ᵐ ω ∂μ, ‖Θ ω‖ ≤ B := by
    filter_upwards [hΘ, ae_all_iff.2 h.mean_bound] with ω h4 h5
    exact le_of_tendsto h4.norm (Eventually.of_forall h5)
  have hm : AEStronglyMeasurable Θ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => ((h.mean_adapted k).mono (ℱ.le k)).aestronglyMeasurable) hΘ
  rw [integral_sub (Integrable.of_bound hm B hb) (integrable_const c)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

omit [IsProbabilityMeasure μ] in
 
theorem loss_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    ∀ᵐ ω ∂μ, D k ω ≤ Y k ω - X k ω ^ 2 := by
  have h1 := condExp_nonneg (μ := μ) (m := ℱ k)
    (f := fun ω => (X (k + 1) ω - X k ω) ^ 2) (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [h1, h.variance k] with ω h2 h3
  rw [h3, Pi.zero_apply] at h2
  have h4 : 0 < (s + k + 1) ^ 2 := by positivity
  have h5 := mul_nonneg h2 h4.le
  rw [div_mul_cancel₀ _ h4.ne'] at h5
  linarith

theorem memLp_mean (h : HarmonicPath μ ℱ X Y D s B c w) (k : ℕ) (p : ℝ≥0∞) : MemLp (X k) p μ :=
  MemLp.of_bound ((h.mean_adapted k).mono (ℱ.le k)).aestronglyMeasurable B (h.mean_bound k)

theorem integrable_square (h : HarmonicPath μ ℱ X Y D s B c w) (k : ℕ) : Integrable (Y k) μ := by
  refine Integrable.of_bound ((h.square_adapted k).mono (ℱ.le k)).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [h.square_nonneg k, h.square_bound k] with ω h1 h2
  rwa [Real.norm_of_nonneg h1]

theorem integrable_loss (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    Integrable (D k) μ := by
  have h1 : Integrable (μ[fun ω => (X (k + 1) ω - X k ω) ^ 2 | ℱ k]) μ := integrable_condExp
  refine (((h.integrable_square k).sub (h.memLp_mean k 2).integrable_sq).sub
    (h1.const_mul ((s + k + 1) ^ 2))).congr ?_
  filter_upwards [h.variance k] with ω hω
  have h4 : (s + k + 1) ^ 2 ≠ 0 := by positivity
  simp only [Pi.sub_apply, hω]
  rw [mul_div_cancel₀ _ h4]
  ring

omit [IsProbabilityMeasure μ] in
theorem terminal_bound (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) : ∀ᵐ ω ∂μ, |Θ ω| ≤ B := by
  filter_upwards [hΘ, ae_all_iff.2 h.mean_bound] with ω h4 h5
  exact le_of_tendsto h4.abs (Eventually.of_forall h5)

theorem memLp_terminal (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (p : ℝ≥0∞) : MemLp Θ p μ :=
  MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => ((h.mean_adapted k).mono (ℱ.le k)).aestronglyMeasurable) hΘ) B (h.terminal_bound hΘ)

omit [IsProbabilityMeasure μ] in
 
theorem eq_condExp_of_shift [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ} {T : Ω → ℝ} {e : ℝ} {k : ℕ}
    (hT : Integrable T μ) (h : (fun ω => S k ω - e) =ᵐ[μ] μ[fun ω => T ω - e | ℱ k]) :
    S k =ᵐ[μ] μ[T | ℱ k] := by
  have h1 := condExp_sub hT (integrable_const (μ := μ) e) (ℱ k)
  rw [condExp_const (ℱ.le k)] at h1
  filter_upwards [h, h1] with ω h2 h3
  have h4 := h2.trans h3
  simp only [Pi.sub_apply] at h4
  linarith




theorem hasSum_loss (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) :
    HasSum (fun k : ℕ => (∫ ω, D k ω ∂μ) / ((s + k + 1) * (s + k + 2)))
      ((w - c ^ 2) / (s + 1) - ∫ ω, (Θ ω - c) ^ 2 ∂μ) := by
  have hCX (k : ℕ) : ∀ᵐ ω ∂μ, ‖X k ω - c‖ ≤ 2 * B := by
    filter_upwards [h.mean_bound k] with ω hω
    rw [Real.norm_eq_abs]
    linarith [abs_sub (X k ω) c, h.abs_center_le]
  have hCY (k : ℕ) : ∀ᵐ ω ∂μ, ‖Y k ω - w‖ ≤ B ^ 2 := by
    filter_upwards [h.square_nonneg k, h.square_bound k] with ω h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.second_moment_mem.1, h.second_moment_mem.2]
  obtain ⟨T, hT⟩ := h.squareMartingale.exists_limit hCY
  have hTi : Integrable (fun ω => T ω + w) μ := by
    refine Integrable.of_bound (C := B ^ 2) (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (h.integrable_square k).1) (hT.mono fun ω hω => ?_)) ?_
    · simpa using hω.add_const w
    · filter_upwards [hT, ae_all_iff.2 h.square_nonneg, ae_all_iff.2 h.square_bound] with ω h1 h2 h3
      have h4 : Tendsto (fun k => Y k ω) atTop (𝓝 (T ω + w)) := by simpa using h1.add_const w
      rw [Real.norm_of_nonneg (ge_of_tendsto' h4 h2)]
      exact le_of_tendsto' h4 h3
  have hX (k : ℕ) : X k =ᵐ[μ] μ[Θ | ℱ k] :=
    eq_condExp_of_shift ((h.memLp_terminal hΘ 1).integrable le_rfl)
      (h.meanMartingale.eq_condExp_limit hCX (hΘ.mono fun ω hω => hω.sub_const c) k)
  have hY (k : ℕ) : Y k =ᵐ[μ] μ[fun ω => T ω + w | ℱ k] :=
    eq_condExp_of_shift (e := w) hTi (by
      simpa only [add_sub_cancel_right] using h.squareMartingale.eq_condExp_limit hCY hT k)
  have hf := HilbertCoupling.forward_trace_sum 0 hs c D (h.memLp_terminal hΘ 2) hX hΘ hY
    h.mean_start (fun k => by simpa only [zero_add] using h.loss_nonneg k) (fun k => by
      simpa only [zero_add, Real.norm_eq_abs, sq_abs, HilbertCoupling.traceVariance]
        using h.variance k)
  have h0 : ∫ ω, HilbertCoupling.traceVariance (Y 0) (X 0) ω ∂μ = w - c ^ 2 := by
    have h1 : HilbertCoupling.traceVariance (Y 0) (X 0) =ᵐ[μ] fun _ => w - c ^ 2 := by
      filter_upwards [h.mean_start, h.square_start] with ω h1 h2
      rw [HilbertCoupling.traceVariance, h1, h2, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae h1]
    simp
  rw [h0] at hf
  simpa only [zero_add, Real.norm_eq_abs, sq_abs, Nat.cast_zero, add_zero] using hf



theorem integral_terminal_sq (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (n : ℕ) :
    ∫ ω, (√n * (Θ ω - c)) ^ 2 ∂μ = n / (s + 1) * (w - c ^ 2) - pathLoss μ D s n := by
  rw [pathLoss, (h.hasSum_loss hs hΘ).tsum_eq]
  simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul]
  ring

end HarmonicPath

end CovarianceLoss.GaussianInterval
