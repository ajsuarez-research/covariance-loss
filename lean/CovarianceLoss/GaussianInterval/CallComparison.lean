import CovarianceLoss.GaussianInterval.CallHeat
import CovarianceLoss.GaussianInterval.HarmonicLimit












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

theorem integrable_callHeat [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) {w : ℝ}
    (hw : 0 < w) (x : ℝ) : Integrable (fun ω => callHeat w (Z ω - x)) μ := by
  have h1 : Integrable (fun ω => Z ω - x) μ := hZ.sub (integrable_const x)
  refine (h1.abs.add (integrable_const (callHeat w 0))).mono'
    ((continuous_callHeat hw).comp_aestronglyMeasurable h1.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  have h2 := (abs_le.1 (abs_callHeat_sub_le hw (Z ω - x) 0)).2
  rw [sub_zero] at h2
  rw [Real.norm_eq_abs, abs_of_nonneg (callHeat_nonneg hw _), Pi.add_apply]
  linarith



theorem integral_mul_eq_zero_of_condExp [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {G : Ω → ℝ} (hG : StronglyMeasurable[m] G) {C : ℝ} (hC : ∀ ω, ‖G ω‖ ≤ C) {η : Ω → ℝ}
    (hη : Integrable η μ) (h0 : μ[η | m] =ᵐ[μ] 0) :
    Integrable (fun ω => η ω * G ω) μ ∧ ∫ ω, η ω * G ω ∂μ = 0 := by
  have hi : Integrable (fun ω => η ω • G ω) μ :=
    hη.smul_bdd C (hG.mono hm).aestronglyMeasurable (ae_of_all _ hC)
  refine ⟨hi, ?_⟩
  have hp : μ[η • G | m] =ᵐ[μ] μ[η | m] • G :=
    condExp_smul_of_aestronglyMeasurable_right hη hi hG.aestronglyMeasurable
  have hq : ∫ ω, η ω • G ω ∂μ = ∫ ω, (μ[η • G | m]) ω ∂μ := (integral_condExp hm).symm
  change ∫ ω, η ω • G ω ∂μ = 0
  rw [hq, integral_congr_ae hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with ω hω
  rw [Pi.smul_apply', hω, Pi.zero_apply, zero_smul]

namespace MartingaleRow

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {S v e : ℕ → Ω → ℝ} {b q : ℝ} {K : ℕ}
  {g : ℕ → ℝ}

theorem integrable_value (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k ≤ K) :
    Integrable (S k) μ := by
  induction k with
  | zero => exact (integrable_zero _ _ _).congr (h.start.mono fun ω hω => hω.symm)
  | succ k ih =>
    refine ((ih (Nat.le_of_succ_le hk)).add ((h.memLp_increment hk 1).integrable le_rfl)).congr
      (ae_of_all _ fun ω => ?_)
    simp

omit [IsProbabilityMeasure μ] in
private theorem weight (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k ≤ K) {w : ℝ} (hw : 0 < w)
    (x : ℝ) : StronglyMeasurable[ℱ k] (fun ω => heatDensity w (S k ω - x)) ∧
      ∀ ω, ‖heatDensity w (S k ω - x)‖ ≤ 1 / √w :=
  ⟨(continuous_heatDensity hw).comp_stronglyMeasurable
    ((h.adapted k hk).sub stronglyMeasurable_const), fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (heatDensity_pos hw _)]
      exact heatDensity_le w _⟩

omit [IsProbabilityMeasure μ] in
theorem integrable_weight_mul (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k ≤ K) {w : ℝ}
    (hw : 0 < w) (x : ℝ) {η : Ω → ℝ} (hη : Integrable η μ) :
    Integrable (fun ω => heatDensity w (S k ω - x) * η ω) μ := by
  obtain ⟨h1, h2⟩ := h.weight hk hw x
  have h3 : Integrable (fun ω => η ω • heatDensity w (S k ω - x)) μ :=
    hη.smul_bdd _ (h1.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ h2)
  exact h3.congr (ae_of_all _ fun ω => by simp only [smul_eq_mul, mul_comm])

 
theorem integral_callHeat_step_le (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k < K) {w r : ℝ}
    (hw : 0 < w) (hr : 0 ≤ r) (x : ℝ) :
    ∫ ω, callHeat w (S (k + 1) ω - x) ∂μ + (∫ ω, heatDensity w (S k ω - x) * (r - v k ω) ∂μ) / 2 ≤
      ∫ ω, callHeat (w + r) (S k ω - x) ∂μ + b / w * ∫ ω, v k ω ∂μ + r ^ 2 / (w * √w) := by
  have h1 := (h.memLp_increment hk 1).integrable le_rfl
  have h2 := (h.memLp_increment hk 2).integrable_sq
  have h3 := h.integrable_variance hk
  obtain ⟨hHm, hHb⟩ := h.weight hk.le hw x
  have h4 : μ[fun ω => (S (k + 1) ω - S k ω) ^ 2 - v k ω | ℱ k] =ᵐ[μ] 0 := by
    have h5 := condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted_variance k hk) h3
    filter_upwards [condExp_sub h2 h3 (ℱ k), h.variance k hk] with ω h6 h7
    refine h6.trans ?_
    rw [Pi.sub_apply, h7, h5, sub_self, Pi.zero_apply]
  have hΦ : StronglyMeasurable[ℱ k] fun ω => stdCDF ((S k ω - x) / √w) :=
    (continuous_stdCDF.comp (continuous_id.div_const √w)).comp_stronglyMeasurable
      ((h.adapted k hk.le).sub stronglyMeasurable_const)
  obtain ⟨hi1, hz1⟩ := integral_mul_eq_zero_of_condExp (ℱ.le k) hΦ (C := 1)
    (fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (stdCDF_pos _)]
      exact (stdCDF_lt_one _).le) h1 (h.centred k hk)
  obtain ⟨hi2, hz2⟩ := integral_mul_eq_zero_of_condExp (ℱ.le k) hHm hHb (h2.sub h3) h4
  have hA := integrable_callHeat (h.integrable_value hk) hw x
  have hC := integrable_callHeat (h.integrable_value hk.le) (by linarith : 0 < w + r) x
  have hV : Integrable (fun ω => heatDensity w (S k ω - x) * (r - v k ω)) μ :=
    h.integrable_weight_mul hk.le hw x ((integrable_const r).sub h3)
  have hL : Integrable (fun ω => heatDensity w (S k ω - x) * (r - v k ω) / 2) μ := hV.div_const 2
  have hR : Integrable (fun ω => ((S (k + 1) ω - S k ω) ^ 2 - v k ω) * heatDensity w (S k ω - x) /
    2) μ := hi2.div_const 2
  have hz2' : ∫ ω, ((S (k + 1) ω - S k ω) ^ 2 - v k ω) * heatDensity w (S k ω - x) ∂μ = 0 := hz2
  have hS : Integrable (fun ω => b / w * (S (k + 1) ω - S k ω) ^ 2) μ := h2.const_mul (b / w)
  have hc1 : Integrable (fun ω => callHeat (w + r) (S k ω - x) +
    (S (k + 1) ω - S k ω) * stdCDF ((S k ω - x) / √w)) μ := hC.add hi1
  have hc2 : Integrable (fun ω => callHeat (w + r) (S k ω - x) +
    (S (k + 1) ω - S k ω) * stdCDF ((S k ω - x) / √w) + b / w * (S (k + 1) ω - S k ω) ^ 2) μ :=
    hc1.add hS
  have hc3 : Integrable (fun ω => callHeat (w + r) (S k ω - x) +
    (S (k + 1) ω - S k ω) * stdCDF ((S k ω - x) / √w) + b / w * (S (k + 1) ω - S k ω) ^ 2 +
      r ^ 2 / (w * √w)) μ := hc2.add (integrable_const _)
  have h7 : ∫ ω, (callHeat w (S (k + 1) ω - x) + heatDensity w (S k ω - x) * (r - v k ω) / 2) ∂μ ≤
      ∫ ω, (callHeat (w + r) (S k ω - x) + (S (k + 1) ω - S k ω) * stdCDF ((S k ω - x) / √w) +
        b / w * (S (k + 1) ω - S k ω) ^ 2 + r ^ 2 / (w * √w) +
          ((S (k + 1) ω - S k ω) ^ 2 - v k ω) * heatDensity w (S k ω - x) / 2) ∂μ := by
    refine integral_mono_ae (hA.add hL) (hc3.add hR) ?_
    filter_upwards [h.bound k hk] with ω hω
    have h5 := callHeat_step_le hw hr (S k ω - x) (S (k + 1) ω - S k ω)
    rw [show S k ω - x + (S (k + 1) ω - S k ω) = S (k + 1) ω - x by ring] at h5
    have h6 : |S (k + 1) ω - S k ω| ^ 3 / w ≤ b / w * (S (k + 1) ω - S k ω) ^ 2 := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hw.le
      rw [pow_succ', sq_abs]
      exact mul_le_mul_of_nonneg_right hω (sq_nonneg _)
    linear_combination h5 + h6
  rw [integral_add hA hL, integral_add hc3 hR, integral_add hc2 (integrable_const _),
    integral_add hc1 hS, integral_add hC hi1, integral_const, probReal_univ, one_smul,
    integral_div, integral_div, hz1, hz2', integral_const_mul, h.integral_variance hk] at h7
  linarith

 
theorem integral_callHeat_row_le (h : MartingaleRow μ ℱ S v b K) (hb : 0 ≤ b) (hq : 0 < q)
    (hg : ∀ k, 0 ≤ g k) (x : ℝ) {i : ℕ} (hi : i ≤ K) :
    ∫ ω, callHeat (q + ∑ j ∈ Ico i K, g j) (S i ω - x) ∂μ +
        ∑ k ∈ range i, (∫ ω, heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) *
          (g k - v k ω) ∂μ) / 2 ≤
      callHeat (q + ∑ j ∈ range K, g j) (-x) +
        ∑ k ∈ range i, (b / q * ∫ ω, v k ω ∂μ + g k ^ 2 / (q * √q)) := by
  have hrest (i : ℕ) : 0 ≤ ∑ j ∈ Ico i K, g j := sum_nonneg fun j _ => hg j
  induction i with
  | zero =>
    have h1 : ∫ ω, callHeat (q + ∑ j ∈ Ico 0 K, g j) (S 0 ω - x) ∂μ =
        callHeat (q + ∑ j ∈ range K, g j) (-x) := by
      rw [← range_eq_Ico, integral_congr_ae (g := fun _ => callHeat (q + ∑ j ∈ range K, g j) (-x))
        (h.start.mono fun ω hω => by simp only [hω, zero_sub])]
      simp
    rw [h1]
    simp
  | succ i ih =>
    have hik : i < K := hi
    have h1 := ih hik.le
    have hw : 0 < q + ∑ j ∈ Ico (i + 1) K, g j := by linarith [hrest (i + 1)]
    have h2 := h.integral_callHeat_step_le hik hw (hg i) x
    rw [show q + ∑ j ∈ Ico (i + 1) K, g j + g i = q + ∑ j ∈ Ico i K, g j by
      rw [sum_eq_sum_Ico_succ_bot hik]; ring] at h2
    have hqw : q ≤ q + ∑ j ∈ Ico (i + 1) K, g j := by linarith [hrest (i + 1)]
    have hsq : 0 < √q := Real.sqrt_pos.2 hq
    have h3 : b / (q + ∑ j ∈ Ico (i + 1) K, g j) * ∫ ω, v i ω ∂μ ≤ b / q * ∫ ω, v i ω ∂μ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hb hq hqw)
        (integral_nonneg_of_ae (h.variance_nonneg hik))
    have h4 : g i ^ 2 / ((q + ∑ j ∈ Ico (i + 1) K, g j) * √(q + ∑ j ∈ Ico (i + 1) K, g j)) ≤
        g i ^ 2 / (q * √q) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul hqw (Real.sqrt_le_sqrt hqw) hsq.le hw.le)
    rw [sum_range_succ, sum_range_succ]
    linarith



theorem integral_callHeat_terminal_le (h : MartingaleRow μ ℱ S v b K) (hb : 0 ≤ b) (hq : 0 < q)
    (hg : ∀ k, 0 ≤ g k) (hei : ∀ k < K, Integrable (e k) μ) (he0 : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ e k ω)
    (he : ∀ k < K, ∀ᵐ ω ∂μ, v k ω ≤ g k + e k ω) (x : ℝ) :
    ∫ ω, callHeat q (S K ω - x) ∂μ ≤ callHeat (q + ∑ j ∈ range K, g j) (-x) +
      ∑ k ∈ range K, (b / q * ∫ ω, v k ω ∂μ + g k ^ 2 / (q * √q)) +
        1 / √q * ∑ k ∈ range K, ∫ ω, e k ω ∂μ := by
  have h1 := h.integral_callHeat_row_le hb hq hg x le_rfl
  rw [Ico_self, sum_empty, add_zero] at h1
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have h2 : -(1 / √q * ∑ k ∈ range K, ∫ ω, e k ω ∂μ) ≤
      ∑ k ∈ range K, (∫ ω, heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) *
        (g k - v k ω) ∂μ) / 2 := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.1 hk
    have hrest : 0 ≤ ∑ j ∈ Ico (k + 1) K, g j := sum_nonneg fun j _ => hg j
    have hw : 0 < q + ∑ j ∈ Ico (k + 1) K, g j := by linarith
    have hE : 0 ≤ ∫ ω, e k ω ∂μ := integral_nonneg_of_ae (he0 k hk')
    have h3 : ∫ ω, -(1 / √q * e k ω) ∂μ ≤ ∫ ω, heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j)
        (S k ω - x) * (g k - v k ω) ∂μ := by
      refine integral_mono_ae ((hei k hk').const_mul _).neg (h.integrable_weight_mul hk'.le hw x
        ((integrable_const _).sub (h.integrable_variance hk'))) ?_
      filter_upwards [he0 k hk', he k hk'] with ω h4 h5
      have h6 := heatDensity_pos hw (S k ω - x)
      have h7 : heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) ≤ 1 / √q :=
        (heatDensity_le _ _).trans (one_div_le_one_div_of_le hsq (Real.sqrt_le_sqrt (by linarith)))
      have h8 := mul_le_mul_of_nonneg_right h7 h4
      nlinarith
    rw [integral_neg, integral_const_mul] at h3
    have h9 : 0 ≤ 1 / √q * ∫ ω, e k ω ∂μ := by positivity
    linarith
  linarith

 
private theorem sum_late_gain_le {M δ : ℝ} (hg : ∀ k, 0 ≤ g k) (hM : ∀ k, g k ≤ M) (hδ : 0 ≤ δ)
    (K : ℕ) : ∑ k ∈ range K, (if ∑ j ∈ Ico (k + 1) K, g j < δ then g k else 0) ≤ δ + M := by
  have hrest (i : ℕ) : 0 ≤ ∑ j ∈ Ico i K, g j := sum_nonneg fun j _ => hg j
  have hM0 : 0 ≤ M := (hg 0).trans (hM 0)
  have h1 : ∀ k ∈ range K, (if ∑ j ∈ Ico (k + 1) K, g j < δ then g k else 0) ≤
      min (∑ j ∈ Ico k K, g j) (δ + M) - min (∑ j ∈ Ico (k + 1) K, g j) (δ + M) := fun k hk => by
    have h2 := sum_eq_sum_Ico_succ_bot (mem_range.1 hk) g
    have h3 := hM k
    have h4 := hg k
    split_ifs with h5
    · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      linarith
    · exact sub_nonneg.2 (min_le_min_right _ (by linarith))
  refine (sum_le_sum h1).trans ?_
  rw [sum_range_sub' (fun k => min (∑ j ∈ Ico k K, g j) (δ + M))]
  have h2 : 0 ≤ min (∑ j ∈ Ico K K, g j) (δ + M) := le_min (hrest K) (by linarith)
  exact (sub_le_self _ h2).trans (min_le_right _ _)





theorem sum_gain_sub_variance_le (h : MartingaleRow μ ℱ S v b K) (hb : 0 ≤ b) (hq : 0 < q)
    (hg : ∀ k, 0 ≤ g k) {M : ℝ} (hM : ∀ k, g k ≤ M) (hei : ∀ k < K, Integrable (e k) μ)
    (he0 : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ e k ω) (he : ∀ k < K, ∀ᵐ ω ∂μ, v k ω ≤ g k + e k ω) (x : ℝ)
    {A δ R C : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hR : q + ∑ j ∈ range K, g j ≤ R)
    (hC : ∀ k < K, ∫ ω, (S k ω - x) ^ 2 ∂μ ≤ C) :
    ∑ k ∈ range K, (g k - ∫ ω, v k ω ∂μ) ≤
      2 * (√R / stdPDF (A / √δ)) * (callHeat (q + ∑ j ∈ range K, g j) (-x) -
        ∫ ω, callHeat q (S K ω - x) ∂μ +
          ∑ k ∈ range K, (b / q * ∫ ω, v k ω ∂μ + g k ^ 2 / (q * √q)) +
            1 / √q * ∑ k ∈ range K, ∫ ω, e k ω ∂μ) +
        C / A ^ 2 * ∑ k ∈ range K, g k + (δ + M) := by
  have hrest (i : ℕ) : 0 ≤ ∑ j ∈ Ico i K, g j := sum_nonneg fun j _ => hg j
  have hw (k : ℕ) : 0 < q + ∑ j ∈ Ico (k + 1) K, g j := by linarith [hrest (k + 1)]
  have hR0 : 0 < R := by
    have h1 : 0 ≤ ∑ j ∈ range K, g j := sum_nonneg fun j _ => hg j
    linarith
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  set κ : ℝ := stdPDF (A / √δ) / √R with hκ
  have hκ0 : 0 < κ := div_pos (stdPDF_pos _) (Real.sqrt_pos.2 hR0)
  have hE0 (k : ℕ) (hk : k < K) : 0 ≤ ∫ ω, e k ω ∂μ := integral_nonneg_of_ae (he0 k hk)
  have h1 := h.integral_callHeat_row_le hb hq hg x le_rfl
  rw [Ico_self, sum_empty, add_zero] at h1
  have hstep : ∀ k ∈ range K, g k - ∫ ω, v k ω ∂μ ≤
      1 / κ * (∫ ω, heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) * (g k - v k ω) ∂μ +
        1 / √q * ∫ ω, e k ω ∂μ) + C / A ^ 2 * g k +
          (if ∑ j ∈ Ico (k + 1) K, g j < δ then g k else 0) := fun k hk => by
    have hk' := mem_range.1 hk
    have hvi := h.integrable_variance hk'
    have hSi : Integrable (fun ω => (S k ω - x) ^ 2) μ := by
      have h2 : Integrable (fun ω => (S k ω) ^ 2) μ := by
        have h3 (i : ℕ) (hi : i ≤ K) : MemLp (S i) 2 μ := by
          induction i with
          | zero => exact (memLp_congr_ae h.start).2 (MemLp.zero' (p := 2))
          | succ i ih =>
            exact MemLp.ae_eq (ae_of_all _ fun ω => add_sub_cancel (S i ω) (S (i + 1) ω))
              ((ih (Nat.le_of_succ_le hi)).add (h.memLp_increment hi 2))
        exact (h3 k hk'.le).integrable_sq
      have h3 := (h2.sub ((h.integrable_value hk'.le).const_mul (2 * x))).add
        (integrable_const (x ^ 2))
      refine h3.congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hi1 : Integrable (fun ω => heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) *
        (g k - v k ω)) μ :=
      h.integrable_weight_mul hk'.le (hw k) x ((integrable_const (g k)).sub hvi)
    have hi2 : Integrable (fun ω => 1 / √q * e k ω) μ := (hei k hk').const_mul _
    have hi3 : Integrable (fun ω => 1 / κ * (heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j)
        (S k ω - x) * (g k - v k ω) + 1 / √q * e k ω)) μ := (hi1.add hi2).const_mul _
    have hi4 : Integrable (fun ω => g k / A ^ 2 * (S k ω - x) ^ 2) μ := hSi.const_mul _
    have hi5 : Integrable (fun ω => 1 / κ * (heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j)
        (S k ω - x) * (g k - v k ω) + 1 / √q * e k ω) + g k / A ^ 2 * (S k ω - x) ^ 2) μ :=
      hi3.add hi4
    have h2 : ∫ ω, (g k - v k ω) ∂μ ≤ ∫ ω, (1 / κ * (heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j)
        (S k ω - x) * (g k - v k ω) + 1 / √q * e k ω) + g k / A ^ 2 * (S k ω - x) ^ 2 +
          (if ∑ j ∈ Ico (k + 1) K, g j < δ then g k else 0)) ∂μ := by
      refine integral_mono_ae ((integrable_const (g k)).sub hvi)
        (hi5.add (integrable_const _)) ?_
      filter_upwards [he0 k hk', he k hk', h.variance_nonneg hk'] with ω h3 h4 h5
      have h5' : 0 ≤ v k ω := h5
      have h6 := heatDensity_pos (hw k) (S k ω - x)
      have h7 : heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) ≤ 1 / √q :=
        (heatDensity_le _ _).trans
          (one_div_le_one_div_of_le hsq (Real.sqrt_le_sqrt (by linarith [hrest (k + 1)])))
      have h8 := mul_le_mul_of_nonneg_right h7 h3
      have h9 : 0 ≤ g k - v k ω + e k ω := by linarith
      have h10 : heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) * (g k - v k ω + e k ω) ≤
          heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) * (g k - v k ω) +
            1 / √q * e k ω := by
        rw [mul_add]
        linarith
      have h11 : 0 ≤ heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) * (g k - v k ω) +
          1 / √q * e k ω := (mul_nonneg h6.le h9).trans h10
      have h12 : 0 ≤ 1 / κ * (heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) *
          (g k - v k ω) + 1 / √q * e k ω) := mul_nonneg (by positivity) h11
      have h13 : 0 ≤ g k / A ^ 2 * (S k ω - x) ^ 2 :=
        mul_nonneg (div_nonneg (hg k) (sq_nonneg A)) (sq_nonneg _)
      split_ifs with h14
      · linarith
      · rw [add_zero]
        rcases le_or_gt |S k ω - x| A with h15 | h15
        · have h16 : κ ≤ heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) := by
            refine le_heatDensity hδ (by linarith [not_lt.1 h14]) (le_trans ?_ hR) h15
            rw [range_eq_Ico]
            exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
              (Ico_subset_Ico_left (Nat.zero_le _)) fun j _ _ => hg j)
          have h17 := (mul_le_mul_of_nonneg_right h16 h9).trans h10
          have h18 : g k - v k ω + e k ω ≤ 1 / κ * (heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j)
              (S k ω - x) * (g k - v k ω) + 1 / √q * e k ω) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ0, mul_comm]
            exact h17
          linarith
        · have h16 : 1 ≤ (S k ω - x) ^ 2 / A ^ 2 := by
            rw [one_le_div (by positivity), ← sq_abs (S k ω - x)]
            exact pow_le_pow_left₀ hA.le h15.le 2
          have h17 := mul_le_mul_of_nonneg_left h16 (hg k)
          have h18 : g k / A ^ 2 * (S k ω - x) ^ 2 = g k * ((S k ω - x) ^ 2 / A ^ 2) := by ring
          rw [h18]
          linarith
    rw [integral_sub (integrable_const _) hvi, integral_add hi5 (integrable_const _),
      integral_add hi3 hi4, integral_const_mul, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    have h3 : g k / A ^ 2 * ∫ ω, (S k ω - x) ^ 2 ∂μ ≤ C / A ^ 2 * g k := by
      have h4 := mul_le_mul_of_nonneg_left (hC k hk') (div_nonneg (hg k) (sq_nonneg A))
      refine h4.trans (le_of_eq ?_)
      ring
    linarith
  have h2 := sum_le_sum hstep
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at h2
  have h3 := sum_late_gain_le hg hM hδ.le K
  have h4 : 0 ≤ 1 / √q * ∑ k ∈ range K, ∫ ω, e k ω ∂μ :=
    mul_nonneg (by positivity) (sum_nonneg fun k hk => hE0 k (mem_range.1 hk))
  rw [← sum_div] at h1
  have h5 : 1 / κ * (∑ k ∈ range K, ∫ ω, heatDensity (q + ∑ j ∈ Ico (k + 1) K, g j) (S k ω - x) *
      (g k - v k ω) ∂μ + 1 / √q * ∑ k ∈ range K, ∫ ω, e k ω ∂μ) ≤
      1 / κ * (2 * (callHeat (q + ∑ j ∈ range K, g j) (-x) - ∫ ω, callHeat q (S K ω - x) ∂μ +
        ∑ k ∈ range K, (b / q * ∫ ω, v k ω ∂μ + g k ^ 2 / (q * √q)) +
          1 / √q * ∑ k ∈ range K, ∫ ω, e k ω ∂μ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : 1 / κ = √R / stdPDF (A / √δ) := by rw [hκ, one_div_div]
  rw [h6] at h2 h5
  linarith

end MartingaleRow

end CovarianceLoss.GaussianInterval
