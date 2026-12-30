import CovarianceLoss.GaussianInterval.RowSumCLT
import CovarianceLoss.SpectralCollapse.EventLimsup
import CovarianceLoss.SpectralCollapse.StepCoverage










namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

namespace StepWeights

 
noncomputable def drawWeight (w : StepWeights) (n k : ℕ) : ℝ :=
  w k * ∏ j ∈ Ico (k + 1) n, (1 - w j)

theorem drawWeight_succ (w : StepWeights) {n k : ℕ} (hk : k < n) :
    w.drawWeight (n + 1) k = (1 - w n) * w.drawWeight n k := by
  rw [drawWeight, drawWeight, prod_Ico_succ_top (Nat.succ_le_of_lt hk)]
  ring

theorem drawWeight_self (w : StepWeights) (n : ℕ) : w.drawWeight (n + 1) n = w n := by
  simp [drawWeight]

theorem tailProd_mem (w : StepWeights) (m n : ℕ) :
    0 ≤ ∏ j ∈ Ico m n, (1 - w j) ∧ ∏ j ∈ Ico m n, (1 - w j) ≤ 1 :=
  ⟨prod_nonneg fun i _ => sub_nonneg.2 (w.le_one i),
    prod_le_one₀ (fun i _ => sub_nonneg.2 (w.le_one i)) fun i _ => sub_le_self _ (w.nonneg i)⟩

theorem drawWeight_nonneg (w : StepWeights) (n k : ℕ) : 0 ≤ w.drawWeight n k :=
  mul_nonneg (w.nonneg k) (w.tailProd_mem _ _).1

 
theorem sum_drawWeight_sq (w : StepWeights) (n : ℕ) :
    ∑ k ∈ range n, w.drawWeight n k ^ 2 = w.sampleFactor n := by
  induction n with
  | zero => simp [sampleFactor_zero]
  | succ n ih =>
    rw [sum_range_succ, drawWeight_self, sampleFactor_succ, ← ih, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [w.drawWeight_succ (mem_range.1 hk), mul_pow]

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)

 
theorem sampleMean_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀) (p : H)
    (n : ℕ) (ω : ℕ → E) :
    w.sampleMean Q₀ Φ n ω - p = w.biasFactor n • (∫ z, Φ z ∂Q₀ - p) +
      ∑ k ∈ range n, w.drawWeight n k • (Φ (ω k) - p) := by
  induction n with
  | zero => simp [sampleMean_zero, biasFactor]
  | succ n ih =>
    have h1 : ∑ k ∈ range n, w.drawWeight (n + 1) k • (Φ (ω k) - p) =
        (1 - w n) • ∑ k ∈ range n, w.drawWeight n k • (Φ (ω k) - p) := by
      rw [smul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [w.drawWeight_succ (mem_range.1 hk), mul_smul]
    have h2 : (1 - w n) • w.sampleMean Q₀ Φ n ω + w n • Φ (ω n) - p =
        (1 - w n) • (w.sampleMean Q₀ Φ n ω - p) + w n • (Φ (ω n) - p) := by module
    rw [w.sampleMean_succ Q₀ hΦ h0, sum_range_succ, drawWeight_self, biasFactor_succ, h1, h2, ih]
    module



def IsSamplingRegular : Prop :=
  ∃ m : ℕ → ℝ, (∀ n, ∀ k < n, w.drawWeight n k ≤ m n) ∧
    Tendsto (fun n => (√(w.sampleFactor n))⁻¹ * m n) atTop (𝓝 0)

variable {w}

 
theorem sampleFactor_pos {k n : ℕ} (hk : 0 < w k) (hn : k < n) : 0 < w.sampleFactor n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sampleFactor_succ]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (w.sampleFactor_mem k).1)
      (pow_pos hk 2)
  | succ n _ ih =>
    rw [sampleFactor_succ]
    rcases (w.le_one n).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (sub_pos.2 h) 2) ih) (sq_nonneg _)
    · rw [h]
      norm_num

theorem IsRegular.exists_pos (h : w.IsRegular) (n : ℕ) : ∃ k, n ≤ k ∧ 0 < w k := by
  by_contra hc
  push Not at hc
  refine (h.pos n).ne' ?_
  rw [tailSum]
  refine (tsum_congr fun k => ?_).trans tsum_zero
  rw [le_antisymm (hc (n + k) (Nat.le_add_right _ _)) (w.nonneg _), zero_pow two_ne_zero]

theorem IsSamplingRegular.tendsto_drawWeight (h : w.IsSamplingRegular) (k : ℕ) :
    Tendsto (fun n => (√(w.sampleFactor n))⁻¹ * w.drawWeight n k) atTop (𝓝 0) := by
  obtain ⟨m, hm, hm0⟩ := h
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (w.drawWeight_nonneg n k)) ?_ hm0
  filter_upwards [eventually_gt_atTop k] with n hn
  exact mul_le_mul_of_nonneg_left (hm n k hn) (inv_nonneg.2 (Real.sqrt_nonneg _))

 
theorem IsSamplingRegular.tendsto_bias (h : w.IsSamplingRegular) {k : ℕ} (hk : 0 < w k) :
    Tendsto (fun n => (√(w.sampleFactor n))⁻¹ * w.biasFactor n) atTop (𝓝 0) := by
  have h1 := (h.tendsto_drawWeight k).const_mul (w.biasFactor (k + 1) / w k)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have h2 : w.biasFactor n = w.biasFactor (k + 1) * ∏ j ∈ Ico (k + 1) n, (1 - w j) :=
    (prod_range_mul_prod_Ico _ (Nat.succ_le_of_lt hn)).symm
  rw [h2, drawWeight]
  field_simp



theorem IsSamplingRegular.tendsto_sampleFactor (h : w.IsSamplingRegular) (hr : w.IsRegular) :
    Tendsto w.sampleFactor atTop (𝓝 0) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp hr.summable.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun n => Real.sqrt_sq (w.nonneg n)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (w.sampleFactor_mem n).1, fun a ha => ?_⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hw0.eventually_le_const (half_pos ha))
  obtain ⟨k, hk, hk0⟩ := hr.exists_pos m
  have h1 (n : ℕ) (hn : k + 1 ≤ n) :
      w.sampleFactor n ≤ a / 2 + ∏ j ∈ Ico (k + 1) n, (1 - w j) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using (w.sampleFactor_mem (k + 1)).2.trans (by linarith)
    | succ n hn ih =>
      rw [sampleFactor_succ, prod_Ico_succ_top hn]
      have h2 := w.nonneg n
      have h3 := w.le_one n
      have h4 := hm n (by lia)
      have h5 := (w.sampleFactor_mem n).1
      have h6 : (1 - w n) ^ 2 * w.sampleFactor n ≤ (1 - w n) * w.sampleFactor n := by
        nlinarith [mul_nonneg (mul_nonneg h2 (sub_nonneg.2 h3)) h5]
      have h7 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h3)
      nlinarith [mul_le_mul_of_nonneg_left h4 h2]
  have h2 : Tendsto (fun n => a / 2 + (w k)⁻¹ * ((√(w.sampleFactor n))⁻¹ * w.drawWeight n k)) atTop
      (𝓝 (a / 2)) := by
    simpa using (((h.tendsto_drawWeight k).const_mul (w k)⁻¹).const_add (a / 2))
  filter_upwards [h2.eventually_lt_const (half_lt_self ha), eventually_ge_atTop (k + 1)]
    with n hn hn'
  refine (h1 n hn').trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) hn)
  have h3 : 1 ≤ (√(w.sampleFactor n))⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.2 (sampleFactor_pos hk0 hn'))).2
      (Real.sqrt_le_one.2 (w.sampleFactor_mem n).2)
  have h4 := (w.tailProd_mem (k + 1) n).1
  rw [drawWeight, show (w k)⁻¹ * ((√(w.sampleFactor n))⁻¹ *
    (w k * ∏ j ∈ Ico (k + 1) n, (1 - w j))) = (√(w.sampleFactor n))⁻¹ *
      ∏ j ∈ Ico (k + 1) n, (1 - w j) by field_simp]
  exact le_mul_of_one_le_left h4 h3

variable (w) (P : Measure E)

 
noncomputable def rescaledLaw (r : ℝ) (f : E → ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ => P).map fun ω => r * (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)

 
noncomputable def sampleLaw (f : E → ℝ) (n : ℕ) : Measure ℝ :=
  w.rescaledLaw Q₀ P (√(w.sampleFactor n))⁻¹ f n

variable [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}

omit [IsProbabilityMeasure Q₀] in
theorem measurable_sampleMean (hf : Measurable f) (n : ℕ) :
    Measurable (w.sampleMean Q₀ f n) :=
  (hf.stronglyMeasurable.integral_kernel (κ := w.opinion Q₀ n)).measurable.comp
    (measurable_samplePrefix n)

omit [IsProbabilityMeasure Q₀] in
theorem isProbabilityMeasure_rescaledLaw (r : ℝ) (hf : Measurable f) (n : ℕ) :
    IsProbabilityMeasure (w.rescaledLaw Q₀ P r f n) := by
  have := w.measurable_sampleMean Q₀ hf n
  unfold rescaledLaw
  infer_instance

omit [IsProbabilityMeasure Q₀] in
theorem isProbabilityMeasure_sampleLaw (hf : Measurable f) (n : ℕ) :
    IsProbabilityMeasure (w.sampleLaw Q₀ P f n) :=
  w.isProbabilityMeasure_rescaledLaw Q₀ P _ hf n

variable {w}



theorem tendsto_charFun_scaled {r m : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hm : ∀ n, ∀ k < n, w.drawWeight n k ≤ m n) (hrm : Tendsto (fun n => r n * m n) atTop (𝓝 0))
    (hrβ : Tendsto (fun n => r n * w.biasFactor n) atTop (𝓝 0)) {τ : ℝ≥0}
    (hrs : Tendsto (fun n => r n ^ 2 * w.sampleFactor n) atTop (𝓝 τ)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0} (hv : (v : ℝ) = featureVariance P f) (t : ℝ) :
    Tendsto (fun n => charFun (w.rescaledLaw Q₀ P (r n) f n) t) atTop
      (𝓝 (charFun (gaussianReal 0 (τ * v)) t)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = ∫ y, f y ∂P := ⟨_, rfl⟩
  set b : ℕ → ℝ := fun n => r n * m n * (2 * B) with hb
  have hblim : Tendsto b atTop (𝓝 0) := by simpa using hrm.mul_const (2 * B)
  set ζ : ∀ n, Fin n → E → ℝ := fun n i y => r n * w.drawWeight n i * (f y - p) with hζ
  have hpB : |p| ≤ B := hp ▸ abs_integral_le_of_bound hB
  have hζm (n : ℕ) (i : Fin n) : Measurable (ζ n i) := (hf.sub_const p).const_mul _
  have hζb (n : ℕ) (i : Fin n) (y : E) : |ζ n i y| ≤ b n := by
    simp only [hζ, hb]
    rw [abs_mul, abs_mul, abs_of_nonneg (hr n), abs_of_nonneg (w.drawWeight_nonneg n i)]
    have h1 : |f y - p| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB y])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hm n i i.2) (hr n)) h1 (abs_nonneg _)
      (mul_nonneg (hr n) ((w.drawWeight_nonneg n i).trans (hm n i i.2)))
  have hb0 (n : ℕ) (i : Fin n) : 0 ≤ b n :=
    (abs_nonneg _).trans (hζb n i P.nonempty_of_neZero.some)
  have hζL (n : ℕ) (i : Fin n) (q : ℝ≥0∞) : MemLp (ζ n i) q P :=
    MemLp.of_bound (hζm n i).aestronglyMeasurable (b n)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hζb n i y)
  have hsq (n : ℕ) (i : Fin n) : ∫ y, ζ n i y ^ 2 ∂P ≤ b n ^ 2 := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => ζ n i y ^ 2)
      (C := b n ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hζb n i y) 2)
    rw [probReal_univ, mul_one] at h1
    exact (Real.le_norm_self _).trans h1
  have hfi : MemLp f 2 P := memLp_of_bound hf hB
  have hmean0 : ∫ y, (f y - p) ∂P = 0 := by
    rw [integral_sub (hfi.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, hp, sub_self]
  have hvar0 : ∫ y, (f y - p) ^ 2 ∂P = v := by
    rw [hv, featureVariance_eq hfi, ← hp]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Real.norm_eq_abs, sq_abs])
  have hrow := tendsto_rowSum_gaussianReal (Q := fun n (_ : Fin n) => P) (Z := ζ)
    (c := fun n => b n + b n ^ 2) (v := τ * v) hζm (fun n i => hζL n i 3)
    (by simpa using hblim.add (hblim.pow 2))
    (Eventually.of_forall fun n i => by simp only [hζ, integral_const_mul, hmean0, mul_zero])
    (Eventually.of_forall fun n i => (hsq n i).trans (le_add_of_nonneg_left (hb0 n i)))
    (Eventually.of_forall fun n i => by
      have h1 : ∫ y, |ζ n i y| ^ 3 ∂P ≤ ∫ y, b n * ζ n i y ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
          ((hζL n i 2).integrable_sq.const_mul _) (ae_of_all _ fun y => ?_)
        simp only
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hζb n i y) (sq_nonneg _)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => sq_nonneg _))
      linarith [sq_nonneg (b n)])
    (by
      rw [NNReal.coe_mul]
      refine (hrs.mul_const (v : ℝ)).congr fun n => ?_
      simp only [hζ, mul_pow, integral_const_mul, hvar0]
      rw [Fin.sum_univ_eq_sum_range (fun i => r n ^ 2 * w.drawWeight n i ^ 2 * v) n,
        ← sum_mul, ← mul_sum, sum_drawWeight_sq])
  have hrow' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hrow t
  simp only [Measure.coe_toProbabilityMeasure] at hrow'
  set c : ℕ → ℝ := fun n => r n * w.biasFactor n * (∫ z, f z ∂Q₀ - p) with hc
  have hclim : Tendsto c atTop (𝓝 0) := by simpa using hrβ.mul_const (∫ z, f z ∂Q₀ - p)
  have hlaw (n : ℕ) : w.rescaledLaw Q₀ P (r n) f n =
      ((Measure.pi fun _ : Fin n => P).map fun x => ∑ i, ζ n i (x i)).map (· + c n) := by
    have h0 : Measurable fun x : Fin n → E => ∑ i, ζ n i (x i) :=
      Finset.measurable_fun_sum _ fun i _ => (hζm n i).comp (measurable_pi_apply i)
    have h1 : Measurable ((· + c n) ∘ fun x : Fin n → E => ∑ i, ζ n i (x i)) :=
      (measurable_id.add_const (c n)).comp h0
    rw [Measure.map_map (by fun_prop) h0, ← map_samplePrefix P n,
      Measure.map_map h1 (measurable_samplePrefix n), rescaledLaw]
    congr 1
    funext ω
    have h3 : ∑ i, ζ n i (samplePrefix n ω i) = ∑ i ∈ range n,
        r n * w.drawWeight n i * (f (ω i) - p) :=
      Fin.sum_univ_eq_sum_range (fun i => r n * w.drawWeight n i * (f (ω i) - p)) n
    change _ = ∑ i, ζ n i (samplePrefix n ω i) + c n
    rw [h3, ← hp, w.sampleMean_sub_eq Q₀ hf.stronglyMeasurable
      ((memLp_of_bound hf hB).integrable one_le_two), mul_add, mul_sum, add_comm]
    simp only [hc, smul_eq_mul]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  have hphase : Tendsto (fun n => Complex.exp (((c n * t : ℝ) : ℂ) * Complex.I)) atTop (𝓝 1) := by
    have h1 : Continuous fun s : ℝ => Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) := by fun_prop
    have h2 := (h1.tendsto 0).comp hclim
    simpa [Function.comp_def] using h2
  have h1 := hrow'.mul hphase
  rw [mul_one] at h1
  refine h1.congr fun n => ?_
  rw [hlaw, charFun_map_add_const]
  congr 2
  simp [mul_comm]

 
theorem tendsto_rescaledLaw {r m : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hm : ∀ n, ∀ k < n, w.drawWeight n k ≤ m n) (hrm : Tendsto (fun n => r n * m n) atTop (𝓝 0))
    (hrβ : Tendsto (fun n => r n * w.biasFactor n) atTop (𝓝 0)) {τ : ℝ≥0}
    (hrs : Tendsto (fun n => r n ^ 2 * w.sampleFactor n) atTop (𝓝 τ)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0} (hv : (v : ℝ) = featureVariance P f)
    [hi : ∀ n, IsProbabilityMeasure (w.rescaledLaw Q₀ P (r n) f n)] :
    Tendsto (fun n => (w.rescaledLaw Q₀ P (r n) f n).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (τ * v)).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  exact tendsto_charFun_scaled Q₀ P hr hm hrm hrβ hrs hf hB hv t



theorem IsSamplingRegular.tendsto_sampleLaw (h : w.IsSamplingRegular) {k : ℕ} (hk : 0 < w k)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0} (hv : (v : ℝ) = featureVariance P f)
    (t : ℝ) :
    Tendsto (fun n => charFun (w.sampleLaw Q₀ P f n) t) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
  have hβ := h.tendsto_bias hk
  obtain ⟨m, hm, hm0⟩ := h
  have h1 := tendsto_charFun_scaled Q₀ P (fun n => inv_nonneg.2 (Real.sqrt_nonneg _)) hm hm0 hβ
    (τ := 1) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      have h1 := sampleFactor_pos hk hn
      rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne', NNReal.coe_one]) hf hB hv t
  rwa [one_mul] at h1

 
theorem IsSamplingRegular.tendsto_toProbabilityMeasure (h : w.IsSamplingRegular) {k : ℕ}
    (hk : 0 < w k) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0}
    (hv : (v : ℝ) = featureVariance P f)
    [hi : ∀ n, IsProbabilityMeasure (w.sampleLaw Q₀ P f n)] :
    Tendsto (fun n => (w.sampleLaw Q₀ P f n).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  exact h.tendsto_sampleLaw Q₀ P hk hf hB hv t

end StepWeights

end CovarianceLoss.SpectralCollapse
