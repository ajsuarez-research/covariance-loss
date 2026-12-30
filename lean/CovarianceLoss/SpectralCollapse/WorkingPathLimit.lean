import CovarianceLoss.SpectralCollapse.RealizedVariation
import CovarianceLoss.SpectralCollapse.StepSchedules










namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

namespace StepWeights

section Tails

variable {w : StepWeights} {C τ c : ℝ}

theorem tendsto_mul_tailSum_of_tailFactor (hC : ∀ i, w i ≤ C / (i + 1))
    (h : Tendsto (fun n : ℕ => n * w.tailFactor n) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * w.tailSum n) atTop (𝓝 τ) := by
  have h1 : Tendsto (fun n : ℕ => n * w.tailFactor n - n * w.tailSum n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C ^ 4))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact abs_mul_tailFactor_sub_le hC hn
  have h2 := h.sub h1
  rw [sub_zero] at h2
  exact h2.congr fun n => by ring

 
theorem tendsto_mul_tailSum_of_mul (h : Tendsto (fun i : ℕ => (i : ℝ) * w i) atTop (𝓝 c)) :
    (∃ C, ∀ i, w i ≤ C / (i + 1)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * w.tailSum n) atTop (𝓝 (c ^ 2)) := by
  have hdiv : Tendsto (fun i : ℕ => (((i : ℝ) + 1) / i)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have h2 : (i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    field_simp
  have h1 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * w i) atTop (𝓝 c) := by
    have h2 := hdiv.mul h
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have h3 : (i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    rw [← mul_assoc, div_mul_cancel₀ _ h3]
  constructor
  · obtain ⟨C, hC⟩ := h1.bddAbove_range
    refine ⟨C, fun i => ?_⟩
    have h2 : (0 : ℝ) < i + 1 := by positivity
    rw [le_div_iff₀ h2, mul_comm]
    exact hC ⟨i, rfl⟩
  · have hp : Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ := by
      refine ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr
        fun k => ?_
      push_cast
      rw [one_div]
    have h2 : Tendsto (fun K : ℕ => (K : ℝ) * ∑' k : ℕ, ((((K + k : ℕ) : ℝ) + 1) ^ 2)⁻¹) atTop
        (𝓝 1) := by
      refine (tendsto_mul_tsum_inv_sq (a := 0) le_rfl).congr fun K => ?_
      congr 1
      refine tsum_congr fun k => ?_
      push_cast
      ring_nf
    have h3 := (tendsto_mul_tsum_weighted (p := fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹)
      (fun k => by positivity) hp h2 (h1.pow 2)).2
    rw [one_mul] at h3
    refine h3.congr fun K => ?_
    rw [tailSum]
    congr 1
    refine tsum_congr fun k => ?_
    have h4 : (((K + k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 h4)]

 
theorem isRegular_of_tailSum (hC : ∀ i, w i ≤ C / (i + 1)) (hτ : 0 < τ)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * w.tailSum n) atTop (𝓝 τ)) : w.IsRegular := by
  refine isRegular_of_harmonic hC hτ ?_
  have h1 : Tendsto (fun n : ℕ => n * w.tailFactor n - n * w.tailSum n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C ^ 4))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact abs_mul_tailFactor_sub_le hC hn
  have h2 := h1.add h
  rw [zero_add] at h2
  exact h2.congr fun n => by ring

end Tails

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {f : E → ℝ} {B : ℝ}

 
noncomputable def terminalErrorLaw (r : ℝ) (f : E → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (w.terminalLaw Q₀ f n x).map fun z => r * (z - ∫ z, f z ∂(w.opinion Q₀ n x))

instance (r : ℝ) (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure (w.terminalErrorLaw Q₀ r f n x) := by
  unfold terminalErrorLaw
  infer_instance

theorem terminalErrorLaw_eq (r : ℝ) (f : E → ℝ) {n : ℕ} (hT : 0 < w.tailSum n) (x : Fin n → E) :
    w.terminalErrorLaw Q₀ r f n x =
      (w.scaledLaw Q₀ f n x).map fun z => r * √(w.tailSum n) * z := by
  rw [terminalErrorLaw, scaledLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have h1 : √(w.tailSum n) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  rw [Function.comp_apply, mul_assoc, mul_inv_cancel_left₀ h1]

theorem continuous_stepError (B : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => stepError p.1 B p.2.1 p.2.2.1 p.2.2.2 := by
  unfold stepError
  fun_prop




theorem tendsto_terminalErrorLaw (h : w.IsRegular) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (x : ∀ i, Fin (N i) → E) {v τ : ℝ≥0}
    (hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v))
    {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hτ : Tendsto (fun i => r i ^ 2 * w.tailSum (N i)) atTop (𝓝 τ)) :
    Tendsto (fun i => (w.terminalErrorLaw Q₀ (r i) f (N i) (x i)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (τ * v)).toProbabilityMeasure) := by
  obtain ⟨m, hm, hm0⟩ := h.small
  have hvB : (v : ℝ) ≤ B ^ 2 :=
    le_of_tendsto' hv fun i => (featureVariance_mem_of_bound hf hB).2
  have hscale : Tendsto (fun i => r i * √(w.tailSum (N i))) atTop (𝓝 √(τ : ℝ)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hτ).congr fun i => ?_
    rw [Function.comp_apply, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hr i)]
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  have hb : Tendsto (fun i => (√(w.tailSum (N i)))⁻¹ * (m (N i) * (2 * B))) atTop (𝓝 0) := by
    have h1 := (hm0.comp hN).mul_const (2 * B)
    rw [zero_mul] at h1
    exact h1.congr fun i => by simp only [Function.comp_apply]; ring
  have hd : Tendsto (fun i => |featureVariance (w.opinion Q₀ (N i) (x i)) f - v|) atTop (𝓝 0) := by
    have h1 := (hv.sub_const (v : ℝ)).abs
    rwa [sub_self, abs_zero] at h1
  have ht := hscale.mul_const t
  have hr0 : Tendsto (fun i => stepError (r i * √(w.tailSum (N i)) * t) B (w.tailSum (N i))
      ((√(w.tailSum (N i)))⁻¹ * (m (N i) * (2 * B)))
      |featureVariance (w.opinion Q₀ (N i) (x i)) f - v|) atTop (𝓝 0) := by
    have h1 := ((continuous_stepError B).tendsto (√(τ : ℝ) * t, 0, 0, 0)).comp
      (ht.prodMk_nhds ((w.tendsto_tailSum.comp hN).prodMk_nhds (hb.prodMk_nhds hd)))
    simpa [stepError, Function.comp_def] using h1
  have hmain : Tendsto (fun i => charFun (w.terminalErrorLaw Q₀ (r i) f (N i) (x i)) t -
      (Real.exp (-((r i * √(w.tailSum (N i)) * t) ^ 2 / 2 * v)) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) hr0
    rw [w.terminalErrorLaw_eq Q₀ (r i) f (h.pos _), charFun_map_mul, w.charFun_scaledLaw Q₀ hf]
    exact w.norm_integral_cexp_terminal_sub_le Q₀ (N i) (x i) (h.summable_tail _) hf hB (hm _)
      (h.pos _) (w.ae_tendsto_pathTerminal Q₀ hf hB _ _) v.coe_nonneg hvB _
  have hlim : Tendsto (fun i => (Real.exp (-((r i * √(w.tailSum (N i)) * t) ^ 2 / 2 * v)) : ℂ))
      atTop (𝓝 (charFun (gaussianReal 0 (τ * v)) t)) := by
    have hg : charFun (gaussianReal 0 (τ * v)) t =
        (Real.exp (-((√(τ : ℝ) * t) ^ 2 / 2 * v)) : ℂ) := by
      rw [charFun_gaussianReal, Complex.ofReal_exp, mul_pow, Real.sq_sqrt τ.coe_nonneg]
      congr 1
      push_cast
      ring
    rw [hg]
    have h1 : Continuous fun s : ℝ => (Real.exp (-(s ^ 2 / 2 * v)) : ℂ) := by fun_prop
    exact (h1.tendsto _).comp ht
  have h1 := hmain.add hlim
  rw [zero_add] at h1
  exact h1.congr fun i => sub_add_cancel _ _

 
def laterHistory {n : ℕ} (x : Fin n → E) (k : ℕ) (y : ℕ → E) : Fin (n + k) → E :=
  Fin.append (withStart x k y).1 (withStart x k y).2

omit [IsProbabilityMeasure Q₀] in
theorem forecast_eq_opinion {n : ℕ} (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    w.forecast Q₀ n x k y = w.opinion Q₀ (n + k) (laterHistory x k y) := rfl



theorem working_path_limit {C : ℝ} (hC : ∀ i, w i ≤ C / (i + 1)) {τ : ℝ≥0} (hτ0 : 0 < τ)
    (hτ : Tendsto (fun n : ℕ => (n : ℝ) * w.tailSum n) atTop (𝓝 τ)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ V : ℝ≥0,
      Tendsto (fun k => w.varPath Q₀ f n x k y) atTop (𝓝 V) ∧
      Tendsto (fun k => (w.terminalErrorLaw Q₀ √((n + k : ℕ) : ℝ) f (n + k)
        (laterHistory x k y)).toProbabilityMeasure) atTop
          (𝓝 (gaussianReal 0 (τ * V)).toProbabilityMeasure) := by
  have hr := isRegular_of_tailSum hC (by exact_mod_cast hτ0) hτ
  have hnt : Tendsto (fun k : ℕ => n + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  filter_upwards [w.ae_exists_limit_varPath Q₀ n x hf hB] with y ⟨V, hV⟩
  have hV0 : 0 ≤ V := ge_of_tendsto' hV fun k => (w.varPath_mem Q₀ n x hf hB k y).1
  obtain ⟨V, rfl⟩ : ∃ V' : ℝ≥0, (V' : ℝ) = V := ⟨⟨V, hV0⟩, rfl⟩
  refine ⟨V, hV, w.tendsto_terminalErrorLaw Q₀ hr hf hB hnt (fun k => laterHistory x k y) hV
    (fun _ => Real.sqrt_nonneg _) ?_⟩
  refine (hτ.comp hnt).congr fun k => ?_
  rw [Function.comp_apply, Real.sq_sqrt (Nat.cast_nonneg _)]

 
theorem working_path_limit_of_mul {c : ℝ≥0} (hc : 0 < c)
    (h : Tendsto (fun i : ℕ => (i : ℝ) * w i) atTop (𝓝 c)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ V : ℝ≥0,
      Tendsto (fun k => w.varPath Q₀ f n x k y) atTop (𝓝 V) ∧
      Tendsto (fun k => (w.terminalErrorLaw Q₀ √((n + k : ℕ) : ℝ) f (n + k)
        (laterHistory x k y)).toProbabilityMeasure) atTop
          (𝓝 (gaussianReal 0 (c ^ 2 * V)).toProbabilityMeasure) := by
  obtain ⟨⟨C, hC⟩, hτ⟩ := tendsto_mul_tailSum_of_mul h
  exact w.working_path_limit Q₀ hC (τ := c ^ 2) (pow_pos hc 2) (by exact_mod_cast hτ) hf hB n x

section Freeze

variable {a : ℝ} (ha : 0 < a)

theorem tendsto_freeze_tailSum : Tendsto (fun n : ℕ => (n : ℝ) *
    (ofRefresh ha.le freeze freeze_nonneg freeze_le_one).tailSum n) atTop (𝓝 1) :=
  tendsto_mul_tailSum_of_tailFactor (ofRefresh_le_harmonic ha.le freeze_nonneg freeze_le_one)
    (tendsto_mul_tailFactor_one ha.le freeze_nonneg freeze_le_one tendsto_freezeCount_div)

 
theorem freeze_realized_variation (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    ∀ᵐ y ∂((ofRefresh ha.le freeze freeze_nonneg freeze_le_one).continuationLaw Q₀ n x),
      ∃ V : ℝ, Tendsto (fun k => (ofRefresh ha.le freeze freeze_nonneg freeze_le_one).varPath
          Q₀ f n x k y) atTop (𝓝 V) ∧
        Tendsto (fun K : ℕ => ((n + K : ℕ) : ℝ) * ∑' k,
          ((ofRefresh ha.le freeze freeze_nonneg freeze_le_one).meanPath Q₀ f n x (K + k + 1) y -
            (ofRefresh ha.le freeze freeze_nonneg freeze_le_one).meanPath Q₀ f n x (K + k) y) ^ 2)
              atTop (𝓝 V) := by
  filter_upwards [(ofRefresh ha.le freeze freeze_nonneg freeze_le_one).realized_variation Q₀ n x
    (ofRefresh_le_harmonic ha.le freeze_nonneg freeze_le_one) (tendsto_freeze_tailSum ha) hf hB]
    with y ⟨V, h1, _, h2, _⟩
  rw [one_mul] at h2
  exact ⟨V, h1, h2⟩




theorem freeze_conditional_means_diverge {V : ℕ → ℝ} {L : ℝ} (hV : Tendsto V atTop (𝓝 L))
    (hL : L ≠ 0) : ¬∃ l, Tendsto (fun i : ℕ => (i : ℝ) ^ 2 *
      (ofRefresh ha.le freeze freeze_nonneg freeze_le_one i) ^ 2 * V i) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hpow : Tendsto (fun j : ℕ => 2 ^ (j + 3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 3)
  have h0 : l = 0 := by
    refine tendsto_nhds_unique (hl.comp hpow) (tendsto_const_nhds.congr fun j => ?_)
    have h1 : freeze (2 ^ (j + 3)) = 1 := by
      refine ite_eq_left ⟨j + 3, by lia, mem_Ico.2 ⟨le_rfl, ?_⟩⟩
      have h2 : 0 < 2 ^ (j + 3) / (j + 3) :=
        Nat.div_pos (Nat.lt_two_pow_self (n := j + 3)).le (by lia)
      lia
    rw [Function.comp_apply, ofRefresh_apply, h1]
    simp
  have hpow' : Tendsto (fun j : ℕ => 2 ^ (j + 3 + 1) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) hpow
    have h2 : 0 < 2 ^ (j + 3) := by positivity
    rw [pow_succ 2 (j + 3)]
    lia
  have h1 : l = L := by
    have h2 : Tendsto (fun i : ℕ => ((i : ℝ) / (a + 1 + i)) ^ 2 * V i) atTop (𝓝 L) := by
      have h3 := ((tendsto_natCast_div_add (a + 1)).pow 2).mul hV
      rwa [one_pow, one_mul] at h3
    refine tendsto_nhds_unique (hl.comp hpow') ((h2.comp hpow').congr fun j => ?_)
    have h3 : freeze (2 ^ (j + 3 + 1) - 1) = 0 := by
      have h4 : 2 ^ (j + 3) ≤ 2 ^ (j + 3 + 1) - 1 := by
        have h5 : 0 < 2 ^ (j + 3) := by positivity
        rw [pow_succ 2 (j + 3)]
        lia
      have h5 : 2 ^ (j + 3 + 1) - 1 < 2 ^ (j + 3 + 1) := Nat.sub_lt (by positivity) one_pos
      refine ite_eq_right fun h6 => ?_
      rw [mem_freezeSet_iff, Nat.log_eq_of_pow_le_of_lt_pow h4 h5] at h6
      have h7 : 2 ^ (j + 3) / (j + 3) ≤ 2 ^ (j + 3) / 2 := Nat.div_le_div_left (by lia) two_pos
      have h8 : 2 ^ (j + 3 + 1) = 4 * 2 ^ (j + 2) := by ring
      have h9 : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
      have h10 : 0 < 2 ^ (j + 2) := by positivity
      have h11 : 2 ^ (j + 3) / 2 = 2 ^ (j + 2) := by rw [h9]; simp
      have h12 : 1 < 2 ^ (j + 2) := Nat.one_lt_two_pow (by lia)
      lia
    rw [Function.comp_apply, Function.comp_apply, ofRefresh_apply, h3, sub_zero]
    ring
  exact hL (h1.symm.trans h0)

end Freeze

end StepWeights

end CovarianceLoss.SpectralCollapse
