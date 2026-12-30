import CovarianceLoss.DirectionalSeries
import CovarianceLoss.GaussianInterval.LossEnvelope
import CovarianceLoss.HorizonDeficit
import CovarianceLoss.Intervention.DeficitTrace
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath CovarianceLoss.Intervention
open scoped ENNReal Topology RealInnerProductSpace

universe u

section OneStep

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {c : ℝ}

 
theorem le_norm_sq_mix (h0 : 0 ≤ c) (h1 : c ≤ 1) (Y Z : H) :
    (1 - c) * (1 - 2 * c) * ‖Y‖ ^ 2 - c * (1 - 2 * c) * ‖Z‖ ^ 2 ≤ ‖Y + c • (Z - Y)‖ ^ 2 := by
  have h2 : Y + c • (Z - Y) = (1 - c) • Y + c • Z := by module
  have h4 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg ‖Y + Z‖)
  rw [norm_add_sq_real] at h4
  rw [h2, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  nlinarith [h4]

variable [CompleteSpace H]



theorem kernelLoss_mixture_le_refreshGain (hsm : StronglyMeasurable Φ) (hΦ : MemLp Φ 2 q)
    (h0 : 0 ≤ c) (h1 : c ≤ 1) {M K : Kernel E E} [IsMarkovKernel M] [IsMarkovKernel K]
    (hM : M ∘ₘ q = q)
    (hK : ∀ y, K y = ENNReal.ofReal (1 - c) • Measure.dirac y + ENNReal.ofReal c • M y) :
    kernelLoss q K Φ ≤ refreshGain c * featureVariance q Φ := by
  obtain ⟨h2, h3, h4, -⟩ := kernelLoss_mixture_chain hsm hΦ h0 h1 hM hK
  set Y := fun x => Φ x - ∫ y, Φ y ∂q
  set Z := fun x => (∫ y, Φ y ∂M x) - ∫ y, Φ y ∂q
  have hY2 : MemLp Y 2 q := hΦ.sub (memLp_const _)
  have hZ2 : MemLp Z 2 q := (invariant_variance hM hΦ).1.sub (memLp_const _)
  have hW2 : MemLp (fun x => Y x + c • (Z x - Y x)) 2 q := hY2.add ((hZ2.sub hY2).const_smul c)
  rw [h4, ← h2, refreshGain]
  rcases le_total (1 / 2) c with h6 | h6
  · have h7 : 0 ≤ ∫ x, ‖Y x + c • (Z x - Y x)‖ ^ 2 ∂q := integral_nonneg fun _ => sq_nonneg _
    rw [max_eq_right (by linarith)]
    linarith
  · have h7 := integral_mono ((hY2.norm.integrable_sq.const_mul ((1 - c) * (1 - 2 * c))).sub
      (hZ2.norm.integrable_sq.const_mul (c * (1 - 2 * c)))) hW2.norm.integrable_sq
        fun x => le_norm_sq_mix h0 h1 (Y x) (Z x)
    simp only [Pi.sub_apply] at h7
    rw [integral_sub (hY2.norm.integrable_sq.const_mul _) (hZ2.norm.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul] at h7
    rw [max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg h0 (by linarith : 0 ≤ 1 - 2 * c))]

end OneStep

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
noncomputable def nextOpinion (n k : ℕ) (z : History (Fin n → E) E k) : Kernel E E :=
  (R.future n (k + 1)).comap (fun e => append (z, e))
    (measurable_append.comp measurable_prodMk_left)

instance nextOpinion_markov (n k : ℕ) (z : History (Fin n → E) E k) :
    IsMarkovKernel (R.nextOpinion n k z) := by
  unfold nextOpinion
  infer_instance

 
theorem nextOpinion_comp (ha : 0 ≤ a) (n k : ℕ) (z : History (Fin n → E) E k) :
    R.nextOpinion n k z ∘ₘ R.future n k z = R.future n k z := by
  have hg0 : 0 ≤ (a + n + k + 1)⁻¹ := by positivity
  have hg1 : (a + n + k + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  ext s hs
  have h1 := congrArg (fun p : Measure E => p s) ((R.harmonicSteps n).invariant k z)
  beta_reduce at h1
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)] at h1
  simp only [Kernel.sectR_apply] at h1
  have h2 : Measurable fun e => R.futureSmoothing n k (z, e) s :=
    ((R.futureSmoothing n k).measurable_coe hs).comp measurable_prodMk_left
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [nextOpinion, Kernel.comap_apply, (R.harmonicSteps n).update k z, add_apply,
    smul_apply, smul_eq_mul]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ h2, h1, ← add_mul, ofReal_one_sub_add hg0 hg1, one_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}



theorem integral_next_variance_le (ha : 0 ≤ a) (n k : ℕ) (z : History (Fin n → E) E k)
    (hi : MemLp Φ 2 (R.future n k z)) :
    ∫ e, featureVariance (R.future n (k + 1) (append (z, e))) Φ ∂(R.future n k z) ≤
      featureVariance (R.future n k z) Φ := by
  obtain ⟨h1, -, -, h2⟩ := mixture_featureVariance (R.nextOpinion_comp ha n k z) hi
  have h3 : 0 ≤ featureVariance (R.future n k z) fun e => ∫ y, Φ y ∂R.nextOpinion n k z e := by
    rw [featureVariance_eq h1]
    exact integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ e, featureVariance (R.nextOpinion n k z e) Φ ∂(R.future n k z) =
      ∫ e, featureVariance (R.future n (k + 1) (append (z, e))) Φ ∂(R.future n k z) := rfl
  linarith

omit [CompleteSpace H] in
theorem stronglyMeasurable_featureVariance_future (hΦ : StronglyMeasurable Φ) (n k : ℕ) :
    StronglyMeasurable fun z => featureVariance (R.future n k z) Φ :=
  ((hΦ.norm.pow 2).integral_kernel (κ := R.future n k)).sub
    ((hΦ.integral_kernel (κ := R.future n k)).norm.pow 2)

variable [StandardBorelSpace E] [Nonempty E]

theorem integrable_featureVariance_future (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    Integrable (fun z => featureVariance (R.future n k z) Φ)
      ((continuation (R.future n) x).map (withStart x k)) :=
  (mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi).2.1



theorem integral_mul_variance_succ_le (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ)
    {r : History (Fin n → E) E k → ℝ} (hr : Measurable r) (h0 : ∀ z, 0 ≤ r z) {C : ℝ}
    (hC : ∀ z, r z ≤ C) :
    ∫ y, r (withStart x k y) * featureVariance (R.future n (k + 1) (withStart x (k + 1) y)) Φ
        ∂(continuation (R.future n) x) ≤
      ∫ y, r (withStart x k y) * featureVariance (R.future n k (withStart x k y)) Φ
        ∂(continuation (R.future n) x) := by
  set P := continuation (R.future n) x
  let G : History (Fin n → E) E k × E → ℝ := fun p =>
    r p.1 * featureVariance (R.future n (k + 1) (append p)) Φ
  have hV := R.stronglyMeasurable_featureVariance_future hΦ n
  have hG : StronglyMeasurable G := (hr.stronglyMeasurable.comp_measurable measurable_fst).mul
    ((hV (k + 1)).comp_measurable measurable_append)
  have hlaw : P.map (fun y => (withStart x k y, y k)) = P.map (withStart x k) ⊗ₘ R.future n k :=
    (continuation_draw (R.future n) x k).map_eq
  have hpair : Measurable fun y : ℕ → E => (withStart x k y, y k) :=
    (measurable_withStart x k).prodMk (measurable_pi_apply k)
  have hstart : (withStart x (k + 1) : (ℕ → E) → _) =
      append ∘ fun y => (withStart x k y, y k) := funext (withStart_succ x k)
  have hGi : Integrable G (P.map (withStart x k) ⊗ₘ R.future n k) := by
    have h2 := R.integrable_featureVariance_future ha n x hi (k + 1)
    rw [hstart, ← Measure.map_map measurable_append hpair, hlaw] at h2
    have h3 := h2.comp_measurable measurable_append
    refine (h3.norm.const_mul C).mono' hG.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h0 _)]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have h5 : ∫ y, r (withStart x k y) *
      featureVariance (R.future n (k + 1) (withStart x (k + 1) y)) Φ ∂P =
        ∫ z, ∫ e, G (z, e) ∂(R.future n k z) ∂(P.map (withStart x k)) := by
    rw [← Measure.integral_compProd hGi, ← hlaw,
      integral_map hpair.aemeasurable hG.aestronglyMeasurable]
    simp only [G, withStart_succ]
  have hF : StronglyMeasurable fun z => r z * featureVariance (R.future n k z) Φ :=
    hr.stronglyMeasurable.mul (hV k)
  have h6 : ∫ y, r (withStart x k y) * featureVariance (R.future n k (withStart x k y)) Φ ∂P =
      ∫ z, r z * featureVariance (R.future n k z) Φ ∂(P.map (withStart x k)) :=
    (integral_map (measurable_withStart x k).aemeasurable hF.aestronglyMeasurable).symm
  have hFi : Integrable (fun z => r z * featureVariance (R.future n k z) Φ)
      (P.map (withStart x k)) := by
    refine ((R.integrable_featureVariance_future ha n x hi k).norm.const_mul C).mono'
      hF.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h0 _)]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  rw [h5, h6]
  refine integral_mono_ae hGi.integral_compProd' hFi ?_
  filter_upwards [R.continuation_forecast_memLp ha n x k hΦ hi] with z hz
  simp only [G]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (R.integral_next_variance_le ha.le n k z hz) (h0 z)

end HarmonicRule

section Padded

variable {E : Type u} [MeasurableSpace E] [Nonempty E] {n k : ℕ}

 
noncomputable def padded (z : History (Fin n → E) E k) (i : ℕ) : E :=
  if h : i < k then z.2 ⟨i, h⟩ else Classical.arbitrary E

theorem measurable_padded : Measurable (padded : History (Fin n → E) E k → ℕ → E) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i < k
  · simp only [padded, h, dite_true]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [padded, h, dite_false]
    exact measurable_const

variable {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)

theorem futureWeight_padded (x : Fin n → E) (y : ℕ → E) {j : ℕ} (hj : j ≤ k) :
    M.futureWeight n x j (padded (withStart x k y)) = M.futureWeight n x j y := by
  have h : (fun i : Fin j => padded (withStart x k y) i) = fun i : Fin j => y i := by
    funext i
    simp only [padded, withStart, i.isLt.trans_le hj, dite_true]
  rw [Mixture.futureWeight, h, Mixture.futureWeight]

end Padded

section Retention

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ} {ε : ℝ} {n : ℕ}

theorem measurable_refreshGain : Measurable refreshGain := by
  unfold refreshGain
  fun_prop

 
noncomputable def lossWeight (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) : ℝ :=
  (a + n + 1) * refreshGain (M.futureWeight n x k y) / ((a + n + 1 + k) * (a + n + 1 + k + 1))

theorem lossWeight_nonneg (ha : 0 ≤ a) (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    0 ≤ lossWeight M n x k y :=
  div_nonneg (mul_nonneg (by positivity) (refreshGain_nonneg (M.futureWeight_nonneg n x k y)))
    (by positivity)

theorem measurable_lossWeight (x : Fin n → E) (k : ℕ) : Measurable (lossWeight M n x k) :=
  ((measurable_refreshGain.comp (M.measurable_futureWeight n x k)).const_mul _).div_const _

 
theorem sum_lossWeight_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (y : ℕ → E) (K : ℕ) :
    ∑ k ∈ range K, lossWeight M n x k y ≤ lossEnvelope ε := by
  refine sum_refreshGain_le (s := a + n + 1) (by positivity)
    (fun k => M.futureWeight_nonneg n x k y) (fun K => ?_) K
  refine (M.sum_futureWeight_le hm n x y K).trans ((h (n + K) (Nat.le_add_right n K)).trans ?_)
  push_cast
  nlinarith

variable [StandardBorelSpace E] [Nonempty E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}




theorem remainder_add_sum_le (ha : 0 < a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : ℕ) :
    ∫ y, (lossEnvelope ε - ∑ k ∈ range K, lossWeight M n x k y) *
        featureVariance (R.future n K (withStart x K y)) Φ ∂(continuation (R.future n) x) +
      ∑ k ∈ range K, (a + n + 1) *
        (∫ y, R.stepDeficit Φ n k (withStart x k y) ∂(continuation (R.future n) x)) /
          ((a + n + 1 + k) * (a + n + 1 + k + 1)) ≤
      lossEnvelope ε * featureVariance (R.opinion n x) Φ := by
  induction K with
  | zero =>
    have h1 (y : ℕ → E) : withStart x 0 y = start x := Prod.ext rfl (Subsingleton.elim _ _)
    simp [h1, R.future_zero]
  | succ K ih =>
    set P := continuation (R.future n) x
    set V : (ℕ → E) → ℝ := fun y => featureVariance (R.future n K (withStart x K y)) Φ with hV
    set D : (ℕ → E) → ℝ := fun y => R.stepDeficit Φ n K (withStart x K y) with hD
    have hVi : Integrable V P :=
      (R.integrable_featureVariance_future ha n x hi K).comp_measurable (measurable_withStart x K)
    have hDi : Integrable D P :=
      (R.integrable_stepDeficit ha n x K hΦ hi).comp_measurable (measurable_withStart x K)
    have hs : 0 < a + n + 1 := by positivity
    have hw0 := fun k y => lossWeight_nonneg M ha.le (n := n) x k y
    have hw1 := sum_lossWeight_le M ha.le hm hε h x
    let r : History (Fin n → E) E K → ℝ := fun z =>
      lossEnvelope ε - ∑ k ∈ range (K + 1), lossWeight M n x k (padded z)
    have hr : Measurable r := measurable_const.sub (Finset.measurable_fun_sum (range (K + 1))
      fun k _ => (measurable_lossWeight M x k).comp measurable_padded)
    have hre (y : ℕ → E) : r (withStart x K y) =
        lossEnvelope ε - ∑ k ∈ range (K + 1), lossWeight M n x k y := by
      simp only [r]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [lossWeight, lossWeight,
        futureWeight_padded M x y (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    have h1 := R.integral_mul_variance_succ_le ha n x hΦ hi K hr
      (fun z => sub_nonneg.2 (hw1 (padded z) (K + 1)))
      (fun z => sub_le_self _ (sum_nonneg fun k _ => hw0 k (padded z)))
    simp only [hre] at h1
    have h2 : Integrable (fun y => (lossEnvelope ε - ∑ k ∈ range K, lossWeight M n x k y) * V y)
        P := by
      refine hVi.bdd_mul (c := lossEnvelope ε) (measurable_const.sub (Finset.measurable_fun_sum _
        fun k _ => measurable_lossWeight M x k)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.2 (hw1 y K))]
      exact sub_le_self _ (sum_nonneg fun k _ => hw0 k y)
    have h3 : Integrable (fun y => lossWeight M n x K y * V y) P := by
      refine hVi.bdd_mul (c := lossEnvelope ε)
        (measurable_lossWeight M x K).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (hw0 K y)]
      exact (single_le_sum (fun k _ => hw0 k y) (self_mem_range_succ K)).trans (hw1 y (K + 1))
    have h4 : ∫ y, (lossEnvelope ε - ∑ k ∈ range (K + 1), lossWeight M n x k y) * V y ∂P =
        ∫ y, (lossEnvelope ε - ∑ k ∈ range K, lossWeight M n x k y) * V y ∂P -
          ∫ y, lossWeight M n x K y * V y ∂P := by
      rw [← integral_sub h2 h3]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [sum_range_succ]
      ring
    have h5 : (a + n + 1) * (∫ y, D y ∂P) / ((a + n + 1 + K) * (a + n + 1 + K + 1)) ≤
        ∫ y, lossWeight M n x K y * V y ∂P := by
      rw [mul_div_right_comm, ← integral_const_mul]
      refine integral_mono_ae (hDi.const_mul _) h3 ?_
      filter_upwards [ae_of_ae_map (measurable_withStart x K).aemeasurable
        (R.continuation_forecast_memLp ha n x K hΦ hi)] with y hy
      have h6 : D y ≤ refreshGain (M.futureWeight n x K y) * V y :=
        kernelLoss_mixture_le_refreshGain
          (q := R.opinion (n + K) (Fin.append x fun i : Fin K => y i))
          (K := (R.smoothing (n + K)).sectR (Fin.append x fun i : Fin K => y i))
          (M := (M.kernel (n + K)).sectR (Fin.append x fun i : Fin K => y i)) hΦ hy
          (M.weight_nonneg _ _) (M.weight_le_one _ _) (M.invariant _ _) fun e => by
            rw [Kernel.sectR_apply, Kernel.sectR_apply]
            exact M.smoothing_eq _ _ _
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
      rw [lossWeight]
      ring
    rw [sum_range_succ]
    linarith



theorem tsum_expected_deficit_le (ha : 0 < a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    (a + n + 1) * ∑' k : ℕ,
      (∫ y, R.stepDeficit Φ n k (withStart x k y) ∂(continuation (R.future n) x)) /
        ((a + n + k + 1) * (a + n + k + 2)) ≤
      lossEnvelope ε * featureVariance (R.opinion n x) Φ := by
  set P := continuation (R.future n) x
  have hd (k : ℕ) : 0 ≤ ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_of_ae_map (measurable_withStart x k).aemeasurable
      (R.continuation_forecast_memLp ha n x k hΦ hi)] with y hy
    exact (invariant_variance ((R.harmonicSteps n).invariant k _) hy).2.2.2.1
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le (fun k => mul_nonneg (by positivity)
    (div_nonneg (hd k) (by positivity))) fun K => ?_
  have h1 := remainder_add_sum_le M ha hm hε h x hΦ hi K
  have h2 : 0 ≤ ∫ y, (lossEnvelope ε - ∑ k ∈ range K, lossWeight M n x k y) *
      featureVariance (R.future n K (withStart x K y)) Φ ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_of_ae_map (measurable_withStart x K).aemeasurable
      (R.continuation_forecast_memLp ha n x K hΦ hi)] with y hy
    refine mul_nonneg (sub_nonneg.2 (sum_lossWeight_le M ha.le hm hε h x y K)) ?_
    rw [featureVariance_eq hy]
    exact integral_nonneg fun _ => sq_nonneg _
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (by linarith : ∑ k ∈ range K,
    (a + n + 1) * (∫ y, R.stepDeficit Φ n k (withStart x k y) ∂P) /
      ((a + n + 1 + k) * (a + n + 1 + k + 1)) ≤ _)
  rw [← mul_div_assoc]
  congr 1
  ring



theorem featureLoss_le_lossEnvelope (ha : 0 < a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    R.featureLoss Φ n x ≤
      n / (a + n + 1) * lossEnvelope ε * featureVariance (R.opinion n x) Φ := by
  have h1 := tsum_expected_deficit_le M ha hm hε h x hΦ hi
  have h2 : R.featureLoss Φ n x = n * ∑' k : ℕ,
    (∫ y, R.stepDeficit Φ n k (withStart x k y) ∂(continuation (R.future n) x)) /
      ((a + n + k + 1) * (a + n + k + 2)) := rfl
  have h3 : 0 < a + n + 1 := by positivity
  rw [h2, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ h3]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

 
theorem featureLoss_le_lossEnvelope_of_bounded (ha : 0 < a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) {B : ℝ}
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    R.featureLoss Φ n x ≤ B ^ 2 * (n / (a + n + 1)) * lossEnvelope ε := by
  have h1 := featureLoss_le_lossEnvelope M ha hm hε h x hΦ (memLp_two_of_norm_le hΦ hB _)
  have h2 := mul_le_mul_of_nonneg_left (featureVariance_le hB (R.opinion n x))
    (mul_nonneg (by positivity : (0 : ℝ) ≤ n / (a + n + 1)) (lossEnvelope_nonneg ε))
  linarith

end Retention

section Loewner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem le_of_inner_le {A B : H →L[ℝ] H} (hA : ∀ u v, ⟪A u, v⟫ = ⟪A v, u⟫)
    (hB : ∀ u v, ⟪B u, v⟫ = ⟪B v, u⟫) (h : ∀ u, ⟪A u, u⟫ ≤ ⟪B u, u⟫) : A ≤ B := by
  refine ContinuousLinearMap.le_def.2 ⟨fun u v => ?_, fun u => ?_⟩
  · change ⟪B u - A u, v⟫ = ⟪u, B v - A v⟫
    rw [inner_sub_left, inner_sub_right, hA u v, hB u v, real_inner_comm, real_inner_comm u (A v)]
  · change 0 ≤ ⟪B u - A u, u⟫
    rw [inner_sub_left]
    exact sub_nonneg.2 (h u)

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {Φ : E → H}

open CovarianceLoss.Dirichlet

attribute [local instance] probabilityMeasure_standardBorel law_nonempty





theorem hasSum_terminalCovariance (ha : 0 < a) (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (ℓ : H) :
    HasSum (fun k : ℕ => (∫ y, R.stepDeficit (fun e => ⟪ℓ, Φ e⟫) n k (withStart x k y)
        ∂(continuation (R.future n) x)) / ((a + n + k + 1) * (a + n + k + 2)))
      (⟪featureCovariance (R.opinion n x) Φ ℓ, ℓ⟫ / (a + n + 1) -
        ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ℓ, ℓ⟫) := by
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let N := initialMeasure (Fin n → E) E
  let V := fun ω => ∫ y, Φ y ∂N ω
  obtain ⟨_, _, h₀, hQ, hY, hlaw, hset⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  rw [R.future_zero] at h₀
  obtain ⟨-, h1⟩ := directional_series (μ := μ) (M := N) ℱ n ha (forecasts n (R.future n))
    (R.pathSmoothing n) (sample n) hΦ hi h₀ hQ (R.measurable_pathSmoothing n) hY hlaw
    (fun k => Eventually.of_forall (R.pathSmoothing_invariant n k)) hset
    (fun k => Eventually.of_forall (R.pathSmoothing_update n k)) (R.jointLaw_initial_beta ha n x) ℓ
  have h2 : featureCovariance μ (μ[V | ⨆ k, ℱ k]) =
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
    have h3 := R.terminalFeature_map ha n x hΦ hi (F := id) measurable_id
    simp only [Function.id_comp] at h3
    rw [featureCovariance, featureCovariance, h3]
  rw [h2] at h1
  refine h1.congr_fun fun k => ?_
  have hf : StronglyMeasurable fun e => ⟪ℓ, Φ e⟫ := stronglyMeasurable_const.inner hΦ
  have hm := R.stronglyMeasurable_stepDeficit hf n k
  have hz : μ.map (history k) = (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have h4 : ∫ y, R.stepDeficit (fun e => ⟪ℓ, Φ e⟫) n k (withStart x k y)
      ∂(continuation (R.future n) x) = ∫ ω, ⟪kernelDeficit (forecasts n (R.future n) (n + k) ω)
        (R.pathSmoothing n (n + k) ω) Φ ℓ, ℓ⟫ ∂μ := by
    rw [← integral_map (measurable_withStart x k).aemeasurable hm.aestronglyMeasurable, ← hz,
      integral_map (measurable_history k).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [R.jointLaw_forecast_memLp ha n x k hΦ hi] with ω hω
    rw [kernelDeficit_diagonal (R.pathSmoothing_invariant n k ω) hω]
    simp only [forecasts_apply, HarmonicRule.pathSmoothing_apply, HarmonicRule.stepDeficit]
  rw [h4]
  push_cast
  simp only [← add_assoc]

variable (M : Mixture R) {m : ℕ → ℝ} {ε : ℝ} {n : ℕ}



theorem inner_terminalCovariance_mem (ha : 0 < a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (ℓ : H) :
    (1 - lossEnvelope ε) * ⟪featureCovariance (R.opinion n x) Φ ℓ, ℓ⟫ ≤ (a + n + 1) *
        ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ℓ, ℓ⟫ ∧
      (a + n + 1) *
        ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ℓ, ℓ⟫ ≤
          ⟪featureCovariance (R.opinion n x) Φ ℓ, ℓ⟫ := by
  have hf : StronglyMeasurable fun e => ⟪ℓ, Φ e⟫ := stronglyMeasurable_const.inner hΦ
  have hfi : MemLp (fun e => ⟪ℓ, Φ e⟫) 2 (R.opinion n x) := hi.const_inner (𝕜 := ℝ) ℓ
  have h1 := hasSum_terminalCovariance ha n x hΦ hi ℓ
  have h2 := tsum_expected_deficit_le M ha hm hε h x hf hfi
  rw [h1.tsum_eq, ← featureCovariance_diagonal hi ℓ] at h2
  have hs : 0 < a + n + 1 := by positivity
  have h3 : 0 ≤ ⟪featureCovariance (R.opinion n x) Φ ℓ, ℓ⟫ / (a + n + 1) -
      ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ℓ, ℓ⟫ := by
    refine h1.nonneg fun k => div_nonneg (integral_nonneg_of_ae ?_) (by positivity)
    filter_upwards [ae_of_ae_map (measurable_withStart x k).aemeasurable
      (R.continuation_forecast_memLp ha n x k hf hfi)] with y hy
    exact (invariant_variance ((R.harmonicSteps n).invariant k _) hy).2.2.2.1
  have h4 := mul_nonneg hs.le h3
  rw [mul_sub, mul_div_cancel₀ _ hs.ne'] at h2 h4
  constructor <;> linarith




theorem terminalCovariance_mem_Icc (ha : 0 < a) (hm : M.WithinBudget m) (hε : 0 ≤ ε)
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    (a + n + 1) • featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∈
      Set.Icc ((1 - lossEnvelope ε) • featureCovariance (R.opinion n x) Φ)
        (featureCovariance (R.opinion n x) Φ) := by
  have h1 (c : ℝ) {Ω : Type _} [MeasurableSpace Ω] (q : Measure Ω) (Ψ : Ω → H) (u v : H) :
      ⟪(c • featureCovariance q Ψ) u, v⟫ = ⟪(c • featureCovariance q Ψ) v, u⟫ := by
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_left,
      featureCovariance_symm q Ψ u v]
  have h2 := inner_terminalCovariance_mem M ha hm hε h x hΦ hi
  refine ⟨le_of_inner_le (h1 _ _ _) (h1 _ _ _) fun u => ?_,
    le_of_inner_le (h1 _ _ _) (featureCovariance_symm _ _) fun u => ?_⟩
  · rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_left]
    exact (h2 u).1
  · rw [smul_apply, real_inner_smul_left]
    exact (h2 u).2

end Loewner

end CovarianceLoss.GaussianInterval
