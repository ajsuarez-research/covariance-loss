import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.SpectralCollapse.Collapse











namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}



theorem integral_sq_terminalLaw_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    ∫ z, (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.terminalLaw f n x) ≤ B ^ 2 := by
  rw [R.covariance_loss_identity ha hf hB n x]
  have h1 := (R.terminalBounds ha hf hB n x).loss_nonneg
  have h2 := variance_le_sq_of_abs_le (P := R.opinion n x) hf hB
  have h3 : 0 ≤ Var[f; R.opinion n x] := variance_nonneg _ _
  have h4 : (n : ℝ) / (a + n + 1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith)
  have h5 : (n : ℝ) / (a + n + 1) * Var[f; R.opinion n x] ≤ 1 * Var[f; R.opinion n x] := by gcongr
  linarith



theorem sqrt_mul_abs_lawQuantile_sub_le (ha : 0 < a) (hf : Measurable f) (hB0 : 0 < B)
    (hB : ∀ x, |f x| ≤ B) {p β : ℝ} (hβ : 0 < β) (h1 : β ≤ p) (h2 : β ≤ 1 - p) (n : ℕ)
    (x : Fin n → E) :
    √n * |lawQuantile (R.terminalLaw f n x) p - ∫ y, f y ∂(R.opinion n x)| ≤ B / √β := by
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    positivity
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hker : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hprob : IsProbabilityMeasure (centredErrorLaw (R.terminalLaw f) n x) := by
    rw [centredErrorLaw]
    infer_instance
  have hmoment : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(centredErrorLaw (R.terminalLaw f) n x) ≤
      ENNReal.ofReal (B ^ 2) := by
    rw [lintegral_sq_centredErrorLaw
      (fourth_moment_le_of_terminalBounds (R.terminalBounds ha hf hB)),
      R.integral_terminalLaw ha hf hB]
    exact ENNReal.ofReal_le_ofReal (R.integral_sq_terminalLaw_le ha hf hB n x)
  have h3 : B ^ 2 / (B / √β) ^ 2 = β := by
    rw [div_pow, Real.sq_sqrt hβ.le]
    field_simp
  have h4 := abs_lawQuantile_le (sq_nonneg B) hmoment (div_pos hB0 hsβ) hp (h3.le.trans h1)
    (h3.le.trans h2)
  rw [centredErrorLaw, lawQuantile_rescale _ hsn _ hp, R.integral_terminalLaw ha hf hB, abs_mul,
    abs_of_pos hsn] at h4
  exact h4



theorem sqrt_mul_abs_sub_le_of_mem_equalTailed (ha : 0 < a) (hf : Measurable f) (hB0 : 0 < B)
    (hB : ∀ x, |f x| ≤ B) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) (x : Fin n → E) {y : ℝ}
    (hy : y ∈ equalTailed (R.terminalLaw f n x) α) :
    √n * |y - ∫ z, f z ∂(R.opinion n x)| ≤ B / √(α / 2) := by
  have h1 := R.sqrt_mul_abs_lawQuantile_sub_le ha hf hB0 hB (half_pos hα.1) le_rfl
    (by linarith [hα.2] : α / 2 ≤ 1 - α / 2) n x
  have h2 := R.sqrt_mul_abs_lawQuantile_sub_le ha hf hB0 hB (half_pos hα.1)
    (by linarith [hα.2] : α / 2 ≤ 1 - α / 2) (by linarith) n x
  have h3 : |y - ∫ z, f z ∂(R.opinion n x)| ≤
      max |lawQuantile (R.terminalLaw f n x) (α / 2) - ∫ z, f z ∂(R.opinion n x)|
        |lawQuantile (R.terminalLaw f n x) (1 - α / 2) - ∫ z, f z ∂(R.opinion n x)| :=
    abs_le_max_abs_abs (sub_le_sub_right hy.1 _) (sub_le_sub_right hy.2 _)
  refine (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans ?_
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact max_le h1 h2

end CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter CovarianceLoss.GaussianInterval
open scoped Topology

universe u

variable {E : Type u} [Fintype E] [DecidableEq E]

 
theorem norm_le_of_card_eq_two (hE : Fintype.card E = 2) {f : E → ℝ} {i j : E} (hij : f i ≠ f j)
    {v : EuclideanSpace ℝ E} (hv : ∑ x, v x = 0) :
    ‖v‖ ≤ 2 / |f i - f j| * |∑ x, f x * v x| := by
  have hne : i ≠ j := fun h => hij (by rw [h])
  have huniv : (Finset.univ : Finset E) = {i, j} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_pair hne, hE]
  rw [huniv, Finset.sum_pair hne] at hv
  have h1 : v j = -v i := by linarith
  have h2 : 0 < |f i - f j| := abs_pos.2 (sub_ne_zero.2 hij)
  rw [huniv, Finset.sum_pair hne, h1, show f i * v i + f j * -v i = (f i - f j) * v i by ring,
    abs_mul, ← mul_assoc, div_mul_cancel₀ _ h2.ne']
  refine (norm_le_l1 v).trans ?_
  rw [l1_apply, huniv, Finset.sum_pair hne, h1, abs_neg]
  linarith

variable [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ}




theorem scalar_collapse_of_card_eq_two (hE : Fintype.card E = 2) (S : PersistentSmoother E)
    (ha : 0 < a) (q₀ p : openSimplex E) (hcont : ContinuousAt S.kernel p) {lam : ℂ}
    (hlam : IsTangentEigenvalue (S.kernel p) lam) (h0 : lam ≠ 0) (hre : lam.re ≤ 1 / 2)
    {f : E → ℝ} {i j : E} (hij : f i ≠ f j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    have : Nonempty E := ⟨i⟩
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈
        equalTailed ((S.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop (𝓝 0) := by
  intro hne
  set B := ∑ x, |f x| + 1 with hBdef
  have hB0 : 0 < B := by positivity
  have hB (x : E) : |f x| ≤ B :=
    (Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)).trans (by linarith)
  have h2 : 0 < |f i - f j| := abs_pos.2 (sub_ne_zero.2 hij)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((spectral_threshold_collapse S ha q₀ p hcont hlam h0 hre).1
      (2 / |f i - f j| * (B / √(α / 2))))
    (fun n => measureReal_nonneg) fun n => measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  set x := samplePrefix n ω with hx
  have h3 := (S.rule ha q₀).sqrt_mul_abs_sub_le_of_mem_equalTailed ha
    (measurable_of_countable f) hB0 hB hα n x hω
  have h4 : ∫ z, f z ∂((S.rule ha q₀).opinion n x) =
      ∑ y, f y * (S.state ha q₀ n x : EuclideanSpace ℝ E) y := by
    rw [integral_eq_sum_massVec]
    have h5 : massVec ((S.rule ha q₀).opinion n x) = S.state ha q₀ n x := S.stateVec_rule ha q₀ n x
    rw [h5]
    exact Finset.sum_congr rfl fun y _ => by rw [smul_eq_mul, mul_comm]
  rw [h4] at h3
  have hsum : ∑ y, ((S.state ha q₀ n x : EuclideanSpace ℝ E) - p) y = 0 := by
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
    rw [(S.state ha q₀ n x).2.2, p.2.2, sub_self]
  have h6 : |∑ y, f y * ((S.state ha q₀ n x : EuclideanSpace ℝ E) - p) y| =
      |∑ y, f y * (p : EuclideanSpace ℝ E) y -
        ∑ y, f y * (S.state ha q₀ n x : EuclideanSpace ℝ E) y| := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    simp only [PiLp.sub_apply, mul_sub]
  calc √n * ‖(S.state ha q₀ n x : EuclideanSpace ℝ E) - p‖
      ≤ √n * (2 / |f i - f j| * |∑ y, f y * ((S.state ha q₀ n x : EuclideanSpace ℝ E) - p) y|) :=
        mul_le_mul_of_nonneg_left (norm_le_of_card_eq_two hE hij hsum) (Real.sqrt_nonneg _)
    _ = 2 / |f i - f j| * (√n * |∑ y, f y * (p : EuclideanSpace ℝ E) y -
        ∑ y, f y * (S.state ha q₀ n x : EuclideanSpace ℝ E) y|) := by rw [h6]; ring
    _ ≤ 2 / |f i - f j| * (B / √(α / 2)) := by gcongr

end CovarianceLoss.SpectralCollapse
