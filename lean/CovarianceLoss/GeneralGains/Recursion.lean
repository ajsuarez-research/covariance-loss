import CovarianceLoss.GaussianInterval.MartingaleMoments
import CovarianceLoss.GeneralGains.ConditionalLaws
import CovarianceLoss.GeneralGains.TailApproximation
import CovarianceLoss.StationaryPrediction.PredictionMartingale



















namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.FixedKernel CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

section SecondMoment

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {Z v : ℕ → Ω → ℝ} {g : ℕ → ℝ} {Θ : Ω → ℝ} {b δ C R : ℝ} {n : ℕ}

 
theorem SmallSteps.ae_condExp_sq_le (h : SmallSteps μ ℱ Z v g) (hC : ∀ k ω, |Z k ω| ≤ C)
    (hδ : ∀ k, |b| * g (n + k) ≤ δ) (hR : ∀ K, ∑ j ∈ range K, (|b| * g (n + j)) ^ 2 ≤ R)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Θ ω))) :
    Integrable (fun ω => (b * (Θ ω - Z n ω)) ^ 2) μ ∧
      ∀ᵐ ω ∂μ, (μ[fun ω => (b * (Θ ω - Z n ω)) ^ 2 | ℱ n]) ω ≤ R := by
  have hD : ∀ᵐ ω ∂μ, |(b * (Θ ω - Z n ω)) ^ 2| ≤ (|b| * (2 * C)) ^ 2 := by
    filter_upwards [hZ] with ω h1
    have h2 : |Θ ω| ≤ C := le_of_tendsto' h1.abs fun k => hC k ω
    rw [abs_pow, abs_mul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)) 2
    exact (abs_sub _ _).trans (by linarith [hC n ω])
  have hm : AEStronglyMeasurable (fun ω => (b * (Θ ω - Z n ω)) ^ 2) μ :=
    (((h.aestronglyMeasurable_limit hZ).sub
      ((h.adapted n).mono (ℱ.le n)).aestronglyMeasurable).const_mul b).pow 2
  have hi : Integrable (fun ω => (b * (Θ ω - Z n ω)) ^ 2) μ := .of_bound hm _ hD
  refine ⟨hi, ?_⟩
  refine (ae_abs_condExp_le (ℱ.le n) hi (ε := R) fun A hA => ?_).mono
    fun ω hω => (le_abs_self _).trans hω
  have hK (K : ℕ) : ∫ ω in A, (b * (Z (n + K) ω - Z n ω)) ^ 2 ∂μ ≤ R * μ.real A := by
    rcases eq_or_ne (μ A) 0 with hA0 | hA0
    · rw [Measure.restrict_eq_zero.2 hA0, integral_zero_measure, measureReal_def, hA0]
      simp
    have hP := cond_isProbabilityMeasure (μ := μ) hA0
    have h1 : BoundedMartingale (μ[|A]) (laterFiltration ℱ n)
        (fun k ω => b * (Z (n + k) ω - Z n ω)) fun k => |b| * g (n + k) :=
      { start := (h.martingaleRow hA hA0 hδ 0).start
        adapted := fun k => (h.martingaleRow hA hA0 hδ k).adapted k le_rfl
        bound := fun k => cond_absolutelyContinuous.ae_le <| by
          filter_upwards [h.bound (n + k)] with ω hω
          rw [Real.norm_eq_abs, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
          exact mul_le_mul_of_nonneg_left hω (abs_nonneg b)
        centred := fun k => (h.martingaleRow hA hA0 hδ (k + 1)).centred k (Nat.lt_succ_self k) }
    have h2 := (h1.second_moment_le K).trans (hR K)
    have hr : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul, inv_mul_le_iff₀ hr, mul_comm] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hlim : Tendsto (fun K => ∫ ω in A, (b * (Z (n + K) ω - Z n ω)) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω in A, (b * (Θ ω - Z n ω)) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (|b| * (2 * C)) ^ 2) (fun K =>
      ((h.aestronglyMeasurable_scaled n K b).pow 2).restrict) (integrable_const _)
        (fun K => ae_of_all _ fun ω => ?_) (ae_restrict_of_ae ?_)
    · rw [Real.norm_eq_abs, abs_pow, abs_mul]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)) 2
      exact (abs_sub _ _).trans (by linarith [hC n ω, hC (n + K) ω])
    · filter_upwards [hZ] with ω h1
      exact (((h1.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K n) tendsto_id)).sub_const
        _).const_mul b).pow 2
  rw [abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
  exact le_of_tendsto' hlim hK

end SecondMoment

 
structure IsScale (γ b : ℕ → ℝ) (c : ℝ) : Prop where
  summable : Summable fun k => γ k ^ 2
  variance : Tendsto (fun n => b n ^ 2 * ∑' k, γ (n + k) ^ 2) atTop (𝓝 c)
  negligible : Tendsto (fun n => |b n| * ⨆ k, γ (n + k)) atTop (𝓝 0)

theorem IsScale.nonneg {γ b : ℕ → ℝ} {c : ℝ} (h : IsScale γ b c) : 0 ≤ c :=
  ge_of_tendsto' h.variance fun _ => mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

variable {E : Type u} [MeasurableSpace E]




structure GainRecursion (P : Measure (ℕ → E)) (Q : ∀ n, Kernel (Fin n → E) E)
    (K : ∀ n, Kernel ((Fin n → E) × E) E) (γ : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ γ n
  le_one : ∀ n, γ n ≤ 1
  predicts : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P
  update : ∀ n, ∀ᵐ ω ∂P, Q (n + 1) (samplePrefix (n + 1) ω) =
    ENNReal.ofReal (1 - γ n) • Q n (samplePrefix n ω) +
      ENNReal.ofReal (γ n) • K n (samplePrefix n ω, ω n)
  invariant : ∀ n, ∀ᵐ ω ∂P,
    (K n).sectR (samplePrefix n ω) ∘ₘ Q n (samplePrefix n ω) = Q n (samplePrefix n ω)

 
noncomputable def rowMean (K : ∀ n, Kernel ((Fin n → E) × E) E) (f : E → ℝ) (n : ℕ)
    (p : (Fin n → E) × E) : ℝ := ∫ z, f z ∂K n p

 
noncomputable def rowCovariance (Q : ∀ n, Kernel (Fin n → E) E)
    (K : ∀ n, Kernel ((Fin n → E) × E) E) (f g : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∫ y, (rowMean K f n (samplePrefix n ω, y) - forecast Q f n ω) *
    (rowMean K g n (samplePrefix n ω, y) - forecast Q g n ω) ∂Q n (samplePrefix n ω)

variable {P : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E}
  {K : ∀ n, Kernel ((Fin n → E) × E) E} {γ b : ℕ → ℝ} {f g : E → ℝ} {C c : ℝ}

section Rows

variable [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)]

omit [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] in
theorem measurable_rowMean (hf : Measurable f) (n : ℕ) : Measurable (rowMean K f n) :=
  (hf.stronglyMeasurable.integral_kernel (κ := K n)).measurable

omit [∀ n, IsMarkovKernel (Q n)] in
theorem abs_rowMean_le (hC : ∀ y, |f y| ≤ C) (n : ℕ) (p : (Fin n → E) × E) :
    |rowMean K f n p| ≤ C :=
  abs_integral_le_of_abs_le hC

omit [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] in
 
theorem measurable_centredRow (hf : Measurable f) (n : ℕ) :
    Measurable fun p : (Fin n → E) × E => rowMean K f n p - ∫ z, f z ∂Q n p.1 :=
  (measurable_rowMean hf n).sub
    ((hf.stronglyMeasurable.integral_kernel (κ := Q n)).measurable.comp measurable_fst)

theorem abs_centredRow_le (hC : ∀ y, |f y| ≤ C) (n : ℕ) (p : (Fin n → E) × E) :
    |rowMean K f n p - ∫ z, f z ∂Q n p.1| ≤ 2 * C := by
  have h1 : |∫ z, f z ∂Q n p.1| ≤ C := abs_integral_le_of_abs_le hC
  exact (abs_sub _ _).trans (by linarith [abs_rowMean_le (K := K) hC n p])

omit [∀ n, IsMarkovKernel (K n)] in
theorem stronglyMeasurable_rowCovariance (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    StronglyMeasurable[prefixFiltration E n] (rowCovariance Q K f g n) := by
  have h1 : StronglyMeasurable fun x : Fin n → E => ∫ y,
      (rowMean K f n (x, y) - ∫ z, f z ∂Q n x) * (rowMean K g n (x, y) - ∫ z, g z ∂Q n x) ∂Q n x :=
    ((measurable_centredRow (Q := Q) hf n).mul
      (measurable_centredRow (Q := Q) hg n)).stronglyMeasurable.integral_kernel_prod_right'
        (κ := Q n)
  exact h1.comp_measurable (comap_measurable (samplePrefix n))

theorem rowCovariance_self_mem (hC : ∀ y, |f y| ≤ C) (n : ℕ) (ω : ℕ → E) :
    0 ≤ rowCovariance Q K f f n ω ∧ rowCovariance Q K f f n ω ≤ (2 * C) ^ 2 := by
  refine ⟨integral_nonneg fun y => mul_self_nonneg _, (le_abs_self _).trans ?_⟩
  refine abs_integral_le_of_abs_le fun y => ?_
  rw [← sq, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_centredRow_le (Q := Q) hC n (samplePrefix n ω, y)) 2

end Rows

namespace GainRecursion

variable [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)]

 
theorem ae_forecast_succ_sub (h : GainRecursion P Q K γ) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) : ∀ᵐ ω ∂P, forecast Q f (n + 1) ω - forecast Q f n ω =
      γ n * (rowMean K f n (samplePrefix n ω, ω n) - forecast Q f n ω) := by
  filter_upwards [h.update n] with ω hω
  have hi (q : Measure E) [IsProbabilityMeasure q] (c : ℝ) :
      Integrable f (ENNReal.ofReal c • q) :=
    (integrable_of_abs_le hf hC).smul_measure ENNReal.ofReal_ne_top
  have h1 : forecast Q f (n + 1) ω = (1 - γ n) * forecast Q f n ω +
      γ n * rowMean K f n (samplePrefix n ω, ω n) := by
    rw [forecast, hω, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 (h.le_one n)),
      ENNReal.toReal_ofReal (h.nonneg n)]
    rfl
  rw [h1]
  ring

omit [∀ n, IsMarkovKernel (K n)] in
 
theorem ae_integral_rowMean (h : GainRecursion P Q K γ) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) (n : ℕ) : ∀ᵐ ω ∂P,
      ∫ y, rowMean K f n (samplePrefix n ω, y) ∂Q n (samplePrefix n ω) = forecast Q f n ω := by
  filter_upwards [h.invariant n] with ω hω
  have h1 := HilbertCoupling.invariant_average hω (integrable_of_abs_le hf hC)
  exact h1

variable [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]



theorem smallSteps (h : GainRecursion P Q K γ) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
    SmallSteps P (prefixFiltration E) (forecast Q f)
      (fun n ω => γ n ^ 2 * rowCovariance Q K f f n ω) fun n => 2 * C * γ n where
  adapted n := stronglyMeasurable_forecast hf n
  adapted_variance n := (stronglyMeasurable_rowCovariance hf hf n).const_mul _
  bound n := by
    filter_upwards [h.ae_forecast_succ_sub hf hC n] with ω hω
    rw [hω, abs_mul, abs_of_nonneg (h.nonneg n), mul_comm (2 * C)]
    exact mul_le_mul_of_nonneg_left (abs_centredRow_le (Q := Q) hC n (samplePrefix n ω, ω n))
      (h.nonneg n)
  centred n := by
    have hm := (measurable_centredRow (Q := Q) (K := K) hf n).const_mul (γ n)
    have hb (p : (Fin n → E) × E) : |γ n * (rowMean K f n p - ∫ z, f z ∂Q n p.1)| ≤
        γ n * (2 * C) := by
      rw [abs_mul, abs_of_nonneg (h.nonneg n)]
      exact mul_le_mul_of_nonneg_left (abs_centredRow_le hC n p) (h.nonneg n)
    have h1 := condExp_congr_ae (m := prefixFiltration E n) (h.ae_forecast_succ_sub hf hC n)
    have h2 := DirectPosterior.condExp_of_condDistrib (measurable_samplePrefix n)
      (measurable_pi_apply n) (h.predicts n)
      (g := fun p => γ n * (rowMean K f n p - ∫ z, f z ∂Q n p.1)) hm.stronglyMeasurable
      (.of_bound (hm.comp ((measurable_samplePrefix n).prodMk
        (measurable_pi_apply n))).aestronglyMeasurable _ (ae_of_all _ fun ω => hb _))
    filter_upwards [h1, h2, h.ae_integral_rowMean hf hC n] with ω h3 h4 h5
    refine h3.trans (h4.trans ?_)
    have h6 : Integrable (fun y => rowMean K f n (samplePrefix n ω, y))
        (Q n (samplePrefix n ω)) :=
      integrable_of_abs_le ((measurable_rowMean hf n).comp measurable_prodMk_left)
        fun y => abs_rowMean_le hC n _
    change ∫ y, γ n * (rowMean K f n (samplePrefix n ω, y) - forecast Q f n ω)
      ∂Q n (samplePrefix n ω) = 0
    rw [integral_const_mul, integral_sub h6 (integrable_const _), h5]
    simp
  variance n := by
    have hm := ((measurable_centredRow (Q := Q) (K := K) hf n).const_mul (γ n)).pow_const 2
    have hb (p : (Fin n → E) × E) : |(γ n * (rowMean K f n p - ∫ z, f z ∂Q n p.1)) ^ 2| ≤
        (γ n * (2 * C)) ^ 2 := by
      rw [abs_pow, abs_mul, abs_of_nonneg (h.nonneg n)]
      exact pow_le_pow_left₀ (mul_nonneg (h.nonneg n) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_centredRow_le hC n p) (h.nonneg n)) 2
    have h1 : (fun ω => (forecast Q f (n + 1) ω - forecast Q f n ω) ^ 2) =ᵐ[P] fun ω =>
        (γ n * (rowMean K f n (samplePrefix n ω, ω n) - forecast Q f n ω)) ^ 2 :=
      (h.ae_forecast_succ_sub hf hC n).mono fun ω hω => by simp only [hω]
    have h2 := DirectPosterior.condExp_of_condDistrib (measurable_samplePrefix n)
      (measurable_pi_apply n) (h.predicts n)
      (g := fun p => (γ n * (rowMean K f n p - ∫ z, f z ∂Q n p.1)) ^ 2) hm.stronglyMeasurable
      (.of_bound (hm.comp ((measurable_samplePrefix n).prodMk
        (measurable_pi_apply n))).aestronglyMeasurable _ (ae_of_all _ fun ω => hb _))
    filter_upwards [condExp_congr_ae (m := prefixFiltration E n) h1, h2] with ω h3 h4
    refine h3.trans (h4.trans ?_)
    change ∫ y, (γ n * (rowMean K f n (samplePrefix n ω, y) - forecast Q f n ω)) ^ 2
      ∂Q n (samplePrefix n ω) = _
    rw [rowCovariance, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)

theorem martingale (h : GainRecursion P Q K γ) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
    Martingale (forecast Q f) (prefixFiltration E) P :=
  martingale_of_condExp_sub_eq_zero_nat (stronglyMeasurable_forecast hf)
    (integrable_forecast hf hC) (h.smallSteps hf hC).centred

 
theorem isCid (h : GainRecursion P Q K γ) : IsCid P :=
  (isCid_iff_martingale h.predicts).2 fun _ hf ⟨_, hC⟩ => h.martingale hf hC

 
theorem ae_tendsto_condExp_exp (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {Θ V : (ℕ → E) → ℝ}
    (hΘ : ∀ᵐ ω ∂P, Tendsto (fun n => forecast Q f n ω) atTop (𝓝 (Θ ω)))
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => rowCovariance Q K f f n ω) atTop (𝓝 (V ω))) (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[fun ω => Complex.exp (((t * (b n * (Θ ω - forecast Q f n ω)) : ℝ) : ℂ) * Complex.I) |
        prefixFiltration E n]) ω) atTop (𝓝 (Real.exp (-(t ^ 2 / 2 * (c * V ω))) : ℂ)) := by
  obtain ⟨S, hS⟩ := hb.variance.bddAbove_range
  have hS' (n : ℕ) : b n ^ 2 * ∑' k, γ (n + k) ^ 2 ≤ S := hS ⟨n, rfl⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary E))
  have hr (n : ℕ) (ω : ℕ → E) := rowCovariance_self_mem (Q := Q) (K := K) hC n ω
  have hs (n : ℕ) : Summable fun k => γ (n + k) ^ 2 := by
    simpa only [add_comm n] using (summable_nat_add_iff n).2 hb.summable
  have hbs (n : ℕ) : HasSum (fun k => b n ^ 2 * γ (n + k) ^ 2) (b n ^ 2 * ∑' k, γ (n + k) ^ 2) :=
    (hs n).hasSum.mul_left _
  have hle (n j : ℕ) (ω : ℕ → E) : b n ^ 2 * (γ (n + j) ^ 2 * rowCovariance Q K f f (n + j) ω) ≤
      b n ^ 2 * γ (n + j) ^ 2 * (2 * C) ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr _ _).2 (by positivity)
  have h0 (n j : ℕ) (ω : ℕ → E) :
      0 ≤ b n ^ 2 * (γ (n + j) ^ 2 * rowCovariance Q K f f (n + j) ω) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hr _ _).1)
  have hvs (n : ℕ) (ω : ℕ → E) :
      Summable fun j => b n ^ 2 * (γ (n + j) ^ 2 * rowCovariance Q K f f (n + j) ω) :=
    .of_nonneg_of_le (fun j => h0 n j ω) (fun j => hle n j ω) ((hbs n).summable.mul_right _)
  have hT0 (n : ℕ) : 0 ≤ ∑' k, γ (n + k) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hS0 : 0 ≤ S := (mul_nonneg (sq_nonneg _) (hT0 0)).trans (hS' 0)
  have hsup (n k : ℕ) : γ (n + k) ≤ ⨆ k, γ (n + k) := le_ciSup (f := fun k => γ (n + k)) ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact h.le_one _⟩ k
  set W : ℕ → (ℕ → E) → ℝ := fun n ω =>
    ∑' j, b n ^ 2 * (γ (n + j) ^ 2 * rowCovariance Q K f f (n + j) ω) with hW
  set w : ℕ → (ℕ → E) → ℝ := fun n ω =>
    b n ^ 2 * (∑' k, γ (n + k) ^ 2) * rowCovariance Q K f f n ω with hw
  have h1 (n k : ℕ) : |b n| * (2 * C * γ (n + k)) ≤ 2 * C * (|b n| * ⨆ k, γ (n + k)) := by
    calc |b n| * (2 * C * γ (n + k)) = 2 * C * (|b n| * γ (n + k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsup n k) (abs_nonneg _))
        (by positivity)
  have h2 : Tendsto (fun n => 2 * C * (|b n| * ⨆ k, γ (n + k))) atTop (𝓝 0) := by
    simpa using hb.negligible.const_mul (2 * C)
  have h3 (n : ℕ) : ∀ᵐ ω ∂P, ∀ L, ∑ j ∈ range L, b n ^ 2 * (γ (n + j) ^ 2 *
      rowCovariance Q K f f (n + j) ω) ≤ S * (2 * C) ^ 2 := ae_of_all _ fun ω L => by
    refine (sum_le_sum fun j _ => hle n j ω).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hS' n)) (sq_nonneg _)
    exact sum_le_hasSum _ (fun j _ => by positivity) (hbs n)
  have h4 (n : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun L => ∑ j ∈ range L, b n ^ 2 * (γ (n + j) ^ 2 *
      rowCovariance Q K f f (n + j) ω)) atTop (𝓝 (W n ω)) :=
    ae_of_all _ fun ω => (hvs n ω).hasSum.tendsto_sum_nat
  have h5 (n : ℕ) : StronglyMeasurable[prefixFiltration E n] (w n) :=
    (stronglyMeasurable_rowCovariance hf hf n).const_mul _
  have h6 (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ w n ω ∧ w n ω ≤ S * (2 * C) ^ 2 := ae_of_all _ fun ω =>
    ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (hT0 n)) (hr n ω).1,
      mul_le_mul (hS' n) (hr n ω).2 (hr n ω).1 hS0⟩
  have h7 : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω - w n ω) atTop (𝓝 0) := by
    filter_upwards [hV] with ω hω
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hω (ε / (4 * (S + 1))) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h8 (j : ℕ) : ‖b n ^ 2 * (γ (n + j) ^ 2 * rowCovariance Q K f f (n + j) ω) -
        b n ^ 2 * γ (n + j) ^ 2 * rowCovariance Q K f f n ω‖ ≤
          b n ^ 2 * γ (n + j) ^ 2 * (ε / (2 * (S + 1))) := by
      rw [← mul_assoc, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h9 := hN (n + j) (hn.trans (Nat.le_add_right n j))
      have h10 := hN n hn
      rw [← dist_eq_norm]
      refine (dist_triangle_right _ _ (V ω)).trans ((add_le_add h9.le h10.le).trans (le_of_eq ?_))
      field_simp
      ring
    have h9 := tsum_of_norm_bounded ((hbs n).mul_right (ε / (2 * (S + 1)))) h8
    rw [(hvs n ω).tsum_sub ((hbs n).summable.mul_right _), tsum_mul_right, (hbs n).tsum_eq] at h9
    rw [dist_zero_right]
    refine h9.trans_lt ((mul_le_mul_of_nonneg_right (hS' n) (by positivity)).trans_lt ?_)
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h8 : ∀ᵐ ω ∂P, Tendsto (fun n => w n ω) atTop (𝓝 (c * V ω)) := by
    filter_upwards [hV] with ω hω
    exact hb.variance.mul hω
  exact (h.smallSteps hf hC).ae_tendsto_condExp_exp h1 h2 h3 hΘ h4 h5 h6 h7 h8 t

end GainRecursion

end CovarianceLoss.GeneralGains
