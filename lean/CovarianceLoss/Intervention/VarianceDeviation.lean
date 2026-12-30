import CovarianceLoss.Intervention.Coverage
import CovarianceLoss.Intervention.HilbertCLT












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ} (P : Measure E) [IsProbabilityMeasure P] {f g : E → ℝ} {B G : ℝ}

theorem abs_integral_le_of_abs_le {q : Measure E} [IsProbabilityMeasure q] {k : E → ℝ} {C : ℝ}
    (hk : ∀ y, |k y| ≤ C) : |∫ y, k y ∂q| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := k) (C := C) (ae_of_all _ hk)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1

theorem variance_eq_integral_sq_sub {q : Measure E} [IsProbabilityMeasure q] (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) : Var[f; q] = ∫ y, f y ^ 2 ∂q - (∫ y, f y ∂q) ^ 2 := by
  rw [variance_eq_sub (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))]
  rfl

theorem measurable_integral_opinion (R : HarmonicRule E a) (hg : Measurable g) (n : ℕ) :
    Measurable fun ω : ℕ → E => ∫ y, g y ∂(R.opinion n (samplePrefix n ω)) :=
  (hg.stronglyMeasurable.integral_kernel (κ := R.opinion n)).measurable.comp
    (measurable_samplePrefix n)

theorem measurable_variance_opinion (R : HarmonicRule E a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    Measurable fun ω : ℕ → E => Var[f; R.opinion n (samplePrefix n ω)] := by
  have h (ω : ℕ → E) := variance_eq_integral_sq_sub (q := R.opinion n (samplePrefix n ω)) hf hB
  simp only [h]
  exact (measurable_integral_opinion R (hf.pow_const 2) n).sub
    ((measurable_integral_opinion R hf n).pow_const 2)

 
theorem integral_sq_opinion_sub_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hg : Measurable g)
    (hG : ∀ y, |g y| ≤ G) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (∫ y, g y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, g y ∂P) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      2 * G ^ 2 * (1 / n + 4 * ((a + m n) / (a + n)) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := (a + m n) / (a + n) with hr
  have hgL : MemLp g 2 P := MemLp.of_bound hg.aestronglyMeasurable G (ae_of_all _ hG)
  have hem : Measurable fun ω : ℕ → E => empMean g n (samplePrefix n ω) :=
    (measurable_empMean hg n).comp (measurable_samplePrefix n)
  have hsamp : ∫ ω, (empMean g n (samplePrefix n ω) - ∫ y, g y ∂P) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) = Var[g; P] / n := by
    have h1 := integral_sq_empMean_sub (P := P) hg hgL hn
    simp only [mul_pow, Real.sq_sqrt hn'.le] at h1
    rw [integral_const_mul] at h1
    rw [← h1, mul_div_cancel_left₀ _ hn'.ne']
  have hempB (x : Fin n → E) : |empMean g n x| ≤ G :=
    norm_empiricalMean_le (Ψ := g) (B := G) hG hn x
  have hbd {X : (ℕ → E) → ℝ} (hX : Measurable X) (hXG : ∀ ω, |X ω| ≤ G) :
      Integrable (fun ω => (X ω - ∫ y, g y ∂P) ^ 2) (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound ((hX.sub_const _).pow_const 2).aestronglyMeasurable ((2 * G) ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [hXG ω, abs_integral_le_of_abs_le (q := P) hG]
  have hpt (ω : ℕ → E) : (∫ y, g y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, g y ∂P) ^ 2 ≤
      2 * (empMean g n (samplePrefix n ω) - ∫ y, g y ∂P) ^ 2 + 2 * (2 * G * r) ^ 2 := by
    have h1 := M.norm_centering_le ha hm hg.stronglyMeasurable hG hn (samplePrefix n ω)
    rw [empiricalMean_real, Real.norm_eq_abs, mul_div_assoc] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [sq_nonneg ((∫ y, g y ∂(R.opinion n (samplePrefix n ω)) -
      empMean g n (samplePrefix n ω)) - (empMean g n (samplePrefix n ω) - ∫ y, g y ∂P))]
  have hint := (hbd hem fun ω => hempB _).const_mul 2
  refine (integral_mono (hbd (measurable_integral_opinion R hg n) fun ω =>
    abs_integral_le_of_abs_le hG) (hint.add (integrable_const _)) hpt).trans ?_
  rw [integral_add' hint (integrable_const _), integral_const_mul, hsamp, integral_const,
    probReal_univ, one_smul]
  have h3 : Var[g; P] ≤ G ^ 2 := by
    refine (variance_le_expectation_sq hg.aestronglyMeasurable).trans ?_
    refine (integral_mono hgL.integrable_sq (integrable_const (G ^ 2)) fun y => ?_).trans ?_
    · change g y ^ 2 ≤ G ^ 2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hG y) 2
    · rw [integral_const, probReal_univ, one_smul]
  have h4 : Var[g; P] / n ≤ G ^ 2 / n := div_le_div_of_nonneg_right h3 hn'.le
  calc 2 * (Var[g; P] / n) + 2 * (2 * G * r) ^ 2
      ≤ 2 * (G ^ 2 / n) + 2 * (2 * G * r) ^ 2 := by linarith
    _ = 2 * G ^ 2 * (1 / n + 4 * r ^ 2) := by ring

 
theorem integral_sq_variance_sub_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      20 * B ^ 4 * (1 / n + 4 * ((a + m n) / (a + n)) ^ 2) := by
  have hB2 (y : E) : |f y ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have h1 := integral_sq_opinion_sub_le M P ha hm (hf.pow_const 2) hB2 hn
  have h2 := integral_sq_opinion_sub_le M P ha hm hf hB hn
  have hbd {k : E → ℝ} {K : ℝ} (hk : Measurable k) (hK : ∀ y, |k y| ≤ K) :
      Integrable (fun ω => (∫ y, k y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, k y ∂P) ^ 2)
        (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound (((measurable_integral_opinion R hk n).sub_const _).pow_const
      2).aestronglyMeasurable ((2 * K) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [abs_integral_le_of_abs_le (q := P) hK,
      abs_integral_le_of_abs_le (q := R.opinion n (samplePrefix n ω)) hK]
  have hpt (ω : ℕ → E) : (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]) ^ 2 ≤
      2 * (∫ y, f y ^ 2 ∂(R.opinion n (samplePrefix n ω)) - ∫ y, f y ^ 2 ∂P) ^ 2 +
        8 * B ^ 2 * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, f y ∂P) ^ 2 := by
    rw [variance_eq_integral_sq_sub hf hB, variance_eq_integral_sq_sub hf hB]
    set s := ∫ y, f y ^ 2 ∂(R.opinion n (samplePrefix n ω)) - ∫ y, f y ^ 2 ∂P with hs
    set u := ∫ y, f y ∂(R.opinion n (samplePrefix n ω)) with hu
    set w := ∫ y, f y ∂P with hw
    have h3 : |u + w| ≤ 2 * B := (abs_add_le _ _).trans (by
      linarith [abs_integral_le_of_abs_le (q := P) hB,
        abs_integral_le_of_abs_le (q := R.opinion n (samplePrefix n ω)) hB])
    have h4 : (u + w) ^ 2 ≤ (2 * B) ^ 2 := by
      rw [← sq_abs (u + w)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h5 : (∫ y, f y ^ 2 ∂(R.opinion n (samplePrefix n ω)) - u ^ 2 -
        (∫ y, f y ^ 2 ∂P - w ^ 2)) = s - (u - w) * (u + w) := by
      rw [hs]
      ring
    rw [h5]
    have h6 : ((u - w) * (u + w)) ^ 2 ≤ (u - w) ^ 2 * (2 * B) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    nlinarith [sq_nonneg (s + (u - w) * (u + w))]
  have hi1 := (hbd (hf.pow_const 2) hB2).const_mul 2
  have hi2 := (hbd hf hB).const_mul (8 * B ^ 2)
  have hVi : Integrable (fun ω => (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]) ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    (hi1.add hi2).mono' (((measurable_variance_opinion R hf hB n).sub_const _).pow_const
      2).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  refine (integral_mono hVi (hi1.add hi2) hpt).trans ?_
  rw [integral_add' hi1 hi2, integral_const_mul, integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * B ^ 2)
  calc _ ≤ 2 * (2 * (B ^ 2) ^ 2 * (1 / n + 4 * ((a + m n) / (a + n)) ^ 2)) +
        8 * B ^ 2 * (2 * B ^ 2 * (1 / n + 4 * ((a + m n) / (a + n)) ^ 2)) := by linarith
    _ = _ := by ring



theorem measureReal_abs_variance_sub_le (ha : 0 ≤ a) (hm : M.WithinBudget m) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (hm0 : 0 ≤ m n) (hmn : m n ≤ n) {d : ℝ}
    (hd : 0 < d) :
    (Measure.infinitePi fun _ : ℕ => P).real
        {ω | d < |Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]|} ≤
      (100 + 80 * a) * B ^ 4 * ((1 + m n) / n) / d ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := integral_sq_variance_sub_le M P ha hm hf hB hn
  have hvm := (measurable_variance_opinion R hf hB n).sub_const Var[f; P]
  have hr0 : 0 ≤ (a + m n) / (a + n) := by positivity
  have hr1 : (a + m n) / (a + n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hr2 : (a + m n) / (a + n) ≤ (1 + a) * ((1 + m n) / n) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn']
    have h2 : a + m n ≤ (1 + a) * (1 + m n) := by nlinarith
    calc (a + m n) * n ≤ (1 + a) * (1 + m n) * n := mul_le_mul_of_nonneg_right h2 hn'.le
      _ ≤ (1 + a) * (1 + m n) * (a + n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hr3 : 1 / (n : ℝ) + 4 * ((a + m n) / (a + n)) ^ 2 ≤ (5 + 4 * a) * ((1 + m n) / n) := by
    have h2 : ((a + m n) / (a + n)) ^ 2 ≤ (a + m n) / (a + n) := by
      rw [sq]
      exact mul_le_of_le_one_left hr0 hr1
    have h3 : 1 / (n : ℝ) ≤ (1 + m n) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
    linarith
  have hint : Integrable (fun ω => (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]) ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound (hvm.pow_const 2).aestronglyMeasurable ((2 * B ^ 2) ^ 2)
      (ae_of_all _ fun ω => ?_)
    have hv {q : Measure E} [IsProbabilityMeasure q] : |Var[f; q]| ≤ B ^ 2 := by
      rw [abs_of_nonneg (variance_nonneg _ _), variance_eq_integral_sq_sub hf hB]
      have h2 : |∫ y, f y ^ 2 ∂q| ≤ B ^ 2 := abs_integral_le_of_abs_le fun y => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
      linarith [le_abs_self (∫ y, f y ^ 2 ∂q), sq_nonneg (∫ y, f y ∂q)]
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    linarith [hv (q := P), hv (q := R.opinion n (samplePrefix n ω))]
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint (d ^ 2)
  have h3 : (Measure.infinitePi fun _ : ℕ => P).real
      {ω | d < |Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]|} ≤
      (Measure.infinitePi fun _ : ℕ => P).real
        {ω | d ^ 2 ≤ (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]) ^ 2} :=
    measureReal_mono fun ω hω => by
      rw [Set.mem_ofPred_eq, ← sq_abs (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P])]
      exact pow_le_pow_left₀ hd.le (le_of_lt hω) 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg d)).trans (h2.trans (h1.trans ?_))
  calc 20 * B ^ 4 * (1 / n + 4 * ((a + m n) / (a + n)) ^ 2)
      ≤ 20 * B ^ 4 * ((5 + 4 * a) * ((1 + m n) / n)) :=
        mul_le_mul_of_nonneg_left hr3 (by positivity)
    _ = (100 + 80 * a) * B ^ 4 * ((1 + m n) / n) := by ring

end CovarianceLoss.Intervention
