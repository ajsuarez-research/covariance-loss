import CovarianceLoss.GaussianInterval.BootstrapProcess
import CovarianceLoss.Intervention.VarianceDeviation













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval

universe u

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ} {B : ℝ}

 
noncomputable def empVariance (f : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  empMean (fun y => f y ^ 2) n x - empMean f n x ^ 2

theorem integral_empiricalLaw (hf : Measurable f) {n : ℕ} (x : Fin n → E) :
    ∫ y, f y ∂(empiricalLaw x) = empMean f n x := by
  rw [empiricalLaw, integral_weightedAtoms x (fun _ => by positivity) hf.stronglyMeasurable,
    empMean, Finset.mul_sum]
  rfl

 
theorem empVariance_eq_variance (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} [NeZero n]
    (x : Fin n → E) : empVariance f n x = Var[f; empiricalLaw x] := by
  rw [variance_eq_integral_sq_sub hf hB, integral_empiricalLaw hf, integral_empiricalLaw
    (hf.pow_const 2), empVariance]

theorem measurable_empVariance (hf : Measurable f) (n : ℕ) : Measurable (empVariance f n) :=
  (measurable_empMean (hf.pow_const 2) n).sub ((measurable_empMean hf n).pow_const 2)

omit [MeasurableSpace E] in
theorem abs_empMean_le (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    |empMean f n x| ≤ B :=
  norm_empiricalMean_le (Ψ := f) (B := B) hB hn x

omit [MeasurableSpace E] in
theorem abs_sq_le (hB : ∀ y, |f y| ≤ B) (y : E) : |f y ^ 2| ≤ B ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2

section Forecast

variable {a : ℝ} {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ}

 
theorem abs_variance_opinion_sub_empVariance_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    |Var[f; R.opinion n x] - empVariance f n x| ≤ 6 * B ^ 2 * ((a + m n) / (a + n)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (x ⟨0, hn⟩))
  have h1 := M.norm_centering_le ha hm hf.stronglyMeasurable hB hn x
  have h2 := M.norm_centering_le ha hm (hf.pow_const 2).stronglyMeasurable (abs_sq_le hB) hn x
  rw [empiricalMean_real, Real.norm_eq_abs, mul_div_assoc] at h1 h2
  rw [variance_eq_integral_sq_sub hf hB, empVariance]
  set r := (a + m n) / (a + n) with hr
  set u := ∫ y, f y ∂(R.opinion n x) with hu
  set w := empMean f n x with hw
  have h3 : |u + w| ≤ 2 * B := (abs_add_le _ _).trans (by
    linarith [abs_integral_le_of_abs_le (q := R.opinion n x) hB, abs_empMean_le hB hn x])
  have h4 : |u ^ 2 - w ^ 2| ≤ 2 * B * r * (2 * B) := by
    rw [sq_sub_sq, mul_comm, abs_mul]
    exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h5 : ∫ y, f y ^ 2 ∂(R.opinion n x) - u ^ 2 - (empMean (fun y => f y ^ 2) n x - w ^ 2) =
      (∫ y, f y ^ 2 ∂(R.opinion n x) - empMean (fun y => f y ^ 2) n x) - (u ^ 2 - w ^ 2) := by
    ring
  rw [h5]
  refine (abs_sub _ _).trans ((add_le_add h2 h4).trans (le_of_eq ?_))
  ring

end Forecast

section Sampling

variable (P : Measure E) [IsProbabilityMeasure P]

theorem variance_le_sq_of_abs_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    Var[f; P] ≤ B ^ 2 := by
  rw [variance_eq_integral_sq_sub hf hB]
  linarith [le_abs_self (∫ y, f y ^ 2 ∂P), abs_integral_le_of_abs_le (q := P) (abs_sq_le hB),
    sq_nonneg (∫ y, f y ∂P)]

 
theorem integral_sq_empMean_sub_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    (hn : 0 < n) :
    ∫ ω, (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ B ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := integral_sq_empMean_sub (P := P) hf
    (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)) hn
  simp only [mul_pow, Real.sq_sqrt hn'.le] at h1
  rw [integral_const_mul] at h1
  rw [le_div_iff₀ hn', mul_comm, h1]
  exact variance_le_sq_of_abs_le P hf hB

theorem integrable_sq_empMean_sub (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    (hn : 0 < n) :
    Integrable (fun ω : ℕ → E => (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) := by
  refine Integrable.of_bound ((((measurable_empMean hf n).comp
    (measurable_samplePrefix n)).sub_const _).pow_const 2).aestronglyMeasurable ((2 * B) ^ 2)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  linarith [abs_empMean_le hB hn (samplePrefix n ω), abs_integral_le_of_abs_le (q := P) hB]

 
theorem integral_sq_empVariance_sub_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    (hn : 0 < n) :
    Integrable (fun ω : ℕ → E => (empVariance f n (samplePrefix n ω) - Var[f; P]) ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) ∧
    ∫ ω, (empVariance f n (samplePrefix n ω) - Var[f; P]) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 10 * B ^ 4 / n := by
  have h1 := integral_sq_empMean_sub_le P (hf.pow_const 2) (abs_sq_le hB) hn
  have h2 := integral_sq_empMean_sub_le P hf hB hn
  have i1 := (integrable_sq_empMean_sub P (hf.pow_const 2) (abs_sq_le hB) hn).const_mul 2
  have i2 := (integrable_sq_empMean_sub P hf hB hn).const_mul (8 * B ^ 2)
  have hpt (ω : ℕ → E) : (empVariance f n (samplePrefix n ω) - Var[f; P]) ^ 2 ≤
      2 * (empMean (fun y => f y ^ 2) n (samplePrefix n ω) - ∫ y, f y ^ 2 ∂P) ^ 2 +
        8 * B ^ 2 * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) ^ 2 := by
    rw [variance_eq_integral_sq_sub hf hB, empVariance]
    set s := empMean (fun y => f y ^ 2) n (samplePrefix n ω) - ∫ y, f y ^ 2 ∂P with hs
    set u := empMean f n (samplePrefix n ω) with hu
    set w := ∫ y, f y ∂P with hw
    have h3 : |u + w| ≤ 2 * B := (abs_add_le _ _).trans (by
      linarith [abs_integral_le_of_abs_le (q := P) hB, abs_empMean_le hB hn (samplePrefix n ω)])
    have h4 : (u + w) ^ 2 ≤ (2 * B) ^ 2 := by
      rw [← sq_abs (u + w)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h5 : empMean (fun y => f y ^ 2) n (samplePrefix n ω) - u ^ 2 -
        (∫ y, f y ^ 2 ∂P - w ^ 2) = s - (u - w) * (u + w) := by
      rw [hs]
      ring
    rw [h5]
    have h6 : ((u - w) * (u + w)) ^ 2 ≤ (u - w) ^ 2 * (2 * B) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    nlinarith [sq_nonneg (s + (u - w) * (u + w))]
  have hi : Integrable (fun ω : ℕ → E => (empVariance f n (samplePrefix n ω) - Var[f; P]) ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    (i1.add i2).mono' ((((measurable_empVariance hf n).comp
      (measurable_samplePrefix n)).sub_const _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  refine ⟨hi, (integral_mono hi (i1.add i2) hpt).trans ?_⟩
  rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * B ^ 2)
  calc _ ≤ 2 * ((B ^ 2) ^ 2 / n) + 8 * B ^ 2 * (B ^ 2 / n) := by linarith
    _ = 10 * B ^ 4 / n := by ring



theorem measureReal_abs_empVariance_sub_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hc3 : c ^ 3 = 1 / n) :
    (Measure.infinitePi fun _ : ℕ => P).real
        {ω | c < |empVariance f n (samplePrefix n ω) - Var[f; P]|} ≤ 10 * B ^ 4 * c := by
  obtain ⟨hi, h1⟩ := integral_sq_empVariance_sub_le P hf hB hn
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hi (c ^ 2)
  have h3 : (Measure.infinitePi fun _ : ℕ => P).real
      {ω | c < |empVariance f n (samplePrefix n ω) - Var[f; P]|} ≤
      (Measure.infinitePi fun _ : ℕ => P).real
        {ω | c ^ 2 ≤ (empVariance f n (samplePrefix n ω) - Var[f; P]) ^ 2} :=
    measureReal_mono fun ω hω => by
      rw [Set.mem_ofPred_eq, ← sq_abs (empVariance f n (samplePrefix n ω) - Var[f; P])]
      exact pow_le_pow_left₀ hc.le (le_of_lt hω) 2
  have h4 := (mul_le_mul_of_nonneg_left h3 (sq_nonneg c)).trans (h2.trans h1)
  have h5 : 10 * B ^ 4 / n = c ^ 2 * (10 * B ^ 4 * c) := by
    calc 10 * B ^ 4 / n = 10 * B ^ 4 * (1 / n) := by ring
      _ = c ^ 2 * (10 * B ^ 4 * c) := by
          rw [← hc3]
          ring
  rw [h5] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

end Sampling

section GoodEvent

variable {a : ℝ} {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} (P : Measure E)



theorem abs_variance_opinion_sub_le_of_good (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) {c d : ℝ}
    (hc3 : c ^ 3 = 1 / n) (hd : 0 < d) (hd1 : d ≤ 1) (hd3 : d ^ 3 = (1 + m n) / n)
    (x : Fin n → E) (hx : |empVariance f n x - Var[f; P]| ≤ c) :
    |Var[f; R.opinion n x] - Var[f; P]| ≤ (6 * B ^ 2 * max a 1 + 1) * d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty E := ⟨x ⟨0, hn⟩⟩
  have hm0 := hm.nonneg n
  have hmax1 : a ≤ max a 1 := le_max_left _ _
  have hmax2 : 1 ≤ max a 1 := le_max_right _ _
  have h1 : (a + m n) / (a + n) ≤ max a 1 * d := by
    have h2 : (a + m n) / (a + n) ≤ max a 1 * d ^ 3 := by
      rw [hd3, mul_div_assoc', div_le_div_iff₀ (by positivity) hn']
      have h3 : a + m n ≤ max a 1 * (1 + m n) := by nlinarith
      calc (a + m n) * n ≤ max a 1 * (1 + m n) * n := mul_le_mul_of_nonneg_right h3 hn'.le
        _ ≤ max a 1 * (1 + m n) * (a + n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_of_le_one hd.le hd1 (by norm_num)
  have h2 : c ≤ d := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hd.le ?_
    rw [hc3, hd3]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have h3 := abs_variance_opinion_sub_empVariance_le M ha hm hf hB hn x
  refine (abs_sub_le _ (empVariance f n x) _).trans ((add_le_add h3 hx).trans ?_)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * B ^ 2)
  calc 6 * B ^ 2 * ((a + m n) / (a + n)) + c ≤ 6 * B ^ 2 * (max a 1 * d) + d := by linarith
    _ = (6 * B ^ 2 * max a 1 + 1) * d := by ring

end GoodEvent

end CovarianceLoss.Intervention
