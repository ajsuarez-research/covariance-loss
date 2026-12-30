import CovarianceLoss.HarmonicCoupling

open MeasureTheory ProbabilityTheory CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

noncomputable def rowTotal (n k : ℕ) (x : Fin n → E) (y : ℕ → E) : Measure E :=
  ∑ i ∈ Finset.range k, R.futureSmoothing n i (withStart x i y, y i)

theorem rowTotal_apply (n k : ℕ) (x : Fin n → E) (y : ℕ → E) (A : Set E) :
    R.rowTotal n k x y A =
      ∑ i ∈ Finset.range k, R.futureSmoothing n i (withStart x i y, y i) A := by
  rw [rowTotal, sum_apply]

theorem rowTotal_univ (n k : ℕ) (x : Fin n → E) (y : ℕ → E) :
    R.rowTotal n k x y Set.univ = k := by
  simp [rowTotal_apply]

theorem measurable_rowTotal (n k : ℕ) :
    Measurable (fun z : (Fin n → E) × (ℕ → E) ↦ R.rowTotal n k z.1 z.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [rowTotal_apply]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hm : Measurable (fun z : (Fin n → E) × (ℕ → E) ↦ withStart z.1 i z.2) :=
    measurable_fst.prodMk (Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp measurable_snd)
  exact ((R.futureSmoothing n i).measurable_coe hA).comp
    (hm.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem finite_update_sum (ha : 0 < a) (n k : ℕ) (x : Fin n → E) (y : ℕ → E) :
    ENNReal.ofReal (a + n + k) • R.future n k (withStart x k y) =
      ENNReal.ofReal (a + n) • R.opinion n x + R.rowTotal n k x y := by
  induction k with
  | zero =>
      have hz : withStart x 0 y = start x := Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
      simp [hz, R.future_zero, rowTotal]
  | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, withStart_succ, R.future_scaled_update ha, ih, add_assoc]
      unfold rowTotal
      rw [Finset.sum_range_succ]

noncomputable def horizonMeasure (n k : ℕ) (t : ℝ) (x : Fin n → E) (y : ℕ → E) : Measure E :=
  let c := t / (a + n + k)
  ENNReal.ofReal (1 - c * k) • R.opinion n x + ENNReal.ofReal c • R.rowTotal n k x y

theorem measurable_horizonMeasure (n k : ℕ) (t : ℝ) :
    Measurable (fun z : (Fin n → E) × (ℕ → E) ↦ R.horizonMeasure n k t z.1 z.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [horizonMeasure, add_apply, smul_apply, smul_eq_mul]
  exact (measurable_const.mul (((R.opinion n).measurable_coe hA).comp measurable_fst)).add
    (measurable_const.mul ((Measure.measurable_coe hA).comp (R.measurable_rowTotal n k)))

theorem horizonMeasure_probability (ha : 0 < a) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hk : t * k ≤ a + n + k) (x : Fin n → E) (y : ℕ → E) :
    IsProbabilityMeasure (R.horizonMeasure n k t x y) := by
  have h : t / (a + n + k) * k ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).mpr hk
  refine ⟨?_⟩
  simp only [horizonMeasure, add_apply, smul_apply, smul_eq_mul, R.rowTotal_univ,
    measure_univ, mul_one, ← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sub_nonneg.mpr h)
    (by positivity), sub_add_cancel, ENNReal.ofReal_one]

theorem horizonMeasure_balance (ha : 0 < a) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hk : t * k ≤ a + n + k) (x : Fin n → E) (y : ℕ → E) :
    R.horizonMeasure n k t x y + ENNReal.ofReal t • R.opinion n x =
      R.opinion n x + ENNReal.ofReal t • R.future n k (withStart x k y) := by
  let c := t / (a + n + k)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * (a + n + k) = t := div_mul_cancel₀ _ (by positivity)
  have h : c * k ≤ 1 := by
    unfold c
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).mpr hk
  have hx : ENNReal.ofReal t • R.future n k (withStart x k y) =
      ENNReal.ofReal (c * (a + n)) • R.opinion n x + ENNReal.ofReal c • R.rowTotal n k x y := by
    rw [ENNReal.ofReal_mul hc, mul_smul, ← smul_add, ← R.finite_update_sum ha,
      smul_smul, ← ENNReal.ofReal_mul hc, he]
  have hw : ENNReal.ofReal (1 - c * k) + ENNReal.ofReal t = 1 + ENNReal.ofReal (c * (a + n)) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) ht,
      show 1 - c * k + t = 1 + c * (a + n) by linarith,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  change ENNReal.ofReal (1 - c * k) • R.opinion n x + ENNReal.ofReal c • R.rowTotal n k x y +
    ENNReal.ofReal t • R.opinion n x = _
  rw [hx, add_right_comm, ← add_smul, hw, add_smul, one_smul, add_assoc]

omit R in
theorem horizon_factors (ha : 0 < a) (n k : ℕ) (hk : 0 < k) :
    (1 - (n : ℝ) / (n + k))⁻¹ = (n + k : ℝ) / k ∧
    Real.sqrt ((n + k : ℝ) / k) * k ≤ a + n + k ∧
    Real.sqrt ((a + n + k) / k) * k ≤ a + n + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : 1 ≤ (a + n + k) / k := (one_le_div hk').mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have h₁ : Real.sqrt ((a + n + k) / k) ≤ (a + n + k) / k :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h₂ : Real.sqrt ((n + k : ℝ) / k) ≤ Real.sqrt ((a + n + k) / k) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hk'.le)
  refine ⟨?_, (le_div_iff₀ hk').mp (h₂.trans h₁), (le_div_iff₀ hk').mp h₁⟩
  rw [show 1 - (n : ℝ) / (n + k) = (k : ℝ) / (n + k) by field_simp; ring, inv_div]

theorem horizonMeasure_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ha : 0 < a) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hk : t * k ≤ a + n + k)
    (x : Fin n → E) (y : ℕ → E) {Φ : E → H} (hi : Integrable Φ (R.opinion n x))
    (hj : Integrable Φ (R.future n k (withStart x k y))) :
    Integrable Φ (R.horizonMeasure n k t x y) ∧
      (∫ z, Φ z ∂R.horizonMeasure n k t x y) =
        (∫ z, Φ z ∂R.opinion n x) + t •
          ((∫ z, Φ z ∂R.future n k (withStart x k y)) - ∫ z, Φ z ∂R.opinion n x) := by
  have he := R.horizonMeasure_balance ha n k ht hk x y
  have hu := hi.smul_measure (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  have hv := hj.smul_measure (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  have hp := hi.add_measure hv
  rw [← he] at hp
  have h := congrArg (fun μ ↦ ∫ z, Φ z ∂μ) he
  rw [integral_add_measure hp.left_of_add_measure hu, integral_add_measure hi hv,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht] at h
  refine ⟨hp.left_of_add_measure, ?_⟩
  rw [smul_sub, ← add_sub_assoc, ← h, add_sub_cancel_right]

theorem horizon_rescaling (ha : 0 < a) (n k : ℕ) (hk : 0 < k) :
    ∀ t ∈ ({Real.sqrt ((1 - (n : ℝ) / (n + k))⁻¹),
      Real.sqrt ((a + n + k) / k)} : Set ℝ),
    ∃ P : Kernel ((Fin n → E) × (ℕ → E)) E, IsMarkovKernel P ∧
      ∀ x y, P (x, y) + ENNReal.ofReal t • R.opinion n x =
        R.opinion n x + ENNReal.ofReal t • R.future n k (withStart x k y) := by
  intro t ht
  obtain ⟨he, h₁, h₂⟩ := horizon_factors ha n k hk
  have hb : 0 ≤ t ∧ t * k ≤ a + n + k := by
    rw [he] at ht
    rcases ht with rfl | ht
    · exact ⟨Real.sqrt_nonneg _, h₁⟩
    · rw [Set.mem_singleton_iff] at ht
      exact ht.symm ▸ ⟨Real.sqrt_nonneg _, h₂⟩
  let P : Kernel ((Fin n → E) × (ℕ → E)) E :=
    ⟨fun z ↦ R.horizonMeasure n k t z.1 z.2, R.measurable_horizonMeasure n k t⟩
  exact ⟨P, ⟨fun z ↦ R.horizonMeasure_probability ha n k hb.1 hb.2 z.1 z.2⟩,
    R.horizonMeasure_balance ha n k hb.1 hb.2⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
