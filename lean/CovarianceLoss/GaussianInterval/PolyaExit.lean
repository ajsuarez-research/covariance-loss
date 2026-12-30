import CovarianceLoss.GaussianInterval.ExitStep










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E]

theorem isCellKernel_id [MeasurableSingletonClass E] (Q₀ : Measure E) :
    IsCellKernel Q₀ (Kernel.id : Kernel E E) where
  invariant := Measure.id_comp
  carried x := by
    rw [Kernel.id_apply, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl

namespace HarmonicRule

variable {a : ℝ}

 
noncomputable def polyaRule [MeasurableSingletonClass E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (ha : 0 < a) : HarmonicRule E a :=
  ofCellKernel ha (isCellKernel_id Q₀)

theorem polyaRule_opinion [MeasurableSingletonClass E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (ha : 0 < a) (n : ℕ) (x : Fin n → E) : (polyaRule Q₀ ha).opinion n x =
      ENNReal.ofReal (a / (a + n)) • Q₀ +
        ∑ i, ENNReal.ofReal (a + n)⁻¹ • Measure.dirac (x i) := by
  rw [polyaRule, ofCellKernel_opinion, cellOpinion_apply]
  simp only [Kernel.id_apply]

theorem polyaRule_smoothing [MeasurableSingletonClass E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (ha : 0 < a) (n : ℕ) (x : Fin n → E) (y : E) :
    (polyaRule Q₀ ha).smoothing n (x, y) = Measure.dirac y := by
  change (Kernel.id.comap Prod.snd measurable_snd : Kernel ((Fin n → E) × E) E) (x, y) = _
  rw [Kernel.comap_apply, Kernel.id_apply]

 
theorem sqrt_mul_abs_step_le (Q : HarmonicRule E a) (ha : 0 < a) {g : E → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) {n m : ℕ} (hnm : n ≤ m) (x : Fin m → E) (y : E) :
    √n * |Q.predictiveMean g (m + 1) (Fin.snoc (α := fun _ => E) x y) - Q.predictiveMean g m x| ≤
      2 * C * (√n / (a + n)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC y)
  have := Q.markov_opinion m
  have := Q.markov_smoothing m
  have h2 : |∫ t, g t ∂(Q.smoothing m (x, y)) - Q.predictiveMean g m x| ≤ 2 * C := by
    have h3 := abs_integral_le_of_abs_le (q := Q.smoothing m (x, y)) hC
    have h4 := abs_integral_le_of_abs_le (q := Q.opinion m x) hC
    exact (abs_sub _ _).trans ((add_le_add h3 h4).trans (by linarith))
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : (a + m + 1)⁻¹ ≤ (a + n)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h6 : (0 : ℝ) ≤ (a + m + 1)⁻¹ := by positivity
  rw [Q.predictiveMean_snoc ha.le hg hC, add_sub_cancel_left, abs_mul, abs_of_nonneg h6]
  calc √n * ((a + m + 1)⁻¹ * |∫ t, g t ∂(Q.smoothing m (x, y)) - Q.predictiveMean g m x|)
      ≤ √n * ((a + n)⁻¹ * (2 * C)) := by gcongr
    _ = 2 * C * (√n / (a + n)) := by ring

section Overshoot

variable [MeasurableEq E] (R : HarmonicRule E a) (ha : 0 < a) {g : E → ℝ} (hg : Measurable g)
  {z C : ℝ}

 
theorem exitRule_overshoot (hz : 0 ≤ z) (hC : ∀ x, |g x| ≤ C) {n m : ℕ} (hn : n < m)
    {x : Fin m → E} (hx : FirstRepeat hn x) :
    √n * |(R.exitRule ha.le hg z).predictiveMean g m x -
      (R.exitRule ha.le hg z).predictiveMean g n (restrictHistory hn.le x)| ≤
        z + 2 * C * (√n / (a + n)) := by
  set Q := R.exitRule ha.le hg z with hQ
  induction m with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ m ih =>
    by_cases h0 : initHistory m x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) m
    · have h1 : n < m := by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 hn) ?_
        rintro rfl
        exact notMem_stoppedBy_of_injective hx.1 h0
      have h2 := ih h1 (x := initHistory m x) hx
      rw [predictiveMean, hQ, R.exitRule_opinion_succ_of_mem ha.le hg h0]
      exact h2
    · have hprev : √n * |Q.predictiveMean g m (initHistory m x) -
          Q.predictiveMean g n (restrictHistory hn.le x)| ≤ z := by
        rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with h1 | rfl
        · have h2 := (R.exitRule_stopped_iff_of_repeat ha.le hg (z := z) h1
            (x := initHistory m x) hx).not.1 h0
          exact (not_le.1 h2).le
        · have h2 : initHistory n x = restrictHistory hn.le x := rfl
          rw [h2, sub_self, abs_zero, mul_zero]
          exact hz
      have hstep : √n * |Q.predictiveMean g (m + 1) x - Q.predictiveMean g m (initHistory m x)| ≤
          2 * C * (√n / (a + n)) := by
        have h1 := Q.sqrt_mul_abs_step_le ha hg hC (Nat.lt_succ_iff.1 hn) (initHistory m x)
          (x (Fin.last m))
        rwa [snoc_initHistory] at h1
      calc √n * |Q.predictiveMean g (m + 1) x - Q.predictiveMean g n (restrictHistory hn.le x)|
          ≤ √n * (|Q.predictiveMean g (m + 1) x - Q.predictiveMean g m (initHistory m x)| +
              |Q.predictiveMean g m (initHistory m x) -
                Q.predictiveMean g n (restrictHistory hn.le x)|) := by
            gcongr
            exact abs_sub_le _ _ _
        _ ≤ z + 2 * C * (√n / (a + n)) := by
            rw [mul_add]
            linarith

end Overshoot

 
noncomputable def exitError (a θ z : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  θ ^ 2 / 2 * ((a + 1) / (a + n) + (2 * c ^ 2 + 2 * z ^ 2 / n)) + (θ ^ 2 / 2) ^ 2 / (a + n) +
    32 * |θ| ^ 3 * (√n / (a + n)) + θ ^ 2 / 2 * (|θ| * (2 * (√n / (a + n))))

theorem exitError_nonneg (ha : 0 < a) (θ z : ℝ) (n : ℕ) (c : ℝ) : 0 ≤ exitError a θ z n c := by
  unfold exitError
  positivity

theorem abs_sin_barrier_le {θ z x δ : ℝ} (hθ : Real.sin (θ * (z + z)) = 0) (h1 : z ≤ |x|)
    (h2 : |x| ≤ z + δ) : |Real.sin (θ * (x + z))| ≤ |θ| * δ := by
  have hlip (u v : ℝ) : |Real.sin u - Real.sin v| ≤ |u - v| := by
    have h := Real.lipschitzWith_sin.dist_le_mul u v
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 h2
    have h3 := hlip (θ * (x + z)) (θ * (z + z))
    rw [hθ, sub_zero, ← mul_sub, abs_mul] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ))
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_neg hx] at h1 h2
    have h3 := hlip (θ * (x + z)) 0
    rw [Real.sin_zero, sub_zero, sub_zero, abs_mul] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ))
    rw [abs_of_nonpos (by linarith)]
    linarith

section Step

variable [MeasurableEq E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ}
  (hg : Measurable g) {z : ℝ}

 
theorem abs_exitRule_step_le (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 ≤ z) {θ : ℝ}
    (hθ : Real.sin (θ * (z + z)) = 0) {n m : ℕ} (hn0 : 0 < n) (hn : n < m) {x : Fin m → E}
    (hx : FirstRepeat hn x) :
    |∫ y, Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + m + 1)))) *
        Real.sin (θ * (√n * (((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g (m + 1)
          (Fin.snoc (α := fun _ => E) x y) -
            ((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n (restrictHistory hn.le x)) +
              z)) ∂(((polyaRule Q₀ ha).exitRule ha.le hg z).opinion m x) -
      Real.exp (-(θ ^ 2 / 2 * ((a + n) / (a + m)))) *
        Real.sin (θ * (√n * (((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g m x -
          ((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n (restrictHistory hn.le x)) +
            z))| ≤
      clockStep a n m * exitError a θ z n
        (((polyaRule Q₀ ha).exitRule ha.le hg z).predictiveMean g n (restrictHistory hn.le x)) := by
  set R := polyaRule Q₀ ha with hR
  set Q := R.exitRule ha.le hg z with hQ
  set c₀ := Q.predictiveMean g n (restrictHistory hn.le x) with hc₀
  have hC (t : E) : |g t| ≤ 1 := by
    have h := hg1 t
    rw [abs_le]
    constructor <;> nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn.le
  have hΔ := clockStep_nonneg ha hnR.le hnm
  have := Q.markov_opinion m
  by_cases h0 : x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) m
  · have h1 (y : E) : Q.predictiveMean g (m + 1) (Fin.snoc (α := fun _ => E) x y) =
        Q.predictiveMean g m x := by
      rw [predictiveMean, hQ, R.exitRule_opinion_succ_of_mem ha.le hg (by rwa [initHistory_snoc]),
        initHistory_snoc]
      rfl
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul]
    refine (abs_frozen_step_le ha hnR.le hnm θ _).trans ?_
    have h2 := (R.exitRule_stopped_iff_of_repeat ha.le hg (z := z) hn hx).1 h0
    have h3 := R.exitRule_overshoot ha hg hz hC hn hx
    have h4 : √(n : ℝ) * |Q.predictiveMean g m x - c₀| = |√n * (Q.predictiveMean g m x - c₀)| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← hQ, ← hc₀, h4] at h2 h3
    have h5 := abs_sin_barrier_le hθ h2 h3
    have h6 : θ ^ 2 / 2 * (|θ| * (2 * (√n / (a + n)))) ≤ exitError a θ z n c₀ := by
      unfold exitError
      have h7 : 0 ≤ θ ^ 2 / 2 * ((a + 1) / (a + n) + (2 * c₀ ^ 2 + 2 * z ^ 2 / n)) +
        (θ ^ 2 / 2) ^ 2 / (a + n) + 32 * |θ| ^ 3 * (√n / (a + n)) := by positivity
      linarith
    calc θ ^ 2 / 2 * clockStep a n m * |Real.sin (θ * (√n * (Q.predictiveMean g m x - c₀) + z))|
        ≤ θ ^ 2 / 2 * clockStep a n m * (|θ| * (2 * 1 * (√n / (a + n)))) := by gcongr
      _ = clockStep a n m * (θ ^ 2 / 2 * (|θ| * (2 * (√n / (a + n))))) := by ring
      _ ≤ clockStep a n m * exitError a θ z n c₀ := by gcongr
  · set c := Q.predictiveMean g m x with hc
    have h1 (y : E) : Q.predictiveMean g (m + 1) (Fin.snoc (α := fun _ => E) x y) =
        c + (a + m + 1)⁻¹ * (g y - c) := by
      rw [Q.predictiveMean_snoc ha.le hg hC, hQ, R.exitRule_smoothing_of_notMem ha.le hg h0, hR,
        polyaRule_smoothing, integral_dirac]
    have h2 (y : E) : θ * (√n * (c + (a + m + 1)⁻¹ * (g y - c) - c₀) + z) =
        θ * (√n * (c - c₀) + z) + θ * (√n / (a + m + 1)) * (g y - ∫ t, g t ∂(Q.opinion m x)) := by
      have h3 : ∫ t, g t ∂(Q.opinion m x) = c := rfl
      rw [h3]
      ring
    simp only [h1, h2]
    rw [integral_const_mul]
    have h3 := abs_integral_sin_step_le (Q := Q.opinion m x) hg hg1 (θ * (√n * (c - c₀) + z))
      (θ * (√n / (a + m + 1)))
    refine (abs_urn_step_le ha hnR.le hnm (Real.abs_sin_le_one _) h3).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hΔ
    have h4 : c ^ 2 ≤ 2 * c₀ ^ 2 + 2 * z ^ 2 / n := by
      have h5 := (R.exitRule_stopped_iff_of_repeat ha.le hg (z := z) hn hx).not.1 h0
      rw [← hQ, ← hc₀, ← hc, not_le] at h5
      have h6 : n * (c - c₀) ^ 2 ≤ z ^ 2 := by
        have h7 := pow_le_pow_left₀ (by positivity) h5.le 2
        rwa [mul_pow, Real.sq_sqrt hnR.le, sq_abs] at h7
      have h7 : (c - c₀) ^ 2 ≤ z ^ 2 / n := by
        rw [le_div_iff₀ hnR]
        linarith
      have h8 : 2 * z ^ 2 / n = 2 * (z ^ 2 / n) := by ring
      rw [h8]
      nlinarith [sq_nonneg (c - 2 * c₀)]
    have h9 : ∫ t, g t ∂(Q.opinion m x) = c := rfl
    rw [h9]
    unfold exitError
    have h10 : θ ^ 2 / 2 * ((a + 1) / (a + n) + c ^ 2) ≤
        θ ^ 2 / 2 * ((a + 1) / (a + n) + (2 * c₀ ^ 2 + 2 * z ^ 2 / n)) := by gcongr
    have h11 : 0 ≤ θ ^ 2 / 2 * (|θ| * (2 * (√n / (a + n)))) := by positivity
    linarith

end Step

end HarmonicRule

end CovarianceLoss.GaussianInterval
