import CovarianceLoss.ContinuationLimit.SimplexLimit
import CovarianceLoss.GaussianInterval.EmpiricalUrn















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E) {a b : ℝ}



noncomputable def startPath (hb : 0 < b) (u : openSimplex E) (j : ℕ) (y : ℕ → E) :
    EuclideanSpace ℝ E :=
  S.state hb u j (samplePrefix j y)

 
noncomputable def startLimit (hb : 0 < b) (u : openSimplex E) (y : ℕ → E) : EuclideanSpace ℝ E :=
  limUnder atTop fun j => startPath S hb u j y

theorem startPath_zero (hb : 0 < b) (u : openSimplex E) (y : ℕ → E) :
    startPath S hb u 0 y = u :=
  rfl



theorem startPath_succ_sub (hb : 0 < b) (u : openSimplex E) (j : ℕ) (y : ℕ → E) :
    startPath S hb u (j + 1) y - startPath S hb u j y =
      (b + j + 1)⁻¹ • (S.row (S.state hb u j (samplePrefix j y)) (y j) - startPath S hb u j y) := by
  rw [startPath, startPath, samplePrefix_succ, S.state_snoc, PersistentSmoother.step,
    add_sub_cancel_left]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
noncomputable def startLaw (hb : 0 < b) (u : openSimplex E) : Measure (ℕ → E) :=
  continuation ((S.rule hb u).future 0) Fin.elim0

instance isProbabilityMeasure_startLaw (hb : 0 < b) (u : openSimplex E) :
    IsProbabilityMeasure (startLaw S hb u) := by
  unfold startLaw
  infer_instance



theorem startLaw_draw (hb : 0 < b) (u : openSimplex E) (j : ℕ) :
    HasCondDistrib (fun y => y j) (samplePrefix j)
      (Kernel.ofFunOfCountable fun x => vecLaw (S.state hb u j x : EuclideanSpace ℝ E))
      (startLaw S hb u) := by
  have : Nonempty E := nonempty_of_openSimplex u
  rw [startLaw, ← HarmonicRule.workingLaw_eq_continuation]
  exact (S.rule hb u).workingLaw_predicts j

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem state_elim0_append (hb : 0 < b) (u : openSimplex E) (j : ℕ) (z : Fin j → E) :
    S.state hb u (0 + j) (Fin.append Fin.elim0 z) = S.state hb u j z := by
  have h1 : ∀ (m : ℕ) (h : m = j), S.state hb u m (z ∘ Fin.cast h) = S.state hb u j z := by
    rintro m rfl
    rfl
  rw [Fin.elim0_append]
  exact h1 _ _

 
theorem pathVector_start (hb : 0 < b) (u : openSimplex E) (j : ℕ) (y : ℕ → E) :
    pathVector ((S.rule hb u).future 0) (fun z => EuclideanSpace.single z (1 : ℝ)) Fin.elim0 j y =
      startPath S hb u j y := by
  rw [startPath, ← state_elim0_append S hb u j (samplePrefix j y)]
  exact integral_single_vecLaw _

theorem integral_single_start (hb : 0 < b) (u : openSimplex E) :
    ∫ z, EuclideanSpace.single z (1 : ℝ) ∂((S.rule hb u).future 0 0 (start Fin.elim0)) =
      (u : EuclideanSpace ℝ E) := by
  rw [HarmonicRule.future_zero]
  exact integral_single_vecLaw u

theorem terminalFeature_start (hb : 0 < b) (u : openSimplex E) (y : ℕ → E) :
    (S.rule hb u).terminalFeature (fun z => EuclideanSpace.single z (1 : ℝ)) 0 Fin.elim0 y =
      startLimit S hb u y := by
  have h1 := fun j => pathVector_start S hb u j y
  simp only [pathVector] at h1
  simp only [HarmonicRule.terminalFeature, h1, startLimit]

 
theorem ae_tendsto_startLimit (hb : 0 < b) (u : openSimplex E) :
    ∀ᵐ y ∂(startLaw S hb u),
      Tendsto (fun j => startPath S hb u j y) atTop (𝓝 (startLimit S hb u y)) := by
  have : Nonempty E := nonempty_of_openSimplex u
  filter_upwards [(S.rule hb u).tendsto_terminalFeature hb 0 Fin.elim0
    (Φ := fun z => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete
    Integrable.of_finite] with y hy
  rw [terminalFeature_start] at hy
  exact hy.congr fun j => pathVector_start S hb u j y

theorem harmonicSteps_start (hb : 0 < b) (u : openSimplex E) :
    HarmonicSteps ((S.rule hb u).future 0) ((S.rule hb u).futureSmoothing 0) b := by
  simpa using (S.rule hb u).harmonicSteps 0





theorem lintegral_iSup_startPath_le (hb : 0 < b) (u : openSimplex E) :
    ∫⁻ y, ⨆ j, ENNReal.ofReal (‖startPath S hb u j y - u‖ ^ 2) ∂(startLaw S hb u) ≤
        ENNReal.ofReal (16 * ∑' j : ℕ, ((b + j + 1) ^ 2)⁻¹) ∧
      ENNReal.ofReal (16 * ∑' j : ℕ, ((b + j + 1) ^ 2)⁻¹) ≤ ENNReal.ofReal (16 / b) := by
  have : Nonempty E := nonempty_of_openSimplex u
  constructor
  · have h1 := lintegral_iSup_norm_sq_pathVector_le (harmonicSteps_start S hb u) hb
      (Φ := fun z : E => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete (B := 1)
      (fun z => by simp) Fin.elim0
    simp only [pathVector_start, integral_single_start] at h1
    simpa [startLaw] using h1
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (tsum_inv_sq_bounds hb).2.2 (by norm_num)

theorem measurable_startPath (hb : 0 < b) (u : openSimplex E) (j : ℕ) :
    Measurable (startPath S hb u j) := by
  have h1 : Measurable fun x : Fin j → E => (S.state hb u j x : EuclideanSpace ℝ E) :=
    measurable_of_countable _
  exact h1.comp (measurable_samplePrefix j)

 
theorem startLaw_exists_lt_le (hb : 0 < b) (u : openSimplex E) {δ : ℝ} (hδ : 0 < δ) :
    startLaw S hb u {y | ∃ j, δ < ‖startPath S hb u j y - u‖} ≤
      ENNReal.ofReal (16 / b / δ ^ 2) := by
  have h1 := lintegral_iSup_startPath_le S hb u
  have hm : Measurable fun y => ⨆ j, ENNReal.ofReal (‖startPath S hb u j y - u‖ ^ 2) :=
    Measurable.iSup fun j => (((measurable_startPath S hb u j).sub_const _).norm.pow_const
      2).ennreal_ofReal
  have h2 : {y | ∃ j, δ < ‖startPath S hb u j y - u‖} ⊆
      {y | ENNReal.ofReal (δ ^ 2) ≤ ⨆ j, ENNReal.ofReal (‖startPath S hb u j y - u‖ ^ 2)} := by
    rintro y ⟨j, hj⟩
    exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hj.le 2)).trans
      (le_iSup (fun j => ENNReal.ofReal (‖startPath S hb u j y - u‖ ^ 2)) j)
  refine (measure_mono h2).trans ((meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_div_right (h1.1.trans h1.2) _





theorem tendsto_startLaw_iSup (ha : 0 < a) {p : openSimplex E} {u : ℕ → openSimplex E}
    (hu : Tendsto (fun n => (u n : EuclideanSpace ℝ E)) atTop (𝓝 p)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => startLaw S (b := a + n) (by positivity) (u n)
      {y | δ < ⨆ j, ‖startPath S (b := a + n) (by positivity) (u n) j y - p‖}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (16 / (a + n) / (δ / 2) ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => a + n) atTop atTop :=
      tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
    have h3 := ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop h2).div_const ((δ / 2) ^ 2)
    rw [zero_div] at h3
    simpa using ENNReal.tendsto_ofReal h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.1 hu (δ / 2) (half_pos hδ)] with n hn
  refine (measure_mono fun y hy => ?_).trans
    (startLaw_exists_lt_le S (b := a + n) (by positivity) (u n) (half_pos hδ))
  rw [Set.mem_ofPred_eq] at hy ⊢
  obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hy
  refine ⟨j, ?_⟩
  rw [dist_eq_norm] at hn
  have h2 := norm_add_le (startPath S (b := a + n) (by positivity) (u n) j y - u n)
    ((u n : EuclideanSpace ℝ E) - p)
  rw [sub_add_sub_cancel] at h2
  linarith



theorem integral_norm_sq_startLimit_sub_le (hb : 0 < b) (u : openSimplex E) (m : ℕ) :
    ∫ y, ‖startLimit S hb u y - startPath S hb u m y‖ ^ 2 ∂(startLaw S hb u) ≤
        4 * ∑' k : ℕ, ((b + (m + k : ℕ) + 1) ^ 2)⁻¹ ∧
      4 * ∑' k : ℕ, ((b + (m + k : ℕ) + 1) ^ 2)⁻¹ ≤ 4 / (b + m) := by
  have : Nonempty E := nonempty_of_openSimplex u
  constructor
  · have h1 := integral_norm_sq_limit_sub_pathVector_le (harmonicSteps_start S hb u) hb
      (Φ := fun z : E => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete (B := 1)
      (fun z => by simp) Fin.elim0 (T := startLimit S hb u)
      ((ae_tendsto_startLimit S hb u).mono fun y hy => by simpa only [pathVector_start] using hy) m
    simp only [pathVector_start] at h1
    simpa [startLaw] using h1
  · have h2 := (tsum_inv_sq_bounds (b := b + m) (by positivity)).2.2
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h2) (by norm_num)
    refine tsum_congr fun k => ?_
    rw [Nat.cast_add, ← add_assoc b]



theorem mul_integral_norm_sq_startLimit_sub_le (ha : 0 < a) (u : openSimplex E) (n : ℕ) :
    n * ∫ y, ‖startLimit S (b := a + n) (by positivity) u y -
          startPath S (b := a + n) (by positivity) u (n ^ 2) y‖ ^ 2
            ∂(startLaw S (b := a + n) (by positivity) u) ≤
        4 * n * ∑' k : ℕ, ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹ ∧
      4 * (n : ℝ) * ∑' k : ℕ, ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹ ≤ 4 / n := by
  obtain ⟨h1, h2⟩ := integral_norm_sq_startLimit_sub_le S (b := a + n) (by positivity) u (n ^ 2)
  constructor
  · rw [mul_right_comm]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h3 : 4 / (a + n + (n ^ 2 : ℕ)) ≤ 4 / (n : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      push_cast
      linarith
    calc 4 * (n : ℝ) * ∑' k : ℕ, ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹
        = n * (4 * ∑' k : ℕ, ((a + n + (n ^ 2 + k : ℕ) + 1) ^ 2)⁻¹) := by ring
      _ ≤ n * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h3) hn'.le
      _ = 4 / n := by field_simp

end CovarianceLoss.ContinuationLimit
