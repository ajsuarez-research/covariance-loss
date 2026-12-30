import CovarianceLoss.DriftConvergence.ConditionalLaw
















namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.DriftConvergence
open scoped Topology ENNReal NNReal Nat

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Powers

variable [IsFiniteMeasure μ] {X Y : Ω → ℝ}

theorem integrable_abs_pow (hX : ∀ p : ℕ, MemLp X p μ) (k : ℕ) :
    Integrable (fun ω => |X ω| ^ k) μ := by
  simpa using (hX k).integrable_norm_pow'

theorem memLp_of_integrable_abs_pow (hm : AEStronglyMeasurable X μ) {p : ℕ}
    (h : Integrable (fun ω => |X ω| ^ p) μ) : MemLp X p μ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h1 : AEStronglyMeasurable X μ ∧ μ (Function.support fun ω => ‖X ω‖ₑ) < ∞ :=
      ⟨hm, measure_lt_top μ _⟩
    simpa using h1
  · rw [← integrable_norm_rpow_iff hm (by simpa using hp.ne') (by simp)]
    simpa using h

theorem integrable_pow_mul_pow (hX : ∀ p : ℕ, MemLp X p μ) (hY : ∀ p : ℕ, MemLp Y p μ)
    (a b : ℕ) : Integrable (fun ω => X ω ^ a * Y ω ^ b) μ := by
  refine ((integrable_abs_pow hX (a * 2)).add (integrable_abs_pow hY (b * 2))).mono'
    (((hX 0).aestronglyMeasurable.pow a).mul ((hY 0).aestronglyMeasurable.pow b))
    (ae_of_all _ fun ω => ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_mul, pow_mul]
  nlinarith [two_mul_le_add_sq (|X ω| ^ a) (|Y ω| ^ b), sq_nonneg (|X ω| ^ a),
    sq_nonneg (|Y ω| ^ b)]

end Powers

section ConditionalLaw

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}



theorem integral_comp_prodMk_eq [IsFiniteMeasure μ] {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨}
    [IsSFiniteKernel κ] (h : HasCondDistrib Y X κ μ) {F : 𝓧 × 𝓨 → ℝ} (hF : Measurable F)
    (hi : Integrable (fun ω => F (X ω, Y ω)) μ) :
    ∫ ω, F (X ω, Y ω) ∂μ = ∫ ω, ∫ y, F (X ω, y) ∂(κ (X ω)) ∂μ := by
  have h1 : Integrable F (μ.map X ⊗ₘ κ) := by
    rw [← h.map_eq]
    exact (integrable_map_measure hF.aestronglyMeasurable h.aemeasurable).2 hi
  have h2 : ∫ ω, F (X ω, Y ω) ∂μ = ∫ q, F q ∂(μ.map X ⊗ₘ κ) := by
    rw [← h.map_eq, integral_map h.aemeasurable hF.aestronglyMeasurable]
  rw [h2, Measure.integral_compProd h1, integral_map h.aemeasurable_fst]
  exact hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable

end ConditionalLaw

 
noncomputable def responseMoment (κ : Kernel ℝ ℝ) (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∫ y, (y - α) ^ m ∂(κ x)

theorem measurable_responseMoment (κ : Kernel ℝ ℝ) [IsSFiniteKernel κ] (α : ℝ) (m : ℕ) :
    Measurable (responseMoment κ α m) :=
  (((measurable_id.sub_const α).pow_const m).stronglyMeasurable.integral_kernel (κ := κ)).measurable

 
structure ResponseBounds (κ : Kernel ℝ ℝ) (α θ K L : ℝ) : Prop where
  lower_pos : 0 < K
  lower : ∀ x, K * (x - θ) ^ 2 ≤ (x - θ) * (meanResponse κ x - α)
  upper : ∀ x, |meanResponse κ x - α| ≤ L * |x - θ|
  memLp : ∀ (x : ℝ) (p : ℕ), MemLp id p (κ x)
  moments : ∀ p : ℕ, ∃ C, ∀ x, ∫ y, |y - meanResponse κ x| ^ p ∂(κ x) ≤ C

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {α θ K L : ℝ}

theorem responseMoment_zero (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (α x : ℝ) :
    responseMoment κ α 0 x = 1 := by
  simp [responseMoment]

namespace ResponseBounds

theorem memLp_sub (h : ResponseBounds κ α θ K L) (x a : ℝ) (p : ℕ) :
    MemLp (fun y => y - a) p (κ x) :=
  (h.memLp x p).sub (memLp_const a)

theorem integrable_abs_sub_pow (h : ResponseBounds κ α θ K L) (x a : ℝ) (p : ℕ) :
    Integrable (fun y => |y - a| ^ p) (κ x) :=
  integrable_abs_pow (fun p => h.memLp_sub x a p) p

theorem integrable_sub_pow (h : ResponseBounds κ α θ K L) (x a : ℝ) (p : ℕ) :
    Integrable (fun y => (y - a) ^ p) (κ x) := by
  simpa using integrable_pow_mul_pow (fun p => h.memLp_sub x a p) (fun p => h.memLp_sub x a p) p 0

theorem integrable_response (h : ResponseBounds κ α θ K L) (x : ℝ) :
    Integrable (fun y => y) (κ x) := by
  simpa using h.integrable_sub_pow x 0 1

theorem responseMoment_one (h : ResponseBounds κ α θ K L) (x : ℝ) :
    responseMoment κ α 1 x = meanResponse κ x - α := by
  simp only [responseMoment, pow_one]
  rw [integral_sub (h.integrable_response x) (integrable_const α)]
  simp [meanResponse]

 
theorem responseMoment_two (h : ResponseBounds κ α θ K L) (x : ℝ) :
    responseMoment κ α 2 x =
      ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x) + (meanResponse κ x - α) ^ 2 := by
  have h1 : ∀ y, (y - α) ^ 2 = (y - meanResponse κ x) ^ 2 +
      (2 * (meanResponse κ x - α) * (y - meanResponse κ x) + (meanResponse κ x - α) ^ 2) :=
    fun y => by ring
  have h2 := h.integrable_sub_pow x (meanResponse κ x) 2
  have h3 : Integrable (fun y => 2 * (meanResponse κ x - α) * (y - meanResponse κ x)) (κ x) :=
    ((h.integrable_response x).sub (integrable_const _)).const_mul _
  have h4 : ∫ y, 2 * (meanResponse κ x - α) * (y - meanResponse κ x) ∂(κ x) = 0 := by
    rw [integral_const_mul, integral_sub (h.integrable_response x) (integrable_const _)]
    simp [meanResponse]
  have h5 : responseMoment κ α 2 x = ∫ y, ((y - meanResponse κ x) ^ 2 +
      (2 * (meanResponse κ x - α) * (y - meanResponse κ x) + (meanResponse κ x - α) ^ 2)) ∂(κ x) :=
    integral_congr_ae (ae_of_all _ h1)
  have h6 : Integrable (fun y => 2 * (meanResponse κ x - α) * (y - meanResponse κ x) +
      (meanResponse κ x - α) ^ 2) (κ x) := h3.add (integrable_const _)
  rw [h5, integral_add h2 h6, integral_add h3 (integrable_const _), h4, integral_const,
    probReal_univ, one_smul, zero_add]

 
theorem exists_integral_abs_sub_pow_le (h : ResponseBounds κ α θ K L) (m : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ x, ∫ y, |y - α| ^ m ∂(κ x) ≤ A * (1 + |x - θ| ^ m) := by
  obtain ⟨C, hC⟩ := h.moments m
  refine ⟨2 ^ (m - 1) * (|C| + |L| ^ m), by positivity, fun x => ?_⟩
  have h1 : ∀ y, |y - α| ^ m ≤
      2 ^ (m - 1) * (|y - meanResponse κ x| ^ m + |meanResponse κ x - α| ^ m) := fun y =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le y (meanResponse κ x) α) m).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) m)
  have h2 := integral_mono (h.integrable_abs_sub_pow x α m)
    (((h.integrable_abs_sub_pow x (meanResponse κ x) m).add
      (integrable_const (|meanResponse κ x - α| ^ m))).const_mul (2 ^ (m - 1))) h1
  rw [integral_const_mul] at h2
  simp only [Pi.add_apply] at h2
  rw [integral_add (h.integrable_abs_sub_pow x (meanResponse κ x) m) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h2
  have h3 : |meanResponse κ x - α| ^ m ≤ |L| ^ m * |x - θ| ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((h.upper x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))) m
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : 0 ≤ |C| * |x - θ| ^ m := by positivity
  have h5 : 0 ≤ |L| ^ m := by positivity
  nlinarith [hC x, le_abs_self C]

variable [IsFiniteMeasure μ] {X Y : Ω → ℝ}

 
theorem memLp_response (h : ResponseBounds κ α θ K L) (hXY : HasCondDistrib Y X κ μ)
    (hX : ∀ p : ℕ, MemLp (fun ω => X ω - θ) p μ) (p : ℕ) :
    MemLp (fun ω => Y ω - α) p μ := by
  have hF : Measurable (fun q : ℝ × ℝ => |q.2 - α| ^ p) := by fun_prop
  have h1 : Integrable (fun q : ℝ × ℝ => |q.2 - α| ^ p) (μ.map X ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hF.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => h.integrable_abs_sub_pow x α p, ?_⟩
    obtain ⟨A, hA, h2⟩ := h.exists_integral_abs_sub_pow_le p
    have h3 : Measurable fun x => ∫ y, ‖|y - α| ^ p‖ ∂(κ x) :=
      (hF.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    refine (integrable_map_measure h3.aestronglyMeasurable hXY.aemeasurable_fst).2 ?_
    refine (((integrable_const (1 : ℝ)).add (integrable_abs_pow hX p)).const_mul A).mono'
      (h3.comp_aemeasurable hXY.aemeasurable_fst).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
    rw [abs_of_nonneg (integral_nonneg fun y => by positivity)]
    exact h2 (X ω)
  rw [← hXY.map_eq] at h1
  exact memLp_of_integrable_abs_pow (hXY.aemeasurable_snd.sub_const α).aestronglyMeasurable
    ((integrable_map_measure hF.aestronglyMeasurable hXY.aemeasurable).1 h1)

 
theorem integral_step_pow (h : ResponseBounds κ α θ K L) (hXY : HasCondDistrib Y X κ μ)
    (hX : ∀ p : ℕ, MemLp (fun ω => X ω - θ) p μ) (s b : ℝ) (r : ℕ) :
    ∫ ω, (s * (X ω - θ) - b * (Y ω - α)) ^ r ∂μ = ∑ m ∈ range (r + 1),
      (r.choose m : ℝ) * (-b) ^ m *
        ∫ ω, (s * (X ω - θ)) ^ (r - m) * responseMoment κ α m (X ω) ∂μ := by
  have hsX : ∀ p : ℕ, MemLp (fun ω => s * (X ω - θ)) p μ := fun p => (hX p).const_mul s
  have hY := h.memLp_response hXY hX
  have h1 : ∀ ω, (s * (X ω - θ) - b * (Y ω - α)) ^ r = ∑ m ∈ range (r + 1),
      (r.choose m : ℝ) * (-b) ^ m * ((s * (X ω - θ)) ^ (r - m) * (Y ω - α) ^ m) := fun ω => by
    rw [show s * (X ω - θ) - b * (Y ω - α) = -b * (Y ω - α) + s * (X ω - θ) by ring, add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow]
    ring
  simp only [h1]
  rw [integral_finsetSum _ fun m _ => (integrable_pow_mul_pow hsX hY (r - m) m).const_mul _]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_comp_prodMk_eq hXY (F := fun q => (s * (q.1 - θ)) ^ (r - m) * (q.2 - α) ^ m)
    (by fun_prop) (integrable_pow_mul_pow hsX hY (r - m) m)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_const_mul ((s * (X ω - θ)) ^ (r - m)) fun y => (y - α) ^ m

end ResponseBounds

omit [IsMarkovKernel κ] in
theorem abs_responseMoment_le {A : ℝ} {m : ℕ}
    (hA : ∀ x, ∫ y, |y - α| ^ m ∂(κ x) ≤ A * (1 + |x - θ| ^ m)) (x : ℝ) :
    |responseMoment κ α m x| ≤ A * (1 + |x - θ| ^ m) := by
  refine (abs_integral_le_integral_abs).trans ?_
  simpa only [abs_pow] using hA x

theorem integrable_pow_mul_responseMoment [IsFiniteMeasure μ] {X : Ω → ℝ} {A : ℝ} {m : ℕ}
    (hA : ∀ x, ∫ y, |y - α| ^ m ∂(κ x) ≤ A * (1 + |x - θ| ^ m))
    (hX : ∀ p : ℕ, MemLp (fun ω => X ω - θ) p μ) (hXm : AEMeasurable X μ) (s : ℝ) (k : ℕ) :
    Integrable (fun ω => (s * (X ω - θ)) ^ k * responseMoment κ α m (X ω)) μ := by
  have h1 := (((integrable_abs_pow hX k).add (integrable_abs_pow hX (k + m))).const_mul
    (A * |s| ^ k))
  refine h1.mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact ((((hXm.sub_const θ).const_mul s).pow_const k).mul
      ((measurable_responseMoment κ α m).comp_aemeasurable hXm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, mul_pow]
    refine (mul_le_mul_of_nonneg_left (abs_responseMoment_le hA (X ω)) (by positivity)).trans
      (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [pow_add]
    ring

omit [IsMarkovKernel κ] in
 
theorem abs_integral_pow_mul_responseMoment_le [IsFiniteMeasure μ] {X : Ω → ℝ} {A : ℝ} {m : ℕ}
    (hA : ∀ x, ∫ y, |y - α| ^ m ∂(κ x) ≤ A * (1 + |x - θ| ^ m))
    (hX : ∀ p : ℕ, MemLp (fun ω => X ω - θ) p μ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    |∫ ω, (s * (X ω - θ)) ^ k * responseMoment κ α m (X ω) ∂μ| ≤
      A * (∫ ω, |s * (X ω - θ)| ^ k ∂μ + s⁻¹ ^ m * ∫ ω, |s * (X ω - θ)| ^ (k + m) ∂μ) := by
  have hsX : ∀ p : ℕ, MemLp (fun ω => s * (X ω - θ)) p μ := fun p => (hX p).const_mul s
  have h1 := integrable_abs_pow hsX k
  have h2 := (integrable_abs_pow hsX (k + m)).const_mul (s⁻¹ ^ m)
  rw [← integral_const_mul, ← integral_add h1 h2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h1.add h2).const_mul A) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul_of_nonneg_left (abs_responseMoment_le hA (X ω)) (by positivity)).trans
    (le_of_eq ?_)
  have h3 : |X ω - θ| ^ m = s⁻¹ ^ m * |s * (X ω - θ)| ^ m := by
    rw [← mul_pow, abs_mul, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']
  rw [h3, pow_add]
  ring

end CovarianceLoss.ChungLimit
