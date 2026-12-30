import CovarianceLoss.HarmonicMaximal

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicPath

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}

theorem integral_partialSups_le_of_second_moment {S : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (h : BoundedMartingale μ ℱ S b) (K : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (h2 : (∫ ω, ‖S K ω‖ ^ 2 ∂μ) ≤ A ^ 2) :
    (∫ ω, partialSups (fun j ↦ ‖S j ω‖) K ∂μ) ≤ 2 * A := by
  have hm := (h.integral_sq_partialSups_le K).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [show (4 : ℝ) * A ^ 2 = (2 * A) ^ 2 by ring] at hm
  have hi := integral_abs_le_sqrt (h.memLp_partialSups K) hm
  rw [Real.sqrt_sq (by positivity)] at hi
  exact le_trans (integral_mono ((h.memLp_partialSups K).integrable (by norm_num))
    ((h.memLp_partialSups K).integrable (by norm_num)).abs (fun _ ↦ le_abs_self _)) hi

theorem integral_partialSups_mean_le (h : HarmonicPath μ ℱ X Y D s B c w)
    (hs : 0 < s) (K : ℕ) :
    (∫ ω, partialSups (fun j ↦ ‖X j ω - c‖) K ∂μ) ≤ 2 * (B / √s) := by
  have hB := h.bound_nonneg
  refine integral_partialSups_le_of_second_moment h.meanMartingale K (by positivity) ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rw [div_pow, Real.sq_sqrt hs.le, div_eq_mul_inv]
  exact (h.integral_sq_mean_le_gains K).trans (mul_le_mul_of_nonneg_left
    ((sum_inv_sq_le hs K).trans (sub_le_self _ (by positivity))) (sq_nonneg B))

theorem integral_partialSups_square_le (h : HarmonicPath μ ℱ X Y D s B c w)
    (hs : 0 < s) (K : ℕ) :
    (∫ ω, partialSups (fun j ↦ ‖Y j ω - w‖) K ∂μ) ≤ 2 * (B ^ 2 / √s) :=
  integral_partialSups_le_of_second_moment h.squareMartingale K (by positivity)
    ((h.squareMartingale.second_moment_le K).trans (sum_sq_bound_le hs _ K))

theorem integral_partialSups_variance_le (h : HarmonicPath μ ℱ X Y D s B c w)
    (hs : 0 < s) (K : ℕ) :
    Integrable (fun ω ↦ partialSups (fun j ↦ |Y j ω - X j ω ^ 2 - (w - c ^ 2)|) K) μ ∧
    (∫ ω, partialSups (fun j ↦ |Y j ω - X j ω ^ 2 - (w - c ^ 2)|) K ∂μ) ≤
      6 * B ^ 2 / √s := by
  let M := fun ω ↦ partialSups (fun j ↦ ‖X j ω - c‖) K
  let T := fun ω ↦ partialSups (fun j ↦ ‖Y j ω - w‖) K
  have hB := h.bound_nonneg
  have hm : Integrable M μ := (h.meanMartingale.memLp_partialSups K).integrable (by norm_num)
  have ht : Integrable T μ := (h.squareMartingale.memLp_partialSups K).integrable (by norm_num)
  have hl : ∀ᵐ ω ∂μ, partialSups (fun j ↦ |Y j ω - X j ω ^ 2 - (w - c ^ 2)|) K ≤
      T ω + 2 * B * M ω := by
    filter_upwards [ae_all_iff.mpr h.mean_bound] with ω hx
    refine partialSups_le_iff.mpr fun j hj ↦ ?_
    have hx' : |X j ω - c| ≤ M ω :=
      le_partialSups_of_le (fun i ↦ ‖X i ω - c‖) hj
    have hy' : |Y j ω - w| ≤ T ω :=
      le_partialSups_of_le (fun i ↦ ‖Y i ω - w‖) hj
    rw [show Y j ω - X j ω ^ 2 - (w - c ^ 2) =
      (Y j ω - w) - (X j ω + c) * (X j ω - c) by ring]
    refine (abs_sub _ _).trans (add_le_add hy' ?_)
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hx j, h.abs_center_le]))
      hx' (abs_nonneg _) (by positivity)
  let V := fun j ω ↦ |Y j ω - X j ω ^ 2 - (w - c ^ 2)|
  have hv (j : ℕ) : Measurable (V j) := by
    have hx := ((h.mean_adapted j).mono (ℱ.le j)).measurable
    have hy := ((h.square_adapted j).mono (ℱ.le j)).measurable
    unfold V
    fun_prop
  have hv' (k : ℕ) : Measurable (fun ω ↦ partialSups (fun j ↦ V j ω) k) := by
    induction k with
    | zero => simpa only [partialSups_zero] using hv 0
    | succ k ih =>
      simp only [partialSups_add_one]
      exact ih.max (hv _)
  have hi : Integrable (fun ω ↦ partialSups (fun j ↦ V j ω) K) μ := by
    refine (ht.add (hm.const_mul (2 * B))).mono' (hv' K).aestronglyMeasurable ?_
    filter_upwards [hl] with ω hω
    have hn : 0 ≤ partialSups (fun j ↦ V j ω) K := (abs_nonneg _).trans
      (le_partialSups_of_le (fun j ↦ V j ω) (le_refl K))
    rwa [Real.norm_eq_abs, abs_of_nonneg hn]
  refine ⟨hi, le_trans (integral_mono_ae hi (ht.add (hm.const_mul (2 * B))) hl) ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ht (hm.const_mul (2 * B)), integral_const_mul]
  refine (add_le_add (h.integral_partialSups_square_le hs K) (mul_le_mul_of_nonneg_left
    (h.integral_partialSups_mean_le hs K) (show 0 ≤ 2 * B by positivity))).trans ?_
  exact le_of_eq (by ring)

end CovarianceLoss.GaussianInterval.HarmonicPath
