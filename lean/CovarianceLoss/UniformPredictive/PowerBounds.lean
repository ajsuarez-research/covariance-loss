import CovarianceLoss.UniformPredictive.ThresholdLevels
import Mathlib.MeasureTheory.Integral.Lebesgue.Add










namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

 
structure PowersWithin (V : ℕ → ℝ) (K J : ℕ) (w : ℝ≥0∞) : Prop where
  start : ∀ m < K * 2 ^ J, ENNReal.ofReal ((V m - V (roundDown J m)) ^ 4) ≤ w
  step : ∀ m < K * 2 ^ J, ENNReal.ofReal ((V (m + 1) - V m) ^ 4) ≤ w
  block : ∀ l < K, ENNReal.ofReal ((V ((l + 1) * 2 ^ J) - V (l * 2 ^ J)) ^ 4) ≤ w

theorem abs_le_of_ofReal_pow_le {x w : ℝ} (hw : 0 ≤ w)
    (h : ENNReal.ofReal (x ^ 4) ≤ ENNReal.ofReal (w ^ 4)) : |x| ≤ w := by
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  rw [← abs_of_nonneg (by positivity : 0 ≤ x ^ 4), abs_pow] at h1
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hw (by norm_num)).1 h1

namespace PowersWithin

variable {V : ℕ → ℝ} {K J : ℕ} {W : ℝ≥0∞}

theorem levelsWithin (h : PowersWithin V K J W) {w : ℝ} (hw : 0 ≤ w)
    (hW : W ≤ ENNReal.ofReal (w ^ 4)) : LevelsWithin V K J w where
  start m hm := abs_le_of_ofReal_pow_le hw ((h.start m hm).trans hW)
  step m hm := abs_le_of_ofReal_pow_le hw ((h.step m hm).trans hW)
  block l hl := abs_le_of_ofReal_pow_le hw ((h.block l hl).trans hW)

theorem congr (h : PowersWithin V K J W) {V' : ℕ → ℝ} (hV : ∀ m ≤ K * 2 ^ J, V' m = V m) :
    PowersWithin V' K J W where
  start m hm := by
    rw [hV m hm.le, hV _ ((roundDown_le J m).trans hm.le)]
    exact h.start m hm
  step m hm := by
    rw [hV m hm.le, hV _ hm]
    exact h.step m hm
  block l hl := by
    rw [hV _ (Nat.mul_le_mul_right _ hl), hV _ (Nat.mul_le_mul_right _ hl.le)]
    exact h.block l hl

 
theorem liminf {X : ℕ → ℕ → ℝ} {W : ℕ → ℝ≥0∞} (h : ∀ N, PowersWithin (X N) K J (W N))
    (hV : ∀ m ≤ K * 2 ^ J, Tendsto (fun N => X N m) atTop (𝓝 (V m))) :
    PowersWithin V K J (liminf W atTop) := by
  have key {i j : ℕ} (hi : i ≤ K * 2 ^ J) (hj : j ≤ K * 2 ^ J)
      (hle : ∀ N, ENNReal.ofReal ((X N i - X N j) ^ 4) ≤ W N) :
      ENNReal.ofReal ((V i - V j) ^ 4) ≤ Filter.liminf W atTop := by
    have h1 : Tendsto (fun N => ENNReal.ofReal ((X N i - X N j) ^ 4)) atTop
        (𝓝 (ENNReal.ofReal ((V i - V j) ^ 4))) :=
      ENNReal.tendsto_ofReal (((hV i hi).sub (hV j hj)).pow 4)
    rw [← h1.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall hle)
  exact {
    start := fun m hm => key hm.le ((roundDown_le J m).trans hm.le) fun N => (h N).start m hm
    step := fun m hm => key hm hm.le fun N => (h N).step m hm
    block := fun l hl => key (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hl.le)
      fun N => (h N).block l hl }

end PowersWithin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

 
theorem exists_limit_bound {K J : ℕ} {X : ℕ → ℕ → Ω → ℝ} {V : ℕ → Ω → ℝ}
    (hV : ∀ m ≤ K * 2 ^ J, ∀ᵐ ω ∂μ, Tendsto (fun N => X N m ω) atTop (𝓝 (V m ω)))
    {W : ℕ → Ω → ℝ} (hW : ∀ N, Integrable (W N) μ) (hW0 : ∀ N ω, 0 ≤ W N ω) {B : ℝ}
    (hB : ∀ N, ∫ ω, W N ω ∂μ ≤ B)
    (h : ∀ N, ∀ᵐ ω ∂μ, PowersWithin (fun m => X N m ω) K J (ENNReal.ofReal (W N ω))) :
    ∃ G : Ω → ℝ≥0∞, Measurable G ∧ ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal B ∧
      ∀ᵐ ω ∂μ, PowersWithin (fun m => V m ω) K J (G ω) := by
  have hm (N : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (W N ω)) μ :=
    (hW N).aemeasurable.ennreal_ofReal
  refine ⟨fun ω => liminf (fun N => (hm N).mk _ ω) atTop, Measurable.liminf fun N =>
    (hm N).measurable_mk, ?_, ?_⟩
  · refine (lintegral_liminf_le fun N => (hm N).measurable_mk).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun N => ?_))
    rw [← lintegral_congr_ae (hm N).ae_eq_mk,
      ← ofReal_integral_eq_lintegral_ofReal (hW N) (ae_of_all _ (hW0 N))]
    exact ENNReal.ofReal_le_ofReal (hB N)
  · have h1 : ∀ᵐ ω ∂μ, ∀ m : Fin (K * 2 ^ J + 1),
        Tendsto (fun N => X N m ω) atTop (𝓝 (V m ω)) :=
      ae_all_iff.2 fun m => hV m (Nat.lt_succ_iff.1 m.2)
    filter_upwards [h1, ae_all_iff.2 h, ae_all_iff.2 fun N => (hm N).ae_eq_mk] with ω h2 h3 h4
    exact PowersWithin.liminf (fun N => h4 N ▸ h3 N) fun m hm' =>
      h2 ⟨m, Nat.lt_succ_of_le hm'⟩

end CovarianceLoss.UniformPredictive
