import CovarianceLoss.ClippedCLT
import CovarianceLoss.GaussianInterval.QuantileSpace
import CovarianceLoss.SharpMartingale

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

section Fixed

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y : ℕ → Ω → ℝ} {s x c : ℝ}

variable [IsProbabilityMeasure μ]

theorem SignRow.fourth (h : SignRow μ ℱ S Y s x c) {T : Ω → ℝ}
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω))) :
    ∫⁻ ω, ENNReal.ofReal (T ω ^ 4) ∂μ ≤ ENNReal.ofReal 48 := by
  have hm := h.controlled.process
  have hh : BoundedMartingale μ ℱ Y (fun i => √(4 * duration s i)) := by
    refine ⟨hm.start, hm.adapted, ?_, hm.centred⟩
    intro i
    filter_upwards [h.update i, h.clock.jump i] with ω h₁ h₂
    obtain ⟨ha,hb⟩ := slope_mem h.cutoff (remaining s i) (S i ω)
    rw [Real.norm_eq_abs, h₁, abs_mul, abs_of_nonneg ha]
    refine (mul_le_of_le_one_left (abs_nonneg _) hb).trans (Real.le_sqrt_of_sq_le ?_)
    rwa [sq_abs]
  have hu (k : ℕ) : ∑ i ∈ range k, √(4 * duration s i) ^ 2 ≤ 4 := by
    have he (i : ℕ) := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (duration_mem h.pos i).1)
    simp_rw [he]
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by norm_num) (h.clock.sum_le k)
  have hf := hh.fourth_limit_le ht hu
  have he (y : ℝ) : ‖y‖ ^ 4 = y ^ 4 := by
    rw [Real.norm_eq_abs, show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  simp_rw [he] at hf
  norm_num at hf
  exact hf

end Fixed

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)}
  {S Y : ∀ n, ℕ → Ω n → ℝ} {x : ℕ → ℝ} {c : ℝ} {L T : ∀ n, Ω n → ℝ}

theorem terminal_wasserstein {k : ℕ → ℕ} {a : ℝ}
    (h : ∀ n, SignRow (μ n) (ℱ n) (S n) (Y n) (a + k n) (x n) c)
    (ha : 0 < a) (hk : Tendsto k atTop atTop) (hx : Tendsto x atTop (𝓝 0))
    (hL : ∀ n, Measurable (L n)) (hT : ∀ n, Measurable (T n))
    (hl : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => S n i ω) atTop (𝓝 (L n ω)))
    (ht : ∀ n, ∀ᵐ ω ∂μ n, Tendsto (fun i => Y n i ω) atTop (𝓝 (T n ω))) :
    Tendsto (fun n => wassersteinTwo ((μ n).map (T n)) (clippedNormal c)) atTop (𝓝 0) := by
  have hw := terminal_clipped_at_repeat h ha hk hx hL hT hl ht
  have hp (n : ℕ) : ((μ n).map (T n)).toProbabilityMeasure ∈ fourthMomentBall 48 := by
    change (∫⁻ y, ENNReal.ofReal (y ^ 4) ∂(μ n).map (T n)) ≤ _
    rw [lintegral_map (by fun_prop) (hT n)]
    exact ((h n).fourth (ht n)).trans (by norm_num)
  have hν := (isClosed_fourthMomentBall 48).mem_of_tendsto hw (Eventually.of_forall hp)
  exact tendsto_wassersteinTwo (νs := fun n => ⟨_, hp n⟩) (ν := ⟨_, hν⟩)
    (tendsto_subtype_rng.2 hw)

end CovarianceLoss.GaussianInterval.Clipped
