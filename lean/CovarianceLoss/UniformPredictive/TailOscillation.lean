import CovarianceLoss.UniformPredictive.BlockOscillation
import CovarianceLoss.UniformPredictive.PowerBounds
import CovarianceLoss.UniformPredictive.TailRecursion

















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.StationaryPrediction
open CovarianceLoss.GeneralGains CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

 
def shiftFiltration {Ω : Type*} {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) (n : ℕ) :
    Filtration ℕ m₀ where
  seq k := ℱ (n + k)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_left h n)
  le' k := ℱ.le (n + k)

variable {E : Type u} [MeasurableSpace E]

 
noncomputable def tailHit (K : ∀ n, Kernel ((Fin n → E) × E) E) (p : Measure E) (f : E → ℝ)
    (L n k m : ℕ) (ω : ℕ → E) : ℝ :=
  rowMean K (levelFunction p f L m) (n + k) (samplePrefix (n + k) ω, ω (n + k))

 
noncomputable def tailMean (Q : ∀ n, Kernel (Fin n → E) E) (p : Measure E) (f : E → ℝ)
    (L n k m : ℕ) (ω : ℕ → E) : ℝ :=
  forecast Q (levelFunction p f L m) (n + k) ω

variable {μ : Measure (ℕ → E)} [IsProbabilityMeasure μ] {Q : ∀ n, Kernel (Fin n → E) E}
  {K : ∀ n, Kernel ((Fin n → E) × E) E} {M : Kernel (ℕ → E) E} {γ : ℕ → ℝ} {n : ℕ} {p : Measure E}
  [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] [IsMarkovKernel M]
  [IsProbabilityMeasure p] {f : E → ℝ}

namespace GainTail

section Steps

variable {g : E → ℝ} {C : ℝ}

omit [IsProbabilityMeasure μ] [IsMarkovKernel M] [IsProbabilityMeasure p] in
 
theorem ae_forecast_succ (h : GainTail μ Q K M γ n p) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1)
    (hg : Measurable g) (hC : ∀ y, |g y| ≤ C) (k : ℕ) : ∀ᵐ ω ∂μ,
      forecast Q g (n + k + 1) ω = forecast Q g (n + k) ω + γ (n + k) *
        (rowMean K g (n + k) (samplePrefix (n + k) ω, ω (n + k)) - forecast Q g (n + k) ω) := by
  filter_upwards [h.update k] with ω hω
  have hi (q : Measure E) [IsProbabilityMeasure q] (c : ℝ) :
      Integrable g (ENNReal.ofReal c • q) :=
    (integrable_of_abs_le hg hC).smul_measure ENNReal.ofReal_ne_top
  rw [forecast, hω, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 (h1 _)),
    ENNReal.toReal_ofReal (h0 _)]
  change (1 - γ (n + k)) * forecast Q g (n + k) ω +
    γ (n + k) * rowMean K g (n + k) (samplePrefix (n + k) ω, ω (n + k)) = _
  ring

variable [StandardBorelSpace E] [Nonempty E]

omit [IsMarkovKernel M] [IsProbabilityMeasure p] in
 
theorem condExp_rowMean (h : GainTail μ Q K M γ n p) (hg : Measurable g) (hC : ∀ y, |g y| ≤ C)
    (k : ℕ) : μ[fun ω => rowMean K g (n + k) (samplePrefix (n + k) ω, ω (n + k)) |
      prefixFiltration E (n + k)] =ᵐ[μ] forecast Q g (n + k) := by
  have hm := measurable_rowMean (K := K) hg (n + k)
  have hi : Integrable (fun ω : ℕ → E =>
      rowMean K g (n + k) (samplePrefix (n + k) ω, ω (n + k))) μ :=
    .of_bound (hm.comp ((measurable_samplePrefix (n + k)).prodMk
      (measurable_pi_apply (n + k)))).aestronglyMeasurable C
        (ae_of_all _ fun ω => abs_rowMean_le hC (n + k) _)
  have h2 : μ[fun ω => rowMean K g (n + k) (samplePrefix (n + k) ω, ω (n + k)) |
      prefixFiltration E (n + k)] =ᵐ[μ] fun ω =>
        ∫ y, rowMean K g (n + k) (samplePrefix (n + k) ω, y) ∂Q (n + k) (samplePrefix (n + k) ω) :=
    DirectPosterior.condExp_of_condDistrib (measurable_samplePrefix (n + k))
      (measurable_pi_apply (n + k)) (h.predicts k) hm.stronglyMeasurable hi
  refine h2.trans ?_
  filter_upwards [h.invariant k] with ω h4
  have h5 := HilbertCoupling.invariant_average h4 (integrable_of_abs_le hg hC)
  exact h5

end Steps

variable [StandardBorelSpace E] [Nonempty E]

omit [IsMarkovKernel M] in
 
theorem levelField (h : GainTail μ Q K M γ n p) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1)
    (hf : Measurable f) (L : ℕ) :
    LevelField μ (shiftFiltration (prefixFiltration E) n) L (fun k => γ (n + k))
      (tailHit K p f L n) (tailMean Q p f L n) where
  predicted m := {
    hit_measurable := fun k => ((measurable_rowMean (measurable_levelFunction p L hf m)
      (n + k)).comp (measurable_prefix_next (Nat.lt_succ_self (n + k)))).stronglyMeasurable
    mean_measurable := fun k =>
      stronglyMeasurable_forecast (measurable_levelFunction p L hf m) (n + k)
    hit_nonneg := fun k ω => integral_nonneg fun z => levelFunction_nonneg p L hf m z
    hit_le_one := fun k ω => (le_abs_self _).trans
      (abs_rowMean_le (abs_levelFunction_le p L hf m) (n + k) _)
    mean_nonneg := fun k ω => integral_nonneg fun z => levelFunction_nonneg p L hf m z
    mean_le_one := fun k ω => (le_abs_self _).trans
      (abs_forecast_le (abs_levelFunction_le p L hf m) (n + k) ω)
    condExp_hit := fun k => h.condExp_rowMean (measurable_levelFunction p L hf m)
      (abs_levelFunction_le p L hf m) k }
  hit_mono k ω m m' hm := integral_mono (integrable_levelFunction p L hf m _)
    (integrable_levelFunction p L hf m' _) fun z => levelFunction_mono p L hf z hm
  mean_mono k ω m m' hm := integral_mono (integrable_levelFunction p L hf m _)
    (integrable_levelFunction p L hf m' _) fun z => levelFunction_mono p L hf z hm
  start m hm := h.start.mono fun ω hω => by
    change ∫ z, levelFunction p f L m z ∂Q n (samplePrefix n ω) = m / L
    rw [hω, integral_levelFunction p L hf hm]
  update k m := h.ae_forecast_succ h0 h1 (measurable_levelFunction p L hf m)
    (abs_levelFunction_le p L hf m) k

omit [IsMarkovKernel M] in
 
theorem ae_weightedSum_eq (h : GainTail μ Q K M γ n p) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1)
    (hf : Measurable f) {L m : ℕ} (hm : m ≤ L) (b : ℝ) (N : ℕ) : ∀ᵐ ω ∂μ,
      weightedSum (fun k => b * γ (n + k)) (fun k => tailHit K p f L n k m)
        (fun k => tailMean Q p f L n k m) N ω = b * (tailMean Q p f L n N m ω - m / L) := by
  have H := h.levelField h0 h1 hf L
  induction N with
  | zero =>
    filter_upwards [H.start m hm] with ω hω
    rw [weightedSum, range_zero, sum_empty, hω, sub_self, mul_zero]
  | succ N ih =>
    filter_upwards [ih, H.update N m] with ω h2 h3
    rw [weightedSum_succ, h2, h3]
    ring

 
theorem exists_level_bound (h : GainTail μ Q K M γ n p) (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1)
    (hf : Measurable f) {r b S : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr : ∀ k, ∑ j ∈ range k, γ (n + j) ^ 2 ≤ r) (hb : 0 ≤ b) (hS : 1 ≤ S) (hbS : b ^ 2 * r ≤ S)
    {k₀ J : ℕ} (hk : 0 < k₀) (hJ : 0 < J) (hbK : ∀ k, (b * γ (n + k)) ^ 2 * k₀ ≤ 1) :
    ∃ G : (ℕ → E) → ℝ≥0∞, Measurable G ∧ ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal
        (10 ^ 9 * S ^ 4 * (1 / k₀ + r * (3 / 2) ^ J + r ^ 2 * k₀ ^ 2 * 6 ^ J)) ∧
      ∀ᵐ ω ∂μ, PowersWithin (levelValue b (M ω) p f (k₀ * 2 ^ J)) k₀ J (G ω) := by
  have H := h.levelField h0 h1 hf (k₀ * 2 ^ J)
  have hβ (k : ℕ) : 0 ≤ b * γ (n + k) := mul_nonneg hb (h0 _)
  have hβS (N : ℕ) : ∑ k ∈ range N, (b * γ (n + k)) ^ 2 ≤ S := by
    simp only [mul_pow]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hr N) (sq_nonneg b)).trans hbS
  have hW (N : ℕ) := H.integral_blockBound_le hk (fun k => h0 (n + k)) hr hr0 hr1 hS hβ (hβS N)
  refine exists_limit_bound
    (X := fun N m ω => b * (tailMean Q p f (k₀ * 2 ^ J) n N m ω - m / (k₀ * 2 ^ J : ℕ)))
    (V := fun m ω => levelValue b (M ω) p f (k₀ * 2 ^ J) m)
    (fun m _ => ?_) (fun N => (hW N).1) (fun N ω => blockBound_nonneg ω)
    (fun N => (hW N).2) fun N => ?_
  · filter_upwards [h.ae_tendsto_forecast (measurable_levelFunction p (k₀ * 2 ^ J) hf m)
      (abs_levelFunction_le p (k₀ * 2 ^ J) hf m)] with ω hω
    exact (hω.sub_const _).const_mul b
  · have h2 : ∀ᵐ ω ∂μ, ∀ m : Fin (k₀ * 2 ^ J + 1),
        weightedSum (fun k => b * γ (n + k)) (fun k => tailHit K p f (k₀ * 2 ^ J) n k m)
          (fun k => tailMean Q p f (k₀ * 2 ^ J) n k m) N ω =
            b * (tailMean Q p f (k₀ * 2 ^ J) n N m ω - (m : ℕ) / (k₀ * 2 ^ J : ℕ)) :=
      ae_all_iff.2 fun m => h.ae_weightedSum_eq h0 h1 hf (Nat.lt_succ_iff.1 m.2) b N
    filter_upwards [h2] with ω h3
    obtain ⟨h4, h5, h6⟩ := pow_four_le_blockBound (N := N) H.hit_mono H.mean_mono hk hJ hβ
      (fun k _ => hbK k) ω
    refine PowersWithin.congr (V := fun m => weightedSum (fun k => b * γ (n + k))
      (fun k => tailHit K p f (k₀ * 2 ^ J) n k m) (fun k => tailMean Q p f (k₀ * 2 ^ J) n k m) N ω)
        ⟨fun m hm => ENNReal.ofReal_le_ofReal (h4 m hm),
          fun m hm => ENNReal.ofReal_le_ofReal (h5 m hm),
          fun l hl => ENNReal.ofReal_le_ofReal (h6 l hl)⟩
      fun m hm => (h3 ⟨m, Nat.lt_succ_of_le hm⟩).symm

end GainTail

end CovarianceLoss.UniformPredictive
