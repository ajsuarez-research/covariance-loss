import CovarianceLoss.ExceedanceCounts.Heyde
import CovarianceLoss.Intervention.ExceedanceBounds
import CovarianceLoss.Intervention.HilbertBudget



















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.ExceedanceCounts
open scoped ENNReal Topology

universe u v

section Criterion

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure E} [IsProbabilityMeasure P] {Φ : E → H}
  {B C : ℝ}

 
theorem sq_mul_integral_norm_sampleError_pow_four_le (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ 2 * ∫ ω, ‖sampleError P Φ n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 4 ∂P + 3 * (∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 2 ∂P) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hd (y : E) : ‖Φ y - ∫ y, Φ y ∂P‖ ≤ B + ‖∫ y, Φ y ∂P‖ :=
    (norm_sub_le _ _).trans (add_le_add (hB y) le_rfl)
  have h1 := integral_norm_featureSum_pow_four_le (P := P) (Φ := fun y => Φ y - ∫ y, Φ y ∂P)
    (hΦ.sub stronglyMeasurable_const) hd (integral_sub_mean_eq_zero hL) n
  simp only [featureSum_sub_mean, norm_smul, mul_pow, Real.norm_of_nonneg hn'.le] at h1
  rw [integral_const_mul] at h1
  set κ := ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 4 ∂P
  set v := ∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 2 ∂P
  have hκ : 0 ≤ κ := integral_nonneg fun y => by positivity
  have h2 : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ∫ ω, ‖sampleError P Φ n ω‖ ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P)) ≤ (n : ℝ) ^ 2 * (κ + 3 * v ^ 2) := by
    refine le_trans (le_of_eq (by ring)) (h1.trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hn'.le (sub_nonneg.2 hn1)) hκ]
  exact le_of_mul_le_mul_left h2 (by positivity)

variable [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]




theorem tendsto_sq_mul_lintegral_exceedances_opinion (R : HarmonicRule E a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    (h4 : ∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 * ∫ ω, ‖meanError R Φ P n ω‖ ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖meanError R Φ P n ω‖) ε ω
        ∂(Measure.infinitePi fun _ : ℕ => P)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (featureVariance P Φ))) := by
  have hL : MemLp Φ 2 P := memLp_two_of_norm_le hΦ hB P
  obtain ⟨G, hg, h0, hG, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ hB
  have h1 := (tendstoInDistribution_opinion_of_centering R hΦ hL hc h0 hG).continuous_comp
    (g := fun z : H => ‖z‖ ^ 2) (by fun_prop)
  have h2 : (fun (n : ℕ) => (fun z : H => ‖z‖ ^ 2) ∘ fun ω : ℕ → E =>
      √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) =
        fun (n : ℕ) ω => n * ‖meanError R Φ P n ω‖ ^ 2 := by
    funext n ω
    rw [Function.comp_apply, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt n.cast_nonneg, meanError]
  rw [h2] at h1
  have hG2 : Integrable (fun z : H => ‖z‖ ^ 2) (G : Measure H) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  have h3 : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(G : Measure H) =
      ENNReal.ofReal (featureVariance P Φ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG2 (ae_of_all _ fun z => sq_nonneg _),
      integral_norm_sq_of_featureCovariance h0 hL hG]
  have h5 := tendsto_sq_mul_lintegral_exceedances (ν := (G : Measure H))
    (measurable_norm_meanError R P hΦ) (fun n ω => norm_nonneg _)
    (fun n => integrable_norm_meanError_pow R P hΦ hB n 4) h4 (ae_of_all _ fun z => sq_nonneg _) h1
  rw [← h3]
  exact h5

end Criterion

namespace Mixture

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {M : Mixture R} {m : ℕ → ℝ} {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {B : ℝ}




theorem BoundedOperators.tendsto_sq_mul_lintegral_exceedances {H₀ : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {Ψ : E → H₀} {L : ℝ}
    (S : M.BoundedOperators Ψ L) (ha : 0 < a) (hbud : M.WithinBudget m)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H) (T : H₀ →L[ℝ] H) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖meanError R (fun y => c₀ + T (Ψ y)) P n ω‖) ε ω
        ∂(Measure.infinitePi fun _ : ℕ => P)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (featureVariance P fun y => c₀ + T (Ψ y)))) := by
  obtain ⟨C, hC, h⟩ := exists_moment_bounds.{u, v} ha B L hm
  obtain ⟨-, h4, -⟩ := h E H₀ R M Ψ P hbud S hΨ hB
  have hint (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have hT (q : Measure E) [IsProbabilityMeasure q] :
      ∫ y, (c₀ + T (Ψ y)) ∂q = c₀ + T (∫ y, Ψ y ∂q) := by
    rw [integral_add (integrable_const _) (T.integrable_comp (hint q)), integral_const,
      probReal_univ, one_smul, T.integral_comp_comm (hint q)]
  have he (n : ℕ) (ω : ℕ → E) : meanError R (fun y => c₀ + T (Ψ y)) P n ω =
      T (meanError R Ψ P n ω) := by
    rw [meanError, meanError, hT, hT, add_sub_add_left_eq_sub, map_sub]
  refine tendsto_sq_mul_lintegral_exceedances_opinion (C := ‖T‖ ^ 4 * C) R
    (stronglyMeasurable_affine c₀ T hΨ) (norm_affine_le c₀ T hB)
    (S.tendstoInMeasure_centering ha hbud hm hΨ hB c₀ T) fun n hn => ?_
  have h1 : ∫ ω, ‖meanError R (fun y => c₀ + T (Ψ y)) P n ω‖ ^ 4
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ‖T‖ ^ 4 * (C / (n + 1) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h4 n) (by positivity))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      ((integrable_norm_meanError_pow R P hΨ hB n 4).const_mul _) (ae_of_all _ fun ω => ?_)
    simp only [he, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 4
  have h2 : (n : ℝ) ^ 2 * (‖T‖ ^ 4 * (C / (n + 1) ^ 2)) ≤ ‖T‖ ^ 4 * C := by
    have h3 : (n : ℝ) ^ 2 / (n + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ n.cast_nonneg (by linarith) 2
    calc (n : ℝ) ^ 2 * (‖T‖ ^ 4 * (C / (n + 1) ^ 2)) =
          ‖T‖ ^ 4 * C * ((n : ℝ) ^ 2 / (n + 1) ^ 2) := by ring
      _ ≤ ‖T‖ ^ 4 * C := mul_le_of_le_one_right (by positivity) h3
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2




theorem tendsto_sq_mul_lintegral_exceedances_of_sqrt_budget (M : Mixture R) (ha : 0 < a)
    (hbud : M.WithinBudget m) (hm : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖meanError R Φ P n ω‖) ε ω
        ∂(Measure.infinitePi fun _ : ℕ => P)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (featureVariance P Φ))) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary E))
  obtain ⟨K, hK⟩ := hm.bddAbove_range
  have hK0 : 0 ≤ K := by simpa using hK ⟨0, rfl⟩
  set D := 2 * B * (a + K) with hD
  have hD0 : 0 ≤ D := by positivity
  have hcen (n : ℕ) (hn : 0 < n) (ω : ℕ → E) :
      ‖∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)‖ ≤
        D / √n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
    have h1 : m n ≤ K * √n := (div_le_iff₀ hs).1 (hK ⟨n, rfl⟩)
    have h2 : a + m n ≤ (a + K) * √n := by nlinarith
    refine (M.norm_centering_le ha.le hbud hΦ hB hn _).trans ?_
    rw [div_le_div_iff₀ (by positivity) hs]
    calc 2 * B * (a + m n) * √n ≤ 2 * B * ((a + K) * √n) * √n := by gcongr
      _ = D * (√n * √n) := by rw [hD]; ring
      _ = D * n := by rw [hsq]
      _ ≤ D * (a + n) := by gcongr; linarith
  refine tendsto_sq_mul_lintegral_exceedances_opinion (C := 8 * ((∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 4 ∂P +
    3 * (∫ y, ‖Φ y - ∫ y, Φ y ∂P‖ ^ 2 ∂P) ^ 2) + D ^ 4)) R hΦ hB
    (tendstoInMeasure_of_tendsto_ae (fun n => (memLp_centering R hΦ hB n).aestronglyMeasurable)
      (ae_of_all _ (M.tendsto_sqrt_centering_zero ha.le hbud hm hΦ hB))) fun n hn => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 (ω : ℕ → E) : ‖meanError R Φ P n ω‖ ^ 4 ≤
      8 * ‖sampleError P Φ n ω‖ ^ 4 + 8 * (D ^ 4 / n ^ 2) := by
    have h2 : meanError R Φ P n ω = sampleError P Φ n ω + (∫ y, Φ y ∂(R.opinion n
        (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)) := by
      rw [meanError, sampleError]
      abel
    have h3 : ‖meanError R Φ P n ω‖ ≤ ‖sampleError P Φ n ω‖ + D / √n := by
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hcen n hn ω))
    have h4 := add_pow_le (norm_nonneg (sampleError P Φ n ω)) (by positivity : 0 ≤ D / √n) 4
    have h5 : (D / √(n : ℝ)) ^ 4 = D ^ 4 / n ^ 2 := by
      rw [div_pow, show 4 = 2 * 2 from rfl, pow_mul √(n : ℝ), Real.sq_sqrt hn'.le]
    norm_num at h4
    rw [h5] at h4
    linarith [pow_le_pow_left₀ (norm_nonneg _) h3 4]
  have h2 : Integrable (fun ω => ‖sampleError P Φ n ω‖ ^ 4)
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound
      ((stronglyMeasurable_sampleError hΦ n).norm.pow 4).aestronglyMeasurable
        ((B + ‖∫ y, Φ y ∂P‖) ^ 4) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (norm_empiricalMean_le hB hn _) le_rfl)) 4
  have h3 : ∫ ω, ‖meanError R Φ P n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      8 * ∫ ω, ‖sampleError P Φ n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) +
        8 * (D ^ 4 / n ^ 2) := by
    have h4 : Integrable (fun ω => 8 * ‖sampleError P Φ n ω‖ ^ 4 + 8 * (D ^ 4 / n ^ 2))
        (Measure.infinitePi fun _ : ℕ => P) := (h2.const_mul 8).add (integrable_const _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) h4
      (ae_of_all _ h1)).trans_eq ?_
    rw [integral_add (h2.const_mul 8) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have h4 := sq_mul_integral_norm_sampleError_pow_four_le (P := P) hΦ hB hn
  have h5 : (n : ℝ) ^ 2 * (8 * (D ^ 4 / n ^ 2)) = 8 * D ^ 4 := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
  rw [mul_add, h5] at h6
  linarith

end Mixture

end CovarianceLoss.Intervention
