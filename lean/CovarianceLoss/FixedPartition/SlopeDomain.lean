import CovarianceLoss.GaussianInterval.CellCoverage
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact















namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {f g φ : E → ℝ} {B C G : ℝ} {c l u : ℝ}

 
def slopeDomain (P : Measure E) (g : E → ℝ) : Set ℝ :=
  {c | ∀ᵐ x ∂P, 0 ≤ 1 + c * g x}

theorem zero_mem_slopeDomain : (0 : ℝ) ∈ slopeDomain P g :=
  ae_of_all _ fun x => by rw [zero_mul, add_zero]; exact zero_le_one

theorem convex_slopeDomain : Convex ℝ (slopeDomain P g) := by
  intro c hc c' hc' s t hs ht hst
  change ∀ᵐ x ∂P, 0 ≤ 1 + (s • c + t • c') * g x
  filter_upwards [hc, hc'] with x h1 h2
  have h3 : 1 + (s • c + t • c') * g x = s * (1 + c * g x) + t * (1 + c' * g x) := by
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination -hst
  rw [h3]
  exact add_nonneg (mul_nonneg hs h1) (mul_nonneg ht h2)

theorem isClosed_slopeDomain : IsClosed (slopeDomain P g) := by
  refine IsSeqClosed.isClosed fun d c hd hlim => ?_
  change ∀ᵐ x ∂P, 0 ≤ 1 + c * g x
  filter_upwards [ae_all_iff.2 hd] with x hx
  exact ge_of_tendsto' ((hlim.mul_const (g x)).const_add 1) hx

variable [IsProbabilityMeasure P]

 
theorem one_le_bound (hg : IsBoundedScore P g G) : 1 ≤ G := by
  have h1 : ∫ x, g x ^ 2 ∂P ≤ ∫ _x, G ^ 2 ∂P := by
    refine integral_mono (hg.integrable_pow 2) (integrable_const _) fun x => ?_
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg.bound x) 2
  rw [hg.second, integral_const, probReal_univ, one_smul] at h1
  nlinarith [hg.nonneg]

 
theorem abs_le_of_mem_slopeDomain (hg : IsBoundedScore P g G) (hc : c ∈ slopeDomain P g) :
    |c| ≤ G := by
  have key (s : ℝ) (hs : |s| ≤ 1) : 0 ≤ G + s * c := by
    have h1 : 0 ≤ ∫ x, (1 + c * g x) * (G + s * g x) ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hc] with x hx
      refine mul_nonneg hx ?_
      have h2 : |s * g x| ≤ G := by
        rw [abs_mul]
        exact (mul_le_mul hs (hg.bound x) (abs_nonneg _) zero_le_one).trans_eq (one_mul G)
      linarith [neg_abs_le (s * g x)]
    have h2 (x : E) : (1 + c * g x) * (G + s * g x) =
        G + (c * G + s) * g x + s * c * g x ^ 2 := by ring
    have h3 : Integrable (fun x => G + (c * G + s) * g x) P :=
      (integrable_const _).add (hg.integrable.const_mul _)
    simp only [h2] at h1
    rw [integral_add h3 ((hg.integrable_pow 2).const_mul _),
      integral_add (integrable_const _) (hg.integrable.const_mul _), integral_const_mul,
      integral_const_mul, hg.mean, hg.second, integral_const, probReal_univ, one_smul] at h1
    linarith
  rw [abs_le]
  constructor
  · linarith [key 1 (by norm_num)]
  · linarith [key (-1) (by norm_num)]

 
theorem Icc_subset_slopeDomain (hg : IsBoundedScore P g G) :
    Icc (-G⁻¹) G⁻¹ ⊆ slopeDomain P g := by
  have hG : 0 < G := one_pos.trans_le (one_le_bound hg)
  intro c hc
  refine ae_of_all _ (hg.one_add_nonneg ?_)
  calc |c| * G ≤ G⁻¹ * G := mul_le_mul_of_nonneg_right (abs_le.2 hc) hG.le
    _ = 1 := inv_mul_cancel₀ hG.ne'



theorem exists_slopeDomain_eq_Icc (hg : IsBoundedScore P g G) :
    ∃ l u, slopeDomain P g = Icc l u ∧ -G ≤ l ∧ l ≤ -G⁻¹ ∧ l < 0 ∧ 0 < u ∧ G⁻¹ ≤ u ∧ u ≤ G := by
  have hG : 0 < G := one_pos.trans_le (one_le_bound hg)
  have hG' : 0 < G⁻¹ := inv_pos.2 hG
  have h1 : IsCompact (slopeDomain P g) := by
    refine isCompact_Icc.of_isClosed_subset isClosed_slopeDomain (s := Icc (-G) G) fun c hc => ?_
    exact abs_le.1 (abs_le_of_mem_slopeDomain hg hc)
  have h2 := eq_Icc_of_connected_compact
    ⟨⟨0, zero_mem_slopeDomain⟩, convex_slopeDomain.isPreconnected⟩ h1
  have h3 := Icc_subset_slopeDomain hg
  have h4 : -G⁻¹ ∈ slopeDomain P g := h3 ⟨le_rfl, by linarith⟩
  have h5 : G⁻¹ ∈ slopeDomain P g := h3 ⟨by linarith, le_rfl⟩
  have h6 : (slopeDomain P g).Nonempty := ⟨0, zero_mem_slopeDomain⟩
  have h7 := (abs_le.1 (abs_le_of_mem_slopeDomain hg (h1.sInf_mem h6))).1
  have h8 := (abs_le.1 (abs_le_of_mem_slopeDomain hg (h1.sSup_mem h6))).2
  rw [h2] at h4 h5
  exact ⟨_, _, h2, h7, h4.1, by linarith [h4.1], by linarith [h5.2], h5.2, h8⟩

 
theorem isProbabilityMeasure_scoreTilt_of_mem (hg : IsBoundedScore P g G)
    (hc : c ∈ slopeDomain P g) : IsProbabilityMeasure (scoreTilt P g c) := by
  constructor
  have hi : Integrable (fun x => 1 + c * g x) P :=
    (integrable_const _).add (hg.integrable.const_mul c)
  rw [scoreTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hc,
    integral_add (integrable_const _) (hg.integrable.const_mul c), integral_const_mul, hg.mean]
  simp

 
theorem integral_scoreTilt_of_mem (hg : IsBoundedScore P g G) (hc : c ∈ slopeDomain P g)
    (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) :
    ∫ x, φ x ∂(scoreTilt P g c) = ∫ x, φ x ∂P + c * ∫ x, g x * φ x ∂P := by
  have h1 : Integrable φ P := integrable_of_abs_le hφ hC
  have h2 : Integrable (fun y => g y * φ y) P :=
    integrable_of_abs_le (hg.measurable.mul hφ) (C := G * C) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hg.bound x) (hC x) (abs_nonneg _) hg.nonneg
  rw [scoreTilt, integral_withDensity_eq_integral_toReal_smul
    (((hg.measurable.const_mul c).const_add 1).ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top), ← integral_const_mul,
    ← integral_add h1 (h2.const_mul c)]
  refine integral_congr_ae ?_
  filter_upwards [hc] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  ring

 
theorem integral_scoreTilt_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hσ : 0 < Var[f; P]) (hc : c ∈ slopeDomain P (score P f)) :
    ∫ y, φ y ∂(scoreTilt P (score P f) c) - ∫ y, f y ∂(scoreTilt P (score P f) c) =
      ∫ y, φ y ∂P - ∫ y, f y ∂P + c * ((cov[φ, f; P] - Var[f; P]) / √Var[f; P]) := by
  have hg := isBoundedScore_score hf hB hσ
  rw [integral_scoreTilt_of_mem hg hc hφ hC, integral_scoreTilt_of_mem hg hc hf hB,
    integral_score_mul hf hB hφ hC, integral_score_mul hf hB hf hB,
    covariance_self hf.aemeasurable]
  ring



theorem criterion_iff_forall_slope (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hσ : 0 < Var[f; P]) :
    (∫ y, φ y ∂P = ∫ y, f y ∂P ∧ cov[φ, f; P] = Var[f; P]) ↔
      ∀ c ∈ slopeDomain P (score P f),
        ∫ y, φ y ∂(scoreTilt P (score P f) c) = ∫ y, f y ∂(scoreTilt P (score P f) c) := by
  have hg := isBoundedScore_score hf hB hσ
  constructor
  · rintro ⟨h1, h2⟩ c hc
    have h3 := integral_scoreTilt_sub hf hB hφ hC hσ hc
    rw [h1, h2, sub_self, sub_self, zero_div, mul_zero, add_zero] at h3
    exact sub_eq_zero.1 h3
  · intro h
    have h1 := integral_scoreTilt_sub hf hB hφ hC hσ zero_mem_slopeDomain
    rw [h 0 zero_mem_slopeDomain, sub_self, zero_mul, add_zero] at h1
    obtain ⟨l, u, h2, -, -, h3, h4, -, -⟩ := exists_slopeDomain_eq_Icc hg
    have h5 : u ∈ slopeDomain P (score P f) := by
      rw [h2]
      exact ⟨(h3.trans h4).le, le_rfl⟩
    have h6 := integral_scoreTilt_sub hf hB hφ hC hσ h5
    rw [h u h5, sub_self, ← h1, zero_add] at h6
    refine ⟨(sub_eq_zero.1 h1.symm), ?_⟩
    have h7 := (mul_eq_zero.1 h6.symm).resolve_left h4.ne'
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h7).resolve_right (Real.sqrt_pos.2 hσ).ne')

 
theorem variance_scoreTilt_of_mem (hg : IsBoundedScore P g G) (hc : c ∈ slopeDomain P g)
    (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) : Var[φ; scoreTilt P g c] =
      ∫ x, φ x ^ 2 ∂P + c * ∫ x, g x * φ x ^ 2 ∂P -
        (∫ x, φ x ∂P + c * ∫ x, g x * φ x ∂P) ^ 2 := by
  have := isProbabilityMeasure_scoreTilt_of_mem hg hc
  have hC2 (x : E) : |φ x ^ 2| ≤ C ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  rw [variance_eq_sub (memLp_two_of_abs_le hφ hC)]
  simp only [Pi.pow_apply]
  rw [integral_scoreTilt_of_mem hg hc (hφ.pow_const 2) hC2, integral_scoreTilt_of_mem hg hc hφ hC]



theorem variance_scoreTilt_interpolation (hg : IsBoundedScore P g G) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hl : l ∈ slopeDomain P g) (hu : u ∈ slopeDomain P g)
    (hc : c ∈ slopeDomain P g) :
    (u - l) * Var[φ; scoreTilt P g c] =
      (u - c) * Var[φ; scoreTilt P g l] + (c - l) * Var[φ; scoreTilt P g u] +
        (∫ x, g x * φ x ∂P) ^ 2 * ((u - c) * (c - l)) * (u - l) := by
  rw [variance_scoreTilt_of_mem hg hl hφ hC, variance_scoreTilt_of_mem hg hu hφ hC,
    variance_scoreTilt_of_mem hg hc hφ hC]
  ring

 
theorem min_le_variance_scoreTilt (hg : IsBoundedScore P g G) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hl : l ∈ slopeDomain P g) (hu : u ∈ slopeDomain P g)
    (hc : c ∈ Icc l u) :
    min Var[φ; scoreTilt P g l] Var[φ; scoreTilt P g u] ≤ Var[φ; scoreTilt P g c] := by
  rcases (hc.1.trans hc.2).eq_or_lt with h | h
  · rw [le_antisymm (hc.2.trans_eq h.symm) hc.1]
    exact min_le_left _ _
  have h1 := variance_scoreTilt_interpolation hg hφ hC hl hu
    (convex_slopeDomain.ordConnected.out hl hu hc)
  have h2 : 0 ≤ (∫ x, g x * φ x ∂P) ^ 2 * ((u - c) * (c - l)) * (u - l) :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 hc.1))) (sub_nonneg.2 h.le)
  have h3 := mul_le_mul_of_nonneg_left
    (min_le_left Var[φ; scoreTilt P g l] Var[φ; scoreTilt P g u]) (sub_nonneg.2 hc.2)
  have h4 := mul_le_mul_of_nonneg_left
    (min_le_right Var[φ; scoreTilt P g l] Var[φ; scoreTilt P g u]) (sub_nonneg.2 hc.1)
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
  linarith

 
theorem mul_le_variance_scoreTilt (hg : IsBoundedScore P g G) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hl : l ∈ slopeDomain P g) (hu : u ∈ slopeDomain P g)
    (hc : c ∈ Icc l u) :
    (∫ x, g x * φ x ∂P) ^ 2 * ((u - c) * (c - l)) ≤ Var[φ; scoreTilt P g c] := by
  rcases (hc.1.trans hc.2).eq_or_lt with h | h
  · rw [le_antisymm (hc.2.trans_eq h.symm) hc.1, sub_self, mul_zero, mul_zero]
    exact variance_nonneg _ _
  have h1 := variance_scoreTilt_interpolation hg hφ hC hl hu
    (convex_slopeDomain.ordConnected.out hl hu hc)
  have h2 := mul_nonneg (sub_nonneg.2 hc.2) (variance_nonneg φ (scoreTilt P g l))
  have h3 := mul_nonneg (sub_nonneg.2 hc.1) (variance_nonneg φ (scoreTilt P g u))
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
  linarith

end CovarianceLoss.FixedPartition
