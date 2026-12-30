import CovarianceLoss.BergerCorollary.PowerSums
import CovarianceLoss.BergerCorollary.WeightedSums
import CovarianceLoss.LocalizedSampling.BergerHypotheses
import Mathlib.Analysis.Normed.Algebra.Spectrum













namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling SpectralCollapse
open scoped Topology ENNReal RealInnerProductSpace

 
theorem isUnit_sub_smul_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {Γ : 𝔸} {γ h : ℝ} (hΓ : ∀ u : ℝ, 0 < u → ‖NormedSpace.exp (u • (-Γ))‖ < Real.exp (-(γ * u)))
    (hh : h < γ) : IsUnit (Γ - h • (1 : 𝔸)) := by
  by_contra hcon
  have h1 : -h ∈ spectrum ℝ (-Γ) := by
    rw [spectrum.mem_iff]
    have e : algebraMap ℝ 𝔸 (-h) - -Γ = Γ - h • (1 : 𝔸) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_smul]
      abel
    rwa [e]
  have h2 := spectrum.norm_le_norm_of_mem (exp_mem_spectrum_exp (-Γ) h1)
  have h3 := hΓ 1 one_pos
  rw [one_smul, mul_one] at h3
  rw [← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  exact absurd (h2.trans_lt h3) (not_lt.2 (Real.exp_le_exp.2 (by linarith)))

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]




def SmallPartialSums (μ : Measure Ω) (θ : ℝ) (t : ℕ → Ω → H) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => μ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
    ε ≤ (√N)⁻¹ * (((N : ℝ) / n) ^ θ * ‖∑ k ∈ range n, t (k + 1) ω‖)}) atTop (𝓝 0)

theorem smallPartialSums_zero (μ : Measure Ω) (θ : ℝ) :
    SmallPartialSums μ θ fun _ _ => (0 : H) := by
  intro ε hε
  have h (N : ℕ) : {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
      ε ≤ (√N)⁻¹ * (((N : ℝ) / n) ^ θ * ‖∑ _k ∈ range n, (0 : H)‖)} = ∅ := by
    ext ω
    simp only [sum_const_zero, norm_zero, mul_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and, not_le]
    exact fun _ _ _ => hε
  simp only [h, measure_empty]
  exact tendsto_const_nhds

 
theorem norm_sum_le_of_lt {θ M : ℝ} {N : ℕ} {t : ℕ → H}
    (h : ¬∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
      M ≤ (√N)⁻¹ * (((N : ℝ) / n) ^ θ * ‖∑ k ∈ range n, t (k + 1)‖)) {n : ℕ} (hn : 1 ≤ n)
    (hnN : n ≤ N) : ‖∑ k ∈ range n, t (k + 1)‖ ≤ M * (√N * ((n : ℝ) / N) ^ θ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hn.trans hnN
  have h1 : (√N)⁻¹ * (((N : ℝ) / n) ^ θ * ‖∑ k ∈ range n, t (k + 1)‖) < M := by
    by_contra hcon
    exact h ⟨n, hn, hnN, not_lt.1 hcon⟩
  have h2 : ((N : ℝ) / n) ^ θ * ((n : ℝ) / N) ^ θ = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hn'.ne',
      div_self hN'.ne', Real.one_rpow]
  have h3 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  calc ‖∑ k ∈ range n, t (k + 1)‖
      = (√N)⁻¹ * (((N : ℝ) / n) ^ θ * ‖∑ k ∈ range n, t (k + 1)‖) *
          (√N * ((n : ℝ) / N) ^ θ) := by
        calc _ = ((√N)⁻¹ * √N) * (((N : ℝ) / n) ^ θ * ((n : ℝ) / N) ^ θ) *
              ‖∑ k ∈ range n, t (k + 1)‖ := by rw [inv_mul_cancel₀ h3.ne', h2, one_mul, one_mul]
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1.le (by positivity)

variable [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
  {V : ℕ → Ω → H} {Λ : H →L[ℝ] H} {a c h κ : ℝ}

 
theorem LocalDifferences.integral_norm_cutSum_le (hV : LocalDifferences μ ℱ V) (hc : 0 ≤ c)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (n : ℕ) :
    MemLp (fun ω => (√n)⁻¹ • ∑ k ∈ range n,
        algPow Λ (((k : ℝ) + 1) / n) (cutNoise μ ℱ V (linLevel c) k ω)) 2 μ ∧
      ∫ ω, ‖(√n)⁻¹ • ∑ k ∈ range n,
        algPow Λ (((k : ℝ) + 1) / n) (cutNoise μ ℱ V (linLevel c) k ω)‖ ∂μ ≤ √(c / (4 * κ)) := by
  have hm : MemLp (fun ω => (√n)⁻¹ • ∑ k ∈ range n,
      algPow Λ (((k : ℝ) + 1) / n) (cutNoise μ ℱ V (linLevel c) k ω)) 2 μ :=
    (memLp_finsetSum _ fun (k : ℕ) _ => (algPow Λ (((k : ℝ) + 1) / n)).comp_memLp'
      (hV.memLp_cutNoise (linLevel c) k)).const_smul _
  refine ⟨hm, (integral_norm_le_sqrt hm).trans (Real.sqrt_le_sqrt ?_)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [range_zero, sum_empty, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
    exact div_nonneg hc (by linarith [hκ.1])
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA (k : ℕ) (hk : k < n) : ‖algPow Λ (((k : ℝ) + 1) / n)‖ ^ 2 ≤
      1 * (((k : ℝ) + 1) / n) ^ (-(1 - 4 * κ)) := by
    have hs0 : 0 < ((k : ℝ) + 1) / n := by positivity
    have hs1 : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn']
      exact_mod_cast hk
    refine (pow_le_pow_left₀ (norm_nonneg _) (hΛ _ ⟨hs0, hs1⟩) 2).trans (le_of_eq ?_)
    rw [sq, ← Real.rpow_add hs0, one_mul]
    congr 1
    ring
  have h1 := hV.integral_norm_weighted_sq_le hc (fun k => algPow Λ (((k : ℝ) + 1) / n))
    zero_le_one (p := 1 - 4 * κ) (by linarith [hκ.2]) (by linarith [hκ.1]) hA
  have e (ω : Ω) : ‖(√n)⁻¹ • ∑ k ∈ range n,
      algPow Λ (((k : ℝ) + 1) / n) (cutNoise μ ℱ V (linLevel c) k ω)‖ ^ 2 =
      (n : ℝ)⁻¹ * ‖∑ k ∈ range n,
        algPow Λ (((k : ℝ) + 1) / n) (cutNoise μ ℱ V (linLevel c) k ω)‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt n.cast_nonneg]
  simp only [e]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn'.le)).trans (le_of_eq ?_)
  rw [sub_sub_cancel]
  field_simp

 
theorem LocalDifferences.measureReal_pastNoise_ge_le (hV : LocalDifferences μ ℱ V) (hc : 0 ≤ c)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (ha : 0 < a) (ha1 : a ≤ 1)
    (h : ℝ) (n : ℕ) {K : ℝ} (hK : 0 < K) :
    μ.real {ω | K ≤ ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) *
      (1 + 2 ^ h * ‖powerSum Λ (fun j => V j ω) k‖)} ≤
      μ.real (averagesLe μ ℱ V c)ᶜ + (1 + 2 ^ h * √(c / (4 * κ))) / a / K := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set C : ℕ → Ω → H := fun k ω => (√k)⁻¹ • ∑ j ∈ range k,
    algPow Λ (((j : ℝ) + 1) / k) (cutNoise μ ℱ V (linLevel c) j ω) with hC
  have hCi (k : ℕ) := hV.integral_norm_cutSum_le hc hκ hΛ k
  have hCi' (k : ℕ) : Integrable (fun ω => ‖C k ω‖) μ := ((hCi k).1.integrable one_le_two).norm
  set Z : Ω → ℝ := fun ω => ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) *
    (1 + 2 ^ h * ‖C k ω‖) with hZ
  have hi (k : ℕ) : Integrable (fun ω => ((k : ℝ) + 1) ^ (a - 1) * (1 + 2 ^ h * ‖C k ω‖)) μ :=
    ((integrable_const 1).add ((hCi' k).const_mul _)).const_mul _
  have hZi : Integrable Z μ := (integrable_finsetSum _ fun k _ => hi k).const_mul _
  have hZ0 (ω : Ω) : 0 ≤ Z ω := by positivity
  have h1 : ∫ ω, Z ω ∂μ ≤ (1 + 2 ^ h * √(c / (4 * κ))) / a := by
    have h2 (k : ℕ) : ∫ ω, ((k : ℝ) + 1) ^ (a - 1) * (1 + 2 ^ h * ‖C k ω‖) ∂μ ≤
        ((k : ℝ) + 1) ^ (a - 1) * (1 + 2 ^ h * √(c / (4 * κ))) := by
      rw [integral_const_mul, integral_add (integrable_const 1) ((hCi' k).const_mul _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have h3 := mul_le_mul_of_nonneg_left (hCi k).2 (Real.rpow_nonneg zero_le_two h)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hZ, integral_const_mul, integral_finsetSum _ fun k _ => hi k]
    have h3 := (sum_le_sum fun k (_ : k ∈ range n) => h2 k)
    rw [← sum_mul] at h3
    have h4 := sum_rpow_sub_one_le ha ha1 n
    have h5 : ((n : ℝ) + 1) ^ (-a) * (n : ℝ) ^ a ≤ 1 := by
      rw [Real.rpow_neg hn1.le, inv_mul_le_iff₀ (by positivity), mul_one]
      exact Real.rpow_le_rpow n.cast_nonneg (by linarith) ha.le
    have h6 : 0 ≤ 1 + 2 ^ h * √(c / (4 * κ)) := by positivity
    calc _ ≤ ((n : ℝ) + 1) ^ (-a) * ((n : ℝ) ^ a / a * (1 + 2 ^ h * √(c / (4 * κ)))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 h6)) (by positivity)
      _ = ((n : ℝ) + 1) ^ (-a) * (n : ℝ) ^ a * ((1 + 2 ^ h * √(c / (4 * κ))) / a) := by ring
      _ ≤ 1 * ((1 + 2 ^ h * √(c / (4 * κ))) / a) :=
          mul_le_mul_of_nonneg_right h5 (div_nonneg h6 ha.le)
      _ = _ := one_mul _
  have hsub : {ω | K ≤ ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) *
      (1 + 2 ^ h * ‖powerSum Λ (fun j => V j ω) k‖)} ⊆
        (averagesLe μ ℱ V c)ᶜ ∪ {ω | K ≤ ‖Z ω‖} := by
    intro ω hω
    by_cases h2 : ω ∈ averagesLe μ ℱ V c
    · refine Or.inr ?_
      have e (k : ℕ) : powerSum Λ (fun j => V j ω) k = C k ω := by
        refine congrArg ((√(k : ℝ))⁻¹ • ·) (sum_congr rfl fun j _ => ?_)
        rw [cutNoise_eq_of_mem_averagesLe h2]
      rw [Set.mem_ofPred_eq] at hω ⊢
      simp only [e] at hω
      rw [Real.norm_of_nonneg (hZ0 ω)]
      exact hω
    · exact Or.inl h2
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((measureReal_norm_ge_le_integral_norm hZi hK).trans ?_)
  simp only [Real.norm_of_nonneg (hZ0 _)]
  exact div_le_div_of_nonneg_right h1 hK.le

end CovarianceLoss.BergerCorollary
