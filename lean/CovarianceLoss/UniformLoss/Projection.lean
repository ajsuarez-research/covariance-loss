import CovarianceLoss.MeanSquareLimit















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter Finset

open scoped ENNReal

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem integral_sq_condExp_le_integral_sq {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    ∫ ω, (μ[Y | m]) ω ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  have h1 := HilbertCoupling.integral_sq_eq hY
  have h2 := HilbertCoupling.integral_sq_eq (hY.condExp (m := m) (by norm_num))
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  rw [h1, h2]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hY.eLpNorm_ne_top
    (eLpNorm_condExp_le_eLpNorm Y one_le_two)) 2

 
theorem condExp_mul_sub_const [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {Y Y' : Ω → ℝ}
    (hY : Integrable Y μ) (h : Y' =ᵐ[μ] μ[Y | m]) (c b : ℝ) :
    (fun ω => c * (Y' ω - b)) =ᵐ[μ] μ[fun ω => c * (Y ω - b) | m] := by
  have h1 : (fun ω => c * (Y ω - b)) = c • (Y - fun _ => b) := by
    funext ω
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h2 := condExp_smul (μ := μ) c (Y - fun _ => b) m
  have h3 := condExp_sub (μ := μ) hY (integrable_const b) m
  rw [condExp_const hm] at h3
  rw [h1]
  filter_upwards [h, h2, h3] with ω h4 h5 h6
  rw [h5, Pi.smul_apply, h6, Pi.sub_apply, h4, smul_eq_mul]

 
theorem sq_add_sub_le {a b c p o : ℝ} (ha : |a| ≤ p) (hc : |c| ≤ o) :
    (a + b - c) ^ 2 ≤ 3 * p ^ 2 + 3 * o ^ 2 + 3 * b ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
  rw [sq_abs] at h1 h2
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]



theorem ae_abs_condExp_sub_le {X Y O X' Y' : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hO : Integrable O μ) (hX' : X' =ᵐ[μ] μ[X | m]) (hY' : Y' =ᵐ[μ] μ[Y | m])
    (h : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ O ω) : ∀ᵐ ω ∂μ, |X' ω - Y' ω| ≤ (μ[O | m]) ω := by
  have h2 : μ[X - Y | m] ≤ᵐ[μ] μ[O | m] :=
    condExp_mono (hX.sub hY) hO (h.mono fun ω hω => (abs_le.1 hω).2)
  have h3 : μ[Y - X | m] ≤ᵐ[μ] μ[O | m] :=
    condExp_mono (hY.sub hX) hO (h.mono fun ω hω => by
      have := (abs_le.1 hω).1
      change Y ω - X ω ≤ O ω
      linarith)
  filter_upwards [h2, h3, condExp_sub hX hY m, condExp_sub hY hX m, hX', hY']
    with ω h2 h3 h4 h5 h6 h7
  rw [h4, Pi.sub_apply] at h2
  rw [h5, Pi.sub_apply] at h3
  rw [h6, h7, abs_le]
  constructor <;> linarith

 
theorem lintegral_iSup_sq_sub_le {ι κ : Type*} [Countable ι] [Fintype κ] {Z Z' : ι → Ω → ℝ}
    {O P : Ω → ℝ} (hO : MemLp O 2 μ) (hP : MemLp P 2 μ) (τ : ι → κ) (σ : κ → ι)
    (hD : ∀ k, MemLp (fun ω => Z' (σ k) ω - Z (σ k) ω) 2 μ)
    (h : ∀ i, ∀ᵐ ω ∂μ, |Z i ω - Z (σ (τ i)) ω| ≤ O ω)
    (h' : ∀ i, ∀ᵐ ω ∂μ, |Z' i ω - Z' (σ (τ i)) ω| ≤ P ω) :
    ∫⁻ ω, ⨆ i, ENNReal.ofReal ((Z' i ω - Z i ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (3 * ∫ ω, P ω ^ 2 ∂μ + 3 * ∫ ω, O ω ^ 2 ∂μ +
        3 * ∑ k, ∫ ω, (Z' (σ k) ω - Z (σ k) ω) ^ 2 ∂μ) := by
  let S : Ω → ℝ := fun ω => ∑ k, (Z' (σ k) ω - Z (σ k) ω) ^ 2
  have h2 : ∀ᵐ ω ∂μ, ∀ i, (Z' i ω - Z i ω) ^ 2 ≤ 3 * P ω ^ 2 + 3 * O ω ^ 2 + 3 * S ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [h i, h' i] with ω h3 h4
    have h5 : (Z' (σ (τ i)) ω - Z (σ (τ i)) ω) ^ 2 ≤ S ω :=
      single_le_sum (f := fun k => (Z' (σ k) ω - Z (σ k) ω) ^ 2) (fun k _ => sq_nonneg _)
        (mem_univ (τ i))
    have h6 := sq_add_sub_le (b := Z' (σ (τ i)) ω - Z (σ (τ i)) ω) h4 h3
    rw [show Z' i ω - Z' (σ (τ i)) ω + (Z' (σ (τ i)) ω - Z (σ (τ i)) ω) -
      (Z i ω - Z (σ (τ i)) ω) = Z' i ω - Z i ω by ring] at h6
    linarith
  have hi1 : Integrable (fun ω => 3 * P ω ^ 2) μ := hP.integrable_sq.const_mul 3
  have hi2 : Integrable (fun ω => 3 * O ω ^ 2) μ := hO.integrable_sq.const_mul 3
  have hi3 : Integrable (fun ω => 3 * S ω) μ :=
    (integrable_finsetSum _ fun k _ => (hD k).integrable_sq).const_mul 3
  have hi4 : Integrable (fun ω => 3 * P ω ^ 2 + 3 * O ω ^ 2) μ := hi1.add hi2
  have hi5 : Integrable (fun ω => 3 * P ω ^ 2 + 3 * O ω ^ 2 + 3 * S ω) μ := hi4.add hi3
  have hS (ω : Ω) : 0 ≤ S ω := sum_nonneg fun k _ => sq_nonneg _
  have h7 : ∫ ω, (3 * P ω ^ 2 + 3 * O ω ^ 2 + 3 * S ω) ∂μ = 3 * ∫ ω, P ω ^ 2 ∂μ +
      3 * ∫ ω, O ω ^ 2 ∂μ + 3 * ∑ k, ∫ ω, (Z' (σ k) ω - Z (σ k) ω) ^ 2 ∂μ := by
    rw [integral_add hi4 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => (hD k).integrable_sq]
  rw [← h7, ofReal_integral_eq_lintegral_ofReal hi5 (ae_of_all _ fun ω => add_nonneg
    (add_nonneg (mul_nonneg zero_le_three (sq_nonneg _)) (mul_nonneg zero_le_three (sq_nonneg _)))
    (mul_nonneg zero_le_three (hS ω)))]
  exact lintegral_mono_ae (h2.mono fun ω hω => iSup_le fun i => ENNReal.ofReal_le_ofReal (hω i))

 
theorem lintegral_iSup_sq_condExp_sub_le [IsProbabilityMeasure μ] {ι κ : Type*} [Countable ι]
    [Fintype κ]
    {Z Z' : ι → Ω → ℝ} {O : Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 μ) (hO : MemLp O 2 μ)
    (hZ' : ∀ i, Z' i =ᵐ[μ] μ[Z i | m]) (τ : ι → κ) (σ : κ → ι)
    (h : ∀ i, ∀ᵐ ω ∂μ, |Z i ω - Z (σ (τ i)) ω| ≤ O ω) :
    ∫⁻ ω, ⨆ i, ENNReal.ofReal ((Z' i ω - Z i ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (6 * ∫ ω, O ω ^ 2 ∂μ + 3 * ∑ k, ∫ ω, (Z' (σ k) ω - Z (σ k) ω) ^ 2 ∂μ) := by
  have hZ'2 (i : ι) : MemLp (Z' i) 2 μ := (memLp_congr_ae (hZ' i)).2 ((hZ i).condExp (by norm_num))
  refine (lintegral_iSup_sq_sub_le hO (hO.condExp (m := m) (by norm_num)) τ σ
    (fun k => (hZ'2 _).sub (hZ _)) h fun i => ae_abs_condExp_sub_le
      ((hZ i).integrable one_le_two) ((hZ _).integrable one_le_two) (hO.integrable one_le_two)
      (hZ' i) (hZ' _) (h i)).trans (ENNReal.ofReal_le_ofReal ?_)
  have := integral_sq_condExp_le_integral_sq (m := m) hO
  linarith

end CovarianceLoss.UniformLoss
