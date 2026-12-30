import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.ConditionalExpectation
import CovarianceLoss.AveragedLimit.HurwitzDrift

















namespace CovarianceLoss.AveragedLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix CovarianceLoss.FabianLimit
open scoped Topology RealInnerProductSpace

section Past

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [mF : MeasurableSpace F]
  {ξ : ℕ → Ω → F}

 
def pastFiltration (hξ : ∀ n, Measurable (ξ n)) : Filtration ℕ m₀ where
  seq n := ⨆ k ∈ Set.Iio n, mF.comap (ξ k)
  mono' _ _ h := biSup_mono fun _ hk => lt_of_lt_of_le hk h
  le' _ := iSup₂_le fun k _ => (hξ k).comap_le

theorem measurable_pastFiltration (hξ : ∀ n, Measurable (ξ n)) (n : ℕ) :
    Measurable[pastFiltration hξ (n + 1)] (ξ n) :=
  measurable_iff_comap_le.2 (le_iSup₂_of_le n (Set.mem_Iio.2 n.lt_succ_self) le_rfl)

 
theorem condExp_pastFiltration {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [IsProbabilityMeasure μ] (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ μ)
    {g : F → G} (hg : StronglyMeasurable g) (n : ℕ) :
    μ[fun ω => g (ξ n ω) | pastFiltration hξ n] =ᵐ[μ] fun _ => ∫ ω, g (ξ n ω) ∂μ := by
  have h1 : Indep (⨆ k ∈ ({n} : Set ℕ), mF.comap (ξ k)) (⨆ k ∈ Set.Iio n, mF.comap (ξ k)) μ :=
    indep_iSup_of_disjoint (fun k => (hξ k).comap_le) hind.iIndep (by simp)
  rw [_root_.iSup_singleton] at h1
  exact condExp_indep_eq (hξ n).comap_le ((pastFiltration hξ).le n)
    (hg.comp_measurable (comap_measurable (ξ n))) h1

end Past

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Type*}
  [Fintype m] [DecidableEq m] {γ : ℕ → ℝ} {A Γ Sg : Matrix m m ℝ} {b x₀ : EuclideanSpace ℝ m}
  {x ξ : ℕ → Ω → EuclideanSpace ℝ m}



theorem averagingConditions_iid (hγ : SlowSteps γ) (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ μ) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (h2 : MemLp (ξ 0) 2 μ)
    (h0 : ∫ ω, ξ 0 ω ∂μ = 0) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ n ω, x (n + 1) ω =
      x n ω - γ n • (toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω) - b + ξ n ω)) :
    AveragingConditions μ (pastFiltration hξ) γ (toEuclideanCLM (n := m) (𝕜 := ℝ) A) b x ξ
      (∫ ω, ‖ξ 0 ω‖ ^ 2 ∂μ) where
  steps := hγ
  measurable_start := by
    rw [show x 0 = fun _ => x₀ from funext hx0]
    exact stronglyMeasurable_const
  memLp_start := by
    rw [show x 0 = fun _ => x₀ from funext hx0]
    exact memLp_const _
  measurable_noise n := (measurable_pastFiltration hξ n).stronglyMeasurable
  memLp_noise n := (hid n).symm.memLp_snd h2
  moment n := le_of_eq ((hid n).comp (u := fun v : EuclideanSpace ℝ m => ‖v‖ ^ 2)
    (by fun_prop)).integral_eq
  centred n := by
    have h1 := condExp_pastFiltration hξ hind (g := id) stronglyMeasurable_id n
    refine h1.trans (.of_forall fun ω => ?_)
    simp only [id_eq, Pi.zero_apply]
    rw [(hid n).integral_eq, h0]
  step := hx





theorem tendstoInDistribution_average_iid (hγ : SlowSteps γ)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ μ) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (h2 : MemLp (ξ 0) 2 μ)
    (h0 : ∫ ω, ξ 0 ω ∂μ = 0) (hΓ : ∀ i j, cov[(ξ 0 · i), (ξ 0 · j); μ] = Γ i j)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ n ω, x (n + 1) ω =
      x n ω - γ n • (toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω) - b + ξ n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (average x n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) A⁻¹ b)) atTop id
      (fun _ => μ) (multivariateGaussian 0 (A⁻¹ * Γ * A⁻¹ᵀ)) := by
  have hS : Γ.PosSemidef := by
    convert posSemidef_covariance (fun i => h2.eval_piLp i) using 1
    ext i j
    exact (hΓ i j).symm
  exact (averagingConditions_iid hγ hξ hind hid h2 h0 hx0 hx).tendstoInDistribution_of_hurwitz hA hS
    (tendstoInDistribution_inv_sqrt_smul_sum HasLaw.id h0 hΓ h2 hind hid)






theorem average_attains_benchmark {α : ℝ} (hα : 1 / 2 < α) (hα' : α < 1)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ μ) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) {C : ℝ}
    (hC : ∀ ω, ‖ξ 0 ω‖ ≤ C) (h0 : ∫ ω, ξ 0 ω ∂μ = 0)
    (hΓ : ∀ i j, cov[(ξ 0 · i), (ξ 0 · j); μ] = Γ i j) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ n ω, x (n + 1) ω = x n ω +
      ((n : ℝ) + 1) ^ (-α) • (-toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω) + ξ n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • average x n ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 (A⁻¹ * Γ * A⁻¹ᵀ)) := by
  have hx' (n : ℕ) (ω : Ω) : x (n + 1) ω =
      x n ω - powerStep α n • (toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω) - 0 + -ξ n ω) := by
    rw [hx, powerStep, sub_eq_add_neg (x n ω), ← smul_neg]
    congr 2
    abel
  have h1 := tendstoInDistribution_average_iid (ξ := fun n ω => -ξ n ω) (Γ := Γ)
    (slowSteps_powerStep (by linarith) hα') hA (fun n => (hξ n).neg)
    (hind.comp (fun _ v => -v) fun _ => measurable_neg) (fun n => (hid n).comp measurable_neg)
    (MemLp.of_bound (hξ 0).neg.aestronglyMeasurable C (.of_forall fun ω => by
      rw [norm_neg]
      exact hC ω)) (by rw [integral_neg, h0, neg_zero]) (fun i j => ?_) hx0 hx'
  · simpa using h1
  · rw [← hΓ i j]
    simp only [PiLp.neg_apply]
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]

 
theorem inv_mul_mul_transpose_inv (hA : A.det ≠ 0) (Sg : Matrix m m ℝ) :
    A⁻¹ * (A * Sg * Aᵀ) * A⁻¹ᵀ = Sg := by
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)
  have h2 : Aᵀ * A⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc A⁻¹ * (A * Sg * Aᵀ) * A⁻¹ᵀ = (A⁻¹ * A) * Sg * (Aᵀ * A⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
    _ = Sg := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]



theorem average_attains_samplingCovariance {α : ℝ} (hα : 1 / 2 < α) (hα' : α < 1)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < z.re) (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ μ) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) {C : ℝ}
    (hC : ∀ ω, ‖ξ 0 ω‖ ≤ C) (h0 : ∫ ω, ξ 0 ω ∂μ = 0)
    (hΓ : ∀ i j, cov[(ξ 0 · i), (ξ 0 · j); μ] = (A * Sg * Aᵀ) i j) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ n ω, x (n + 1) ω = x n ω +
      ((n : ℝ) + 1) ^ (-α) • (-toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω) + ξ n ω)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • average x n ω) atTop id (fun _ => μ)
      (multivariateGaussian 0 Sg) := by
  have h1 := average_attains_benchmark hα hα' hA hξ hind hid hC h0 hΓ hx0 hx
  rwa [inv_mul_mul_transpose_inv (det_ne_zero_of_hurwitz hA)] at h1

end CovarianceLoss.AveragedLimit
