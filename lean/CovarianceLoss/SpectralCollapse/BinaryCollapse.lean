import CovarianceLoss.SpectralCollapse.BinaryProduct
import CovarianceLoss.SpectralCollapse.MetropolisRule
import CovarianceLoss.SpectralCollapse.ScalarInterval











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
open scoped Topology

variable {k : ℕ} {δ a : ℝ}

 
noncomputable def flipSmoother (k : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    PersistentSmoother (Fin k → Bool) :=
  PersistentSmoother.metropolis (flipMatrix k δ) (flipMatrix_mem_rowStochastic h0 h1)
    flipMatrix_symm

 
theorem kernel_flipSmoother_uniformPoint (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (flipSmoother k δ h0 h1).kernel (uniformPoint (Fin k → Bool)) = flipMatrix k δ :=
  PersistentSmoother.kernel_metropolis_uniformPoint _ _

 
theorem isLeast_tangentEigenvalue_flipSmoother (hk : k ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    IsLeast {r : ℝ | IsTangentEigenvalue
      ((flipSmoother k δ h0 (by linarith)).kernel (uniformPoint (Fin k → Bool))) r}
      ((1 - 2 * δ) ^ k) := by
  rw [kernel_flipSmoother_uniformPoint]
  exact isLeast_tangentEigenvalue_flipMatrix hk h0 h1





theorem flip_collapse (hk : k ≠ 0) (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (hδ : (1 - (2 : ℝ) ^ (-(1 / (k : ℝ)))) / 2 ≤ δ) (ha : 0 < a) (q₀ : openSimplex (Fin k → Bool))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool))).real
      {ω | (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool)) ∈
        ((flipSmoother k δ h0.le (by linarith)).rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)}) atTop (𝓝 0) := by
  have hpos : 0 < (1 - 2 * δ) ^ k := pow_pos (by linarith) k
  refine (spectral_threshold_collapse (flipSmoother k δ h0.le (by linarith)) ha q₀ (uniformPoint _)
    (PersistentSmoother.continuous_kernel_metropolis _ _).continuousAt
    (isLeast_tangentEigenvalue_flipSmoother hk h0.le h1.le).1 ?_ ?_).2 α hα
  · exact_mod_cast hpos.ne'
  · rw [Complex.ofReal_re]
    exact (pow_le_half_iff hk h1.le).2 hδ



theorem flip_scalar_collapse (h0 : 1 / 4 ≤ δ) (h1 : δ < 1 / 2) (ha : 0 < a)
    (q₀ : openSimplex (Fin 1 → Bool)) {f : (Fin 1 → Bool) → ℝ} {i j : Fin 1 → Bool}
    (hij : f i ≠ f j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin 1 → Bool) : EuclideanSpace ℝ (Fin 1 → Bool))).real
      {ω | ∑ x, f x * (uniformPoint (Fin 1 → Bool) : EuclideanSpace ℝ (Fin 1 → Bool)) x ∈
        equalTailed (((flipSmoother 1 δ (by linarith) (by linarith)).rule ha q₀).terminalLaw f n
          (samplePrefix n ω)) α}) atTop (𝓝 0) := by
  have hpos : 0 < (1 - 2 * δ) ^ 1 := pow_pos (by linarith) 1
  refine scalar_collapse_of_card_eq_two (by simp) (flipSmoother 1 δ (by linarith) (by linarith)) ha
    q₀ (uniformPoint _) (PersistentSmoother.continuous_kernel_metropolis _ _).continuousAt
    (isLeast_tangentEigenvalue_flipSmoother one_ne_zero (by linarith) h1.le).1 ?_ ?_ hij hα
  · exact_mod_cast hpos.ne'
  · rw [Complex.ofReal_re, pow_one]
    linarith

 
theorem isLeast_flipMatrix_div_uniform (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    IsLeast (Set.range fun z : (Fin k → Bool) × (Fin k → Bool) => flipMatrix k δ z.1 z.2 /
      (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool)) z.2) ((2 * δ) ^ k) := by
  have hcard : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by simp
  have hvalue (x y : Fin k → Bool) : flipMatrix k δ x y /
      (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool)) y =
        2 ^ k * flipMatrix k δ x y := by
    rw [uniformPoint_apply, hcard, div_inv_eq_mul, mul_comm]
  constructor
  · refine ⟨(fun _ => true, fun _ => false), ?_⟩
    simp only [hvalue]
    rw [flipMatrix_apply]
    simp [mul_pow]
  · rintro _ ⟨z, rfl⟩
    simp only [hvalue]
    rw [mul_pow, flipMatrix_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ k = ∏ _m : Fin k, δ := by simp
      _ ≤ ∏ m, (if z.1 m = z.2 m then 1 - δ else δ) := by
          gcongr with m
          split_ifs <;> linarith



theorem flip_minorization_iff (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (g : ℝ) :
    (∀ x y, (1 - g⁻¹) * (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool)) y ≤
      (flipSmoother k δ h0 (by linarith)).kernel (uniformPoint (Fin k → Bool)) x y) ↔
      1 - g⁻¹ ≤ (2 * δ) ^ k := by
  rw [kernel_flipSmoother_uniformPoint]
  have h2 := isLeast_flipMatrix_div_uniform (k := k) h0 h1
  have hpos (y : Fin k → Bool) :
      0 < (uniformPoint (Fin k → Bool) : EuclideanSpace ℝ (Fin k → Bool)) y :=
    (uniformPoint (Fin k → Bool)).2.1 y
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h2.1
    rw [← hz]
    exact (le_div_iff₀ (hpos z.2)).2 (h z.1 z.2)
  · intro h x y
    exact (le_div_iff₀ (hpos y)).1 (h.trans (h2.2 ⟨(x, y), rfl⟩))

end CovarianceLoss.SpectralCollapse
