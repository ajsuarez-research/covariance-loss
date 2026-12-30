import CovarianceLoss.LocalizedSampling.ShiftedIndex
import Mathlib.Analysis.Matrix.Spectrum


















namespace CovarianceLoss.LocalizedSampling

open Filter MeasureTheory ProbabilityTheory SpectralCollapse CovarianceOrder Matrix
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]






structure FabianHypotheses (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (α β : ℝ)
    (U V T : ℕ → Ω → EuclideanSpace ℝ m)
    (D F Q : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (Γ Φ Q₀ P : Matrix m m ℝ) (t : EuclideanSpace ℝ m) (d : m → ℝ) : Prop where
  posDef : Γ.PosDef
  orthogonal : Pᵀ * P = 1
  diagonal : Pᵀ * Γ * P = Matrix.diagonal d
  measurable_drift : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (D n)
  measurable_multiplier : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (F n)
  measurable_innovation : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 (n + 1)] (V n)
   
  tendsto_drift : ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ))
  tendsto_multiplier : ∀ᵐ ω ∂μ,
    Tendsto (fun n => F n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) Φ))
  tendsto_remainder : ∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 t)
   
  centred : ∀ n, 1 ≤ n → μ[V n | 𝒢 n] =ᵐ[μ] 0
  covariance : ∀ n, 1 ≤ n → ∀ w, μ[fun ω => ⟪w, V n ω⟫ ^ 2 | 𝒢 n] =ᵐ[μ] fun ω => ⟪w, Q n ω w⟫
  covariance_bounded : ∃ C, ∀ n ω, ‖Q n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀‖ < C
  tendsto_covariance : ∀ᵐ ω ∂μ,
    Tendsto (fun n => Q n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀))
   
  lindeberg : ∀ r : ℝ, 0 < r → Tendsto
    (fun j : ℕ => ∫ ω in {ω | r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2}, ‖V j ω‖ ^ 2 ∂μ) atTop (𝓝 0)
   
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  beta_nonneg : 0 ≤ β
  gap : ∀ i, (α = 1 → β < 2 * d i) ∧ (α ≠ 1 → 0 < 2 * d i)
   
  recursion : ∀ n, 1 ≤ n → ∀ ω, U (n + 1) ω = U n ω - (n : ℝ) ^ (-α) • D n ω (U n ω) +
    (n : ℝ) ^ (-(α + β) / 2) • F n ω (V n ω) + (n : ℝ) ^ (-α - β / 2) • T n ω

 
theorem eigenvalue_mem_spectrum {A : Matrix m m ℝ} (hA : A.IsHermitian) (i : m) :
    ((hA.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  have h1 : A.charpoly.IsRoot (hA.eigenvalues i) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.1 (hA.eigenvalues_mem_spectrum_real i)
  refine Matrix.mem_spectrum_iff_isRoot_charpoly.2 ?_
  rw [Matrix.charpoly_map]
  exact h1.map (f := Complex.ofRealHom)



theorem exists_diagonalization {A : Matrix m m ℝ} (hA : A.IsSymm)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    ∃ (P : Matrix m m ℝ) (d : m → ℝ), Pᵀ * P = 1 ∧ Pᵀ * A * P = Matrix.diagonal d ∧
      ∀ i, 1 < 2 * d i := by
  have hH : A.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hu := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hu
  have hd := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hd
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, hu, hd, fun i => ?_⟩
  have h := hs _ (eigenvalue_mem_spectrum hH i)
  rw [Complex.ofReal_re] at h
  linarith

 
theorem posDef_of_diagonalization {A P : Matrix m m ℝ} {d : m → ℝ} (hP : Pᵀ * P = 1)
    (hd : Pᵀ * A * P = Matrix.diagonal d) (hpos : ∀ i, 0 < d i) : A.PosDef := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.1 hP
  have e : A = Pᵀᵀ * Matrix.diagonal d * Pᵀ := by
    rw [← hd, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP', Matrix.one_mul,
      Matrix.mul_assoc, hP', Matrix.mul_one]
  have hdet : IsUnit P := IsUnit.of_mul_eq_one Pᵀ hP'
  have h := (PosDef.diagonal hpos).mul_mul_conjTranspose_same (B := P)
    (vecMul_injective_of_isUnit hdet)
  rwa [conjTranspose_eq_transpose_of_trivial, ← transpose_transpose P, transpose_transpose Pᵀ,
    ← e] at h




theorem fabian_covariance {A Γ P : Matrix m m ℝ} {d : m → ℝ} (hP : Pᵀ * P = 1)
    (hd : Pᵀ * A * P = Matrix.diagonal d) (hpos : ∀ i, 1 < 2 * d i) :
    lyapunovShift A * (P * Matrix.of (fun i j => (Pᵀ * Γ * P) i j / (d i + d j - 1)) * Pᵀ) +
      P * Matrix.of (fun i j => (Pᵀ * Γ * P) i j / (d i + d j - 1)) * Pᵀ * (lyapunovShift A)ᵀ =
        Γ := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.1 hP
  set M : Matrix m m ℝ := Matrix.of fun i j => (Pᵀ * Γ * P) i j / (d i + d j - 1) with hM
  set L : Matrix m m ℝ := Matrix.diagonal fun i => d i - 2⁻¹ with hL
  have hB : lyapunovShift A = P * L * Pᵀ := by
    have e1 : L = Pᵀ * lyapunovShift A * P := by
      rw [lyapunovShift, Matrix.mul_sub, Matrix.sub_mul, hd, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hP, hL, smul_one_eq_diagonal, diagonal_sub]
    rw [e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP', Matrix.one_mul, Matrix.mul_assoc, hP',
      Matrix.mul_one]
  have hBt : (lyapunovShift A)ᵀ = P * L * Pᵀ := by
    rw [hB, transpose_mul, transpose_mul, transpose_transpose, hL, diagonal_transpose,
      Matrix.mul_assoc]
  have hmid : L * M + M * L = Pᵀ * Γ * P := by
    ext i j
    have hne : d i + d j - 1 ≠ 0 := by
      have h1 := hpos i
      have h2 := hpos j
      exact ne_of_gt (by linarith)
    rw [Matrix.add_apply, hL, diagonal_mul, mul_diagonal, hM, Matrix.of_apply]
    field_simp
    ring
  have h1 (X Y : Matrix m m ℝ) : P * X * Pᵀ * (P * Y * Pᵀ) = P * (X * Y) * Pᵀ := by
    calc P * X * Pᵀ * (P * Y * Pᵀ) = P * X * (Pᵀ * P) * Y * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, Matrix.mul_one, Matrix.mul_assoc P X Y]
  rw [hBt, hB, h1, h1, ← Matrix.add_mul, ← Matrix.mul_add, hmid]
  calc P * (Pᵀ * Γ * P) * Pᵀ = P * Pᵀ * Γ * (P * Pᵀ) := by simp only [Matrix.mul_assoc]
    _ = Γ := by rw [hP', Matrix.one_mul, Matrix.mul_one]

namespace Scheme

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {a : ℝ}
  {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ : Matrix m m ℝ}




theorem exists_fabianHypotheses
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a) (hA : A.IsSymm)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) :
    ∃ (P : Matrix m m ℝ) (d : m → ℝ), FabianHypotheses μ (previous ℱ) 1 1 S.shiftedState
      S.shiftedNoise (fun _ _ => 0) S.shiftedDrift (fun _ _ => 1) C.shiftedCov A 1 Γ P 0 d := by
  obtain ⟨P, d, hP, hd, hpos⟩ := exists_diagonalization hA hs
  refine ⟨P, d, ?_⟩
  exact
    { posDef := posDef_of_diagonalization hP hd fun i => by linarith [hpos i]
      orthogonal := hP
      diagonal := hd
      measurable_drift := fun n _ => S.stronglyMeasurable_shiftedDrift n
      measurable_multiplier := fun n _ => stronglyMeasurable_const
      measurable_innovation := fun n hn => S.stronglyMeasurable_shiftedNoise hn
      tendsto_drift := hlim.mono fun ω hω => S.tendsto_shiftedDrift hω
      tendsto_multiplier := .of_forall fun ω => by
        rw [map_one]
        exact tendsto_const_nhds
      tendsto_remainder := .of_forall fun ω => tendsto_const_nhds
      centred := fun n _ => S.condExp_shiftedNoise n
      covariance := fun n _ w => condExp_inner_shiftedNoise C n w
      covariance_bounded := by
        refine ⟨C.covBound + ‖toEuclideanCLM (n := m) (𝕜 := ℝ) Γ‖ + 1, fun n ω => ?_⟩
        have h1 := norm_sub_le (C.shiftedCov n ω) (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
        have h2 := C.norm_shiftedCov_le ha n ω
        linarith
      tendsto_covariance := C.tendsto_cov.mono fun ω hω => C.tendsto_shiftedCov hω
      lindeberg := fun r hr => by
        have h1 : Tendsto (fun j : ℕ => r * (j : ℝ) ^ (1 : ℝ)) atTop atTop := by
          simp only [Real.rpow_one]
          exact tendsto_natCast_atTop_atTop.const_mul_atTop hr
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1.eventually_gt_atTop (S.noiseBound ^ 2)] with j hj
        have h2 : {ω | r * (j : ℝ) ^ (1 : ℝ) ≤ ‖S.shiftedNoise j ω‖ ^ 2} = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
          have h3 : ‖S.shiftedNoise j ω‖ ^ 2 ≤ S.noiseBound ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (S.norm_shiftedNoise_le ha j ω) 2
          exact absurd (hj.trans_le (hω.trans h3)) (lt_irrefl _)
        rw [h2, Measure.restrict_empty, integral_zero_measure]
      alpha_pos := one_pos
      alpha_le_one := le_rfl
      beta_nonneg := zero_le_one
      gap := fun i => ⟨fun _ => hpos i, fun h => absurd rfl h⟩
      recursion := fun n hn ω => by
        have e1 : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
        rw [S.shifted_step hn ω, e1, Real.rpow_neg_one, smul_zero, add_zero]
        rfl }

end Scheme

end CovarianceLoss.LocalizedSampling
