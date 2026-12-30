import CovarianceLoss.ExternalLimit.MatrixLimit
import CovarianceLoss.FabianLimit.LyapunovSolution
import Mathlib.Probability.Distributions.Gaussian.Multivariate


















namespace CovarianceLoss.FabianLimit

open Filter MeasureTheory ProbabilityTheory Topology Matrix Finset
open CovarianceLoss.LocalizedSampling
open scoped RealInnerProductSpace

variable {m Ω : Type*} [Fintype m] [DecidableEq m] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝒢 : Filtration ℕ m₀} {α β : ℝ} {U V T : ℕ → Ω → EuclideanSpace ℝ m}
  {D F : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
  {Γ Φ Q₀ P : Matrix m m ℝ} {t : EuclideanSpace ℝ m} {d : m → ℝ}

 

omit [DecidableEq m] in
theorem inner_sq_eq_sum_coord (u v : EuclideanSpace ℝ m) :
    ⟪u, v⟫ ^ 2 = ∑ p : m × m, u p.1 * u p.2 * (v p.1 * v p.2) := by
  rw [PiLp.inner_apply, sq, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem inner_map_eq_sum_coord (A : Matrix m m ℝ) (u : EuclideanSpace ℝ m) :
    ⟪u, toEuclideanCLM (n := m) (𝕜 := ℝ) A u⟫ = ∑ p : m × m, u p.1 * u p.2 * A p.1 p.2 := by
  rw [inner_toEuclideanCLM, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun j _ => by ring

 



theorem PowerRecursion.tendstoInDistribution_matrix [IsProbabilityMeasure μ]
    (h : PowerRecursion μ 𝒢 α β U V T D F (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
      (toEuclideanCLM (n := m) (𝕜 := ℝ) Φ) (toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀) t)
    (hP : Pᵀ * P = 1) (hd : Pᵀ * Γ * P = Matrix.diagonal d)
    (hgap : ∀ i, betaPlus α β < 2 * d i) (hQ : Q₀ᵀ = Q₀) :
    TendstoInDistribution (fun (k : ℕ) ω => ((k : ℝ) + 1) ^ (β / 2) • U (k + 1) ω) atTop id
      (fun _ => μ) (multivariateGaussian
        (toEuclideanCLM (n := m) (𝕜 := ℝ) (Γ - (betaPlus α β / 2) • (1 : Matrix m m ℝ))⁻¹ t)
        (fabianCovariance (betaPlus α β) (Φ * Q₀ * Φᵀ) P d)) := by
  set c := betaPlus α β
  set B : Matrix m m ℝ := Γ - (c / 2) • 1 with hB
  set S : Matrix m m ℝ := Φ * Q₀ * Φᵀ with hS
  set K : Matrix m m ℝ := fabianCovariance c S P d with hK
  set E := toEuclideanCLM (n := m) (𝕜 := ℝ)
  set w : EuclideanSpace ℝ m := E B⁻¹ t with hw
  have hBE : E Γ - (c / 2) • 1 = E B := by rw [hB, map_sub, map_smul, map_one]
  have hadj (A : Matrix m m ℝ) : ContinuousLinearMap.adjoint (E A) = E Aᵀ :=
    (ExternalLimit.toEuclideanCLM_transpose A).symm
  have hSE : E Φ ∘L E Q₀ ∘L ContinuousLinearMap.adjoint (E Φ) = E S := by
    rw [hadj, hS, map_mul, map_mul, mul_assoc]
    rfl
  have hBpos : B.PosDef := posDef_of_diagonalization hP (diagonal_shift hP hd (c / 2)) fun i => by
    linarith [hgap i]
  have hsol : E B w = t := by
    have h1 : E B * E B⁻¹ = 1 := by
      rw [← map_mul, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).1 hBpos.isUnit), map_one]
    exact DFunLike.congr_fun h1 t
  have hlyap (v : EuclideanSpace ℝ m) : ⟪v, E K (ContinuousLinearMap.adjoint (E B) v)⟫ +
      ⟪ContinuousLinearMap.adjoint (E B) v, E K v⟫ = ⟪v, E S v⟫ := by
    have h1 : E K * E Bᵀ + E B * E K = E S := by
      rw [← map_mul, ← map_mul, ← map_add, add_comm, fabianCovariance_lyapunov S hP hd hgap]
    rw [ContinuousLinearMap.adjoint_inner_left, hadj, ← inner_add_right, ← h1]
    rfl
  have hSt : Sᵀ = S := by
    rw [hS, transpose_mul, transpose_mul, transpose_transpose, hQ, Matrix.mul_assoc]
  have hKt : Kᵀ = K := fabianCovariance_transpose hSt c P d
  have hQ0 (u : EuclideanSpace ℝ m) : 0 ≤ ⟪u, E Q₀ u⟫ := by
    have h1 : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ (μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω :=
      ae_all_iff.2 fun n => condExp_nonneg (.of_forall fun ω => sq_nonneg _)
    obtain ⟨ω, h2, h3⟩ := (h1.and (h.tendsto_covariance u)).exists
    exact ge_of_tendsto' h3 h2
  have hS0 (v : EuclideanSpace ℝ m) : 0 ≤ ⟪v, E S v⟫ := by
    rw [← hSE]
    have h1 := hQ0 (ContinuousLinearMap.adjoint (E Φ) v)
    rwa [ContinuousLinearMap.adjoint_inner_left] at h1
  have hcoer : ∃ b > 0, ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, E B x⟫ := by
    obtain ⟨b, hb, h1⟩ := coercive_of_diagonalization hP hd hgap
    refine ⟨b, hb, fun x => ?_⟩
    have h2 := h1 x
    have h3 : ⟪x, E B x⟫ = ⟪x, E Γ x⟫ - c / 2 * ‖x‖ ^ 2 := by
      rw [← hBE, ← real_inner_self_eq_norm_sq, ← real_inner_smul_right, ← inner_sub_right]
      rfl
    linarith
  obtain ⟨b, hb, hbB⟩ := hcoer
  have hK0 (v : EuclideanSpace ℝ m) : 0 ≤ ⟪v, E K v⟫ := by
    refine nonneg_of_lyapunov hb hbB (fun x y => ?_) hS0 hlyap v
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hKt]
  have hKpos : K.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    · have h1 := hK0 (WithLp.toLp 2 x)
      rwa [inner_toEuclideanCLM] at h1
  have hY : AEMeasurable (fun x : EuclideanSpace ℝ m => x - w) (multivariateGaussian w K) :=
    (measurable_id.sub_const w).aemeasurable
  have hYc (u : EuclideanSpace ℝ m) :
      charFun ((multivariateGaussian w K).map fun x => x - w) u =
        (Real.exp (-(⟪u, E K u⟫ / 2)) : ℂ) := by
    simp only [sub_eq_add_neg _ w]
    rw [charFun_map_add_const, charFun_multivariateGaussian hKpos, ← Complex.exp_add,
      inner_neg_left, real_inner_comm w u, inner_toEuclideanCLM, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hlim := h.tendstoInDistribution hK0 (by rw [hBE, hSE]; exact hlyap) (by rw [hBE]; exact hsol)
    hY hYc
  simp only [sub_add_cancel] at hlim
  exact hlim

 








structure FabianConditions (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (α β : ℝ)
    (U V T : ℕ → Ω → EuclideanSpace ℝ m)
    (D F : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (Γ Φ Q₀ P : Matrix m m ℝ) (t : EuclideanSpace ℝ m) (d : m → ℝ) : Prop where
  orthogonal : Pᵀ * P = 1
  diagonal : Pᵀ * Γ * P = Matrix.diagonal d
  measurable_state : ∀ n, 1 ≤ n → AEStronglyMeasurable (U n) μ
  measurable_drift : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (D n)
  measurable_multiplier : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (F n)
  measurable_innovation : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 (n + 1)] (V n)
  memLp_innovation : ∀ n, 1 ≤ n → MemLp (V n) 2 μ
   
  tendsto_drift : ∀ᵐ ω ∂μ, Tendsto (fun n => D n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ))
  tendsto_multiplier : ∀ᵐ ω ∂μ,
    Tendsto (fun n => F n ω) atTop (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) Φ))
  remainder : (∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 t)) ∨
    (∀ n, 1 ≤ n → Integrable (T n) μ) ∧ Tendsto (fun n => ∫ ω, ‖T n ω - t‖ ∂μ) atTop (𝓝 0)
   
  centred : ∀ n, 1 ≤ n → μ[V n | 𝒢 n] =ᵐ[μ] 0
  covariance_bounded : ∃ C, ∀ n, 1 ≤ n → ∀ i j, ∀ᵐ ω ∂μ,
    |(μ[fun ω => V n ω i * V n ω j | 𝒢 n]) ω - Q₀ i j| ≤ C
  tendsto_covariance : ∀ i j, ∀ᵐ ω ∂μ,
    Tendsto (fun n => (μ[fun ω => V n ω i * V n ω j | 𝒢 n]) ω) atTop (𝓝 (Q₀ i j))
   
  lindeberg : (∀ r > 0, Tendsto
      (fun j : ℕ => ∫ ω in {ω | r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2}, ‖V j ω‖ ^ 2 ∂μ) atTop (𝓝 0)) ∨
    α = 1 ∧ ∀ r > 0, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
      ∫ ω in {ω | r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2}, ‖V j ω‖ ^ 2 ∂μ) atTop (𝓝 0)
   
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  beta_nonneg : 0 ≤ β
  gap : ∀ i, betaPlus α β < 2 * d i
   
  recursion : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, U (n + 1) ω = U n ω - (n : ℝ) ^ (-α) • D n ω (U n ω) +
    (n : ℝ) ^ (-(α + β) / 2) • F n ω (V n ω) + (n : ℝ) ^ (-α - β / 2) • T n ω

omit [DecidableEq m] in
theorem abs_sum_coord_le {C : ℝ} (u : EuclideanSpace ℝ m) {q : m × m → ℝ} (hq : ∀ p, |q p| ≤ C) :
    |∑ p : m × m, u p.1 * u p.2 * q p| ≤ Fintype.card (m × m) * C * ‖u‖ ^ 2 := by
  have h1 (p : m × m) : |u p.1 * u p.2 * q p| ≤ C * ‖u‖ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |u p.1| * |u p.2| * |q p| ≤ ‖u‖ * ‖u‖ * C :=
          mul_le_mul (mul_le_mul (PiLp.norm_apply_le u p.1) (PiLp.norm_apply_le u p.2)
            (abs_nonneg _) (norm_nonneg _)) (hq p) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => h1 p)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

namespace FabianConditions

 
theorem posDef (h : FabianConditions μ 𝒢 α β U V T D F Γ Φ Q₀ P t d) : Γ.PosDef := by
  refine posDef_of_diagonalization h.orthogonal h.diagonal fun i => ?_
  have h1 := h.gap i
  have h2 : 0 ≤ betaPlus α β := by
    rw [betaPlus]
    split_ifs
    exacts [h.beta_nonneg, le_rfl]
  linarith

theorem memLp_coord (h : FabianConditions μ 𝒢 α β U V T D F Γ Φ Q₀ P t d) {n : ℕ} (hn : 1 ≤ n)
    (i : m) : MemLp (fun ω => V n ω i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (h.memLp_innovation n hn)



theorem condExp_inner_sq (h : FabianConditions μ 𝒢 α β U V T D F Γ Φ Q₀ P t d) {n : ℕ}
    (hn : 1 ≤ n) (u : EuclideanSpace ℝ m) :
    μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n] =ᵐ[μ] fun ω => ∑ p : m × m, u p.1 * u p.2 *
      (μ[fun ω => V n ω p.1 * V n ω p.2 | 𝒢 n]) ω := by
  set X : m × m → Ω → ℝ := fun p => (u p.1 * u p.2) • fun ω => V n ω p.1 * V n ω p.2
  have h1 : (fun ω => ⟪u, V n ω⟫ ^ 2) = ∑ p, X p := by
    funext ω
    rw [Finset.sum_apply, inner_sq_eq_sum_coord]
    rfl
  have h2 (p) : Integrable (X p) μ :=
    ((h.memLp_coord hn p.1).integrable_mul (h.memLp_coord hn p.2)).smul _
  have h3 (p) : μ[X p | 𝒢 n] =ᵐ[μ]
      (u p.1 * u p.2) • μ[fun ω => V n ω p.1 * V n ω p.2 | 𝒢 n] := condExp_smul _ _ _
  have h4 := condExp_finsetSum (m := 𝒢 n) (s := univ) (f := X) (μ := μ) fun p _ => h2 p
  rw [← h1] at h4
  filter_upwards [h4, ae_all_iff.2 h3] with ω h5 h6
  rw [h5, Finset.sum_apply]
  exact sum_congr rfl fun p _ => h6 p

theorem powerRecursion (h : FabianConditions μ 𝒢 α β U V T D F Γ Φ Q₀ P t d) :
    PowerRecursion μ 𝒢 α β U V T D F (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
      (toEuclideanCLM (n := m) (𝕜 := ℝ) Φ) (toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀) t where
  alpha_pos := h.alpha_pos
  alpha_le_one := h.alpha_le_one
  coercive := coercive_of_diagonalization h.orthogonal h.diagonal h.gap
  measurable_state := h.measurable_state
  measurable_drift := h.measurable_drift
  measurable_multiplier := h.measurable_multiplier
  measurable_innovation := h.measurable_innovation
  memLp_innovation := h.memLp_innovation
  tendsto_drift := h.tendsto_drift
  tendsto_multiplier := h.tendsto_multiplier
  remainder := h.remainder
  centred := h.centred
  covariance_bounded := by
    obtain ⟨C, hC⟩ := h.covariance_bounded
    refine ⟨Fintype.card (m × m) * C, fun n hn u => ?_⟩
    have h1 : ∀ᵐ ω ∂μ, ∀ p : m × m,
        |(μ[fun ω => V n ω p.1 * V n ω p.2 | 𝒢 n]) ω - Q₀ p.1 p.2| ≤ C :=
      ae_all_iff.2 fun p => hC n hn p.1 p.2
    filter_upwards [h.condExp_inner_sq hn u, h1] with ω h2 h3
    rw [h2, inner_map_eq_sum_coord, ← sum_sub_distrib]
    simp only [← mul_sub]
    exact abs_sum_coord_le u h3
  tendsto_covariance := fun u => by
    have h1 : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → (μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω =
        ∑ p : m × m, u p.1 * u p.2 * (μ[fun ω => V n ω p.1 * V n ω p.2 | 𝒢 n]) ω :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun hn => h.condExp_inner_sq hn u
    have h2 : ∀ᵐ ω ∂μ, ∀ p : m × m, Tendsto
        (fun n => (μ[fun ω => V n ω p.1 * V n ω p.2 | 𝒢 n]) ω) atTop (𝓝 (Q₀ p.1 p.2)) :=
      ae_all_iff.2 fun p => h.tendsto_covariance p.1 p.2
    filter_upwards [h1, h2] with ω h3 h4
    rw [inner_map_eq_sum_coord]
    refine (tendsto_finsetSum univ fun p _ => (h4 p).const_mul (u p.1 * u p.2)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h3 n hn).symm
  lindeberg := h.lindeberg
  recursion := h.recursion

 
theorem transpose_covariance [IsProbabilityMeasure μ]
    (h : FabianConditions μ 𝒢 α β U V T D F Γ Φ Q₀ P t d) : Q₀ᵀ = Q₀ := by
  ext i j
  obtain ⟨ω, h1, h2⟩ := ((h.tendsto_covariance j i).and (h.tendsto_covariance i j)).exists
  have h3 (n : ℕ) : (fun ω => V n ω j * V n ω i) = fun ω => V n ω i * V n ω j :=
    funext fun ω => mul_comm _ _
  simp only [h3] at h1
  exact tendsto_nhds_unique h1 h2




theorem tendstoInDistribution [IsProbabilityMeasure μ]
    (h : FabianConditions μ 𝒢 α β U V T D F Γ Φ Q₀ P t d) :
    TendstoInDistribution (fun (k : ℕ) ω => ((k : ℝ) + 1) ^ (β / 2) • U (k + 1) ω) atTop id
      (fun _ => μ) (multivariateGaussian
        (toEuclideanCLM (n := m) (𝕜 := ℝ) (Γ - (betaPlus α β / 2) • (1 : Matrix m m ℝ))⁻¹ t)
        (fabianCovariance (betaPlus α β) (Φ * Q₀ * Φᵀ) P d)) :=
  h.powerRecursion.tendstoInDistribution_matrix h.orthogonal h.diagonal h.gap
    h.transpose_covariance

end FabianConditions

 

variable {Q : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}

theorem betaPlus_lt (h : FabianHypotheses μ 𝒢 α β U V T D F Q Γ Φ Q₀ P t d) (i : m) :
    betaPlus α β < 2 * d i := by
  rw [betaPlus]
  split_ifs with h1
  exacts [(h.gap i).1 h1, (h.gap i).2 h1]

theorem powerRecursion_of_fabianHypotheses
    (h : FabianHypotheses μ 𝒢 α β U V T D F Q Γ Φ Q₀ P t d)
    (hU : ∀ n, 1 ≤ n → AEStronglyMeasurable (U n) μ) (hV : ∀ n, 1 ≤ n → MemLp (V n) 2 μ) :
    PowerRecursion μ 𝒢 α β U V T D F (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
      (toEuclideanCLM (n := m) (𝕜 := ℝ) Φ) (toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀) t where
  alpha_pos := h.alpha_pos
  alpha_le_one := h.alpha_le_one
  coercive := coercive_of_diagonalization h.orthogonal h.diagonal (betaPlus_lt h)
  measurable_state := hU
  measurable_drift := h.measurable_drift
  measurable_multiplier := h.measurable_multiplier
  measurable_innovation := h.measurable_innovation
  memLp_innovation := hV
  tendsto_drift := h.tendsto_drift
  tendsto_multiplier := h.tendsto_multiplier
  remainder := Or.inl h.tendsto_remainder
  centred := h.centred
  covariance_bounded := by
    obtain ⟨C, hC⟩ := h.covariance_bounded
    refine ⟨C, fun n hn u => ?_⟩
    filter_upwards [h.covariance n hn u] with ω h1
    rw [h1, ← inner_sub_right]
    have h2 : ‖(Q n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀) u‖ ≤ C * ‖u‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ (hC n ω).le u
    calc _ ≤ ‖u‖ * ‖(Q n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) Q₀) u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (C * ‖u‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  tendsto_covariance := fun u => by
    have h1 : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → (μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω = ⟪u, Q n ω u⟫ :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun hn => h.covariance n hn u
    filter_upwards [h1, h.tendsto_covariance] with ω h2 h3
    have h4 : Continuous fun A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m => ⟪u, A u⟫ := by
      fun_prop
    refine ((h4.tendsto _).comp h3).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h2 n hn).symm
  lindeberg := Or.inl h.lindeberg
  recursion := fun n hn => .of_forall (h.recursion n hn)




theorem tendstoInDistribution_of_fabianHypotheses [IsProbabilityMeasure μ]
    (h : FabianHypotheses μ 𝒢 α β U V T D F Q Γ Φ Q₀ P t d)
    (hU : ∀ n, 1 ≤ n → AEStronglyMeasurable (U n) μ) (hV : ∀ n, 1 ≤ n → MemLp (V n) 2 μ)
    (hQ : Q₀ᵀ = Q₀) :
    TendstoInDistribution (fun (k : ℕ) ω => ((k : ℝ) + 1) ^ (β / 2) • U (k + 1) ω) atTop id
      (fun _ => μ) (multivariateGaussian
        (toEuclideanCLM (n := m) (𝕜 := ℝ) (Γ - (betaPlus α β / 2) • (1 : Matrix m m ℝ))⁻¹ t)
        (fabianCovariance (betaPlus α β) (Φ * Q₀ * Φᵀ) P d)) :=
  (powerRecursion_of_fabianHypotheses h hU hV).tendstoInDistribution_matrix h.orthogonal
    h.diagonal (betaPlus_lt h) hQ

end CovarianceLoss.FabianLimit
