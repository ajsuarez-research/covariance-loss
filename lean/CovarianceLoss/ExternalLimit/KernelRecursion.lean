import CovarianceLoss.ExternalLimit.ConditionalKernel
import CovarianceLoss.ExternalLimit.FortNonlinear































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Moments

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {G : Type*} [NormedAddCommGroup G]
  {f : 𝒳 → G} {p : ℝ} {M : ℝ≥0}

 
theorem memLp_of_lintegral_rpow_le (hf : AEStronglyMeasurable f ν) (hp : 0 < p)
    (hM : ∫⁻ y, ‖f y‖ₑ ^ p ∂ν ≤ M) : MemLp f (ENNReal.ofReal p) ν := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  refine (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top hf).2 ?_)
  rw [ENNReal.toReal_ofReal hp.le]
  exact hM.trans_lt ENNReal.coe_lt_top

 
theorem memLp_two_of_lintegral_rpow_le [IsFiniteMeasure ν] (hf : AEStronglyMeasurable f ν)
    (hp : 2 ≤ p) (hM : ∫⁻ y, ‖f y‖ₑ ^ p ∂ν ≤ M) : MemLp f 2 ν := by
  refine (memLp_of_lintegral_rpow_le hf (by linarith) hM).mono_exponent ?_
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal hp

 
theorem le_one_add_rpow (u : ℝ≥0∞) (hp : 1 ≤ p) : u ≤ 1 + u ^ p := by
  rcases le_total u 1 with h | h
  · exact h.trans le_self_add
  · calc u = u ^ (1 : ℝ) := (ENNReal.rpow_one u).symm
      _ ≤ u ^ p := ENNReal.rpow_le_rpow_of_exponent_le h hp
      _ ≤ 1 + u ^ p := le_add_self

variable [NormedSpace ℝ G] [IsProbabilityMeasure ν]

 
theorem eNorm_integral_le_one_add (hp : 1 ≤ p) (hM : ∫⁻ y, ‖f y‖ₑ ^ p ∂ν ≤ M) :
    ‖∫ y, f y ∂ν‖ₑ ≤ 1 + M := by
  calc ‖∫ y, f y ∂ν‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, (1 + ‖f y‖ₑ ^ p) ∂ν := lintegral_mono fun y => le_one_add_rpow _ hp
    _ = 1 + ∫⁻ y, ‖f y‖ₑ ^ p ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + M := by gcongr



theorem lintegral_eNorm_sub_integral_rpow_le (hp : 1 ≤ p) (hM : ∫⁻ y, ‖f y‖ₑ ^ p ∂ν ≤ M) :
    ∫⁻ y, ‖f y - ∫ z, f z ∂ν‖ₑ ^ p ∂ν ≤ 2 ^ (p - 1) * (M + (1 + M) ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : ((2 : ℝ≥0∞) ^ (p - 1)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  calc ∫⁻ y, ‖f y - ∫ z, f z ∂ν‖ₑ ^ p ∂ν
      ≤ ∫⁻ y, 2 ^ (p - 1) * (‖f y‖ₑ ^ p + ‖∫ z, f z ∂ν‖ₑ ^ p) ∂ν := by
        refine lintegral_mono fun y => ?_
        exact (ENNReal.rpow_le_rpow (eNorm_sub_le) hp0).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    _ = 2 ^ (p - 1) * (∫⁻ y, ‖f y‖ₑ ^ p ∂ν + ‖∫ z, f z ∂ν‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ h2, lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one]
    _ ≤ 2 ^ (p - 1) * (M + (1 + M) ^ p) := by
        gcongr
        exact eNorm_integral_le_one_add hp hM

end Moments

section Covariance

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {m : Type*} [Fintype m] [DecidableEq m]
  {c : 𝒳 → EuclideanSpace ℝ m}



theorem integral_inner_sq_eq_inner_toEuclideanCLM (hc : MemLp c 2 ν) (w : EuclideanSpace ℝ m) :
    ∫ y, ⟪w, c y⟫ ^ 2 ∂ν =
      ⟪w, toEuclideanCLM (n := m) (𝕜 := ℝ) (Matrix.of fun i j => ∫ y, c y i * c y j ∂ν) w⟫ := by
  have hci (i : m) : MemLp (fun y => c y i) 2 ν :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ m →L[ℝ] ℝ).comp_memLp' hc
  have hint (i j : m) : Integrable (fun y => c y i * c y j) ν := (hci i).integrable_mul (hci j)
  have h1 (y : 𝒳) : ⟪w, c y⟫ ^ 2 = ∑ i, ∑ j, w i * w j * (c y i * c y j) := by
    rw [PiLp.inner_apply, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _,
    inner_toEuclideanCLM, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _, mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, Matrix.of_apply]
  ring

end Covariance

section Fields

variable {m : Type*} [Fintype m] {𝒳 : Type*} [MeasurableSpace 𝒳]
  {κ : Kernel (EuclideanSpace ℝ m) 𝒳} {H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m}

 
noncomputable def meanField (κ : Kernel (EuclideanSpace ℝ m) 𝒳)
    (H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  ∫ y, H (x, y) ∂κ x

 
noncomputable def centred (κ : Kernel (EuclideanSpace ℝ m) 𝒳)
    (H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m) (p : EuclideanSpace ℝ m × 𝒳) :
    EuclideanSpace ℝ m :=
  H p - meanField κ H p.1



noncomputable def covField (κ : Kernel (EuclideanSpace ℝ m) 𝒳)
    (H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m) (x : EuclideanSpace ℝ m) : Matrix m m ℝ :=
  Matrix.of fun i j => ∫ y, centred κ H (x, y) i * centred κ H (x, y) j ∂κ x

 
theorem measurable_meanField [IsSFiniteKernel κ] (hH : Measurable H) :
    Measurable (meanField κ H) :=
  hH.stronglyMeasurable.integral_kernel_prod_right'.measurable

 
theorem measurable_centred [IsSFiniteKernel κ] (hH : Measurable H) : Measurable (centred κ H) :=
  hH.sub ((measurable_meanField hH).comp measurable_fst)

variable [IsMarkovKernel κ] {τ : ℝ} {M : ℝ≥0} {x : EuclideanSpace ℝ m}

 
theorem memLp_two_of_moment (hH : Measurable H) (hτ : 0 < τ)
    (hx : ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) : MemLp (fun y => H (x, y)) 2 (κ x) :=
  memLp_two_of_lintegral_rpow_le (hH.comp measurable_prodMk_left).aestronglyMeasurable
    (by linarith) hx

 
theorem integral_centred_eq_zero (hH : Measurable H) (hτ : 0 < τ)
    (hx : ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) : ∫ y, centred κ H (x, y) ∂κ x = 0 := by
  have h1 : (fun y => centred κ H (x, y)) = fun y => H (x, y) - meanField κ H x := rfl
  rw [h1, integral_sub ((memLp_two_of_moment hH hτ hx).integrable one_le_two)
    (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_self _



theorem memLp_two_centred (hH : Measurable H) (hτ : 0 < τ)
    (hx : ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) :
    MemLp (fun y => centred κ H (x, y)) 2 (κ x) := by
  have h1 : (fun y => centred κ H (x, y)) = fun y => H (x, y) - meanField κ H x := rfl
  rw [h1]
  exact (memLp_two_of_moment hH hτ hx).sub (memLp_const _)

 
theorem lintegral_eNorm_centred_rpow_le (hτ : 0 < τ)
    (hx : ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) :
    ∫⁻ y, ‖centred κ H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤
      2 ^ (2 + τ - 1) * (M + (1 + M) ^ (2 + τ)) :=
  lintegral_eNorm_sub_integral_rpow_le (f := fun y => H (x, y)) (by linarith) hx

 
theorem centredBound_ne_top (τ : ℝ) (hτ : 0 < τ) (M : ℝ≥0) :
    (2 : ℝ≥0∞) ^ (2 + τ - 1) * (M + (1 + M) ^ (2 + τ)) ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)⟩)

variable [DecidableEq m]



theorem integral_inner_centred_sq (hH : Measurable H) (hτ : 0 < τ)
    (hx : ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) (w : EuclideanSpace ℝ m) :
    ∫ y, ⟪w, centred κ H (x, y)⟫ ^ 2 ∂κ x =
      ⟪w, toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H x) w⟫ :=
  integral_inner_sq_eq_inner_toEuclideanCLM (memLp_two_centred hH hτ hx) w

end Fields

section Recursion

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] {𝒳 : Type*}
  [MeasurableSpace 𝒳] {κ : Kernel (EuclideanSpace ℝ m) 𝒳}
  {H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m} {μ : Measure Ω} {γ : ℕ → ℝ}
  {θ : ℕ → Ω → EuclideanSpace ℝ m} {X : ℕ → Ω → 𝒳} {N : Set (EuclideanSpace ℝ m)}
  {ϑ : EuclideanSpace ℝ m} {τ : ℝ} {M : ℝ≥0}

 
noncomputable def nearNoise (κ : Kernel (EuclideanSpace ℝ m) 𝒳)
    (H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m) (N : Set (EuclideanSpace ℝ m))
    (θ : ℕ → Ω → EuclideanSpace ℝ m) (X : ℕ → Ω → 𝒳) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ m :=
  (Prod.fst ⁻¹' N).indicator (centred κ H) (θ (k - 1) ω, X (k - 1) ω)

 
noncomputable def farNoise (κ : Kernel (EuclideanSpace ℝ m) 𝒳)
    (H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m) (N : Set (EuclideanSpace ℝ m))
    (θ : ℕ → Ω → EuclideanSpace ℝ m) (X : ℕ → Ω → 𝒳) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ m :=
  (Prod.fst ⁻¹' N)ᶜ.indicator (centred κ H) (θ (k - 1) ω, X (k - 1) ω)

 
theorem nearNoise_add_farNoise (k : ℕ) (ω : Ω) :
    nearNoise κ H N θ X k ω + farNoise κ H N θ X k ω =
      centred κ H (θ (k - 1) ω, X (k - 1) ω) :=
  Set.indicator_self_add_compl_apply _ _ _



theorem stronglyMeasurable_indicator_centred [IsSFiniteKernel κ] (hθ : ∀ n, Measurable (θ n))
    (hH : Measurable H) (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • H (θ n ω, X n ω))
    {S : Set (EuclideanSpace ℝ m)} (hS : MeasurableSet S) (n : ℕ) (hγ : γ (n + 1) ≠ 0) :
    StronglyMeasurable[Filtration.natural θ (fun n => (hθ n).stronglyMeasurable) (n + 1)]
      fun ω => (Prod.fst ⁻¹' S).indicator (centred κ H) (θ n ω, X n ω) := by
  have ha := Filtration.stronglyAdapted_natural fun n => (hθ n).stronglyMeasurable
  have h1 : StronglyMeasurable[Filtration.natural θ (fun n => (hθ n).stronglyMeasurable) (n + 1)]
      (θ n) :=
    (ha n).mono ((Filtration.natural θ fun n => (hθ n).stronglyMeasurable).mono (Nat.le_succ n))
  have h3 : StronglyMeasurable[Filtration.natural θ (fun n => (hθ n).stronglyMeasurable) (n + 1)]
      fun ω => (γ (n + 1))⁻¹ • (θ (n + 1) ω - θ n ω) - meanField κ H (θ n ω) :=
    (((ha (n + 1)).sub h1).const_smul (γ (n + 1))⁻¹).sub
      ((measurable_meanField hH).stronglyMeasurable.comp_measurable h1.measurable)
  have h5 : (fun ω => (Prod.fst ⁻¹' S).indicator (centred κ H) (θ n ω, X n ω)) =
      (θ n ⁻¹' S).indicator
        fun ω => (γ (n + 1))⁻¹ • (θ (n + 1) ω - θ n ω) - meanField κ H (θ n ω) := by
    funext ω
    by_cases hω : θ n ω ∈ S
    · rw [Set.indicator_of_mem (show (θ n ω, X n ω) ∈ Prod.fst ⁻¹' S from hω),
        Set.indicator_of_mem (show ω ∈ θ n ⁻¹' S from hω), centred, hrec n ω,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ, one_smul]
    · rw [Set.indicator_of_notMem (show (θ n ω, X n ω) ∉ Prod.fst ⁻¹' S from hω),
        Set.indicator_of_notMem (show ω ∉ θ n ⁻¹' S from hω)]
  rw [h5]
  exact h3.indicator (h1.measurable hS)

variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]

 
theorem exists_lintegral_eNorm_nearNoise_rpow_le (hθ : ∀ n, Measurable (θ n))
    (hH : Measurable H)
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hN : MeasurableSet N) (hτ : 0 < τ)
    (hmom : ∀ x ∈ N, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ ω, ‖nearNoise κ H N θ X (n + 1) ω‖ₑ ^ (2 + τ) ∂μ ≤ C := by
  have hC := centredBound_ne_top τ hτ M
  refine ⟨((2 : ℝ≥0∞) ^ (2 + τ - 1) * (M + (1 + M) ^ (2 + τ))).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  have hF : Measurable fun p : EuclideanSpace ℝ m × 𝒳 =>
      ‖(Prod.fst ⁻¹' N).indicator (centred κ H) p‖ₑ ^ (2 + τ) :=
    (measurable_eNorm.comp ((measurable_centred hH).indicator (measurable_fst hN))).pow_const _
  have hc : HasCondDistrib (X n) (θ n) κ μ := (hlaw n).comp_right
  have h1 := lintegral_comp_of_hasCondDistrib hc (hθ n) hF
  have h2 : ∫⁻ ω, ‖nearNoise κ H N θ X (n + 1) ω‖ₑ ^ (2 + τ) ∂μ =
      ∫⁻ ω, ‖(Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, X n ω)‖ₑ ^ (2 + τ) ∂μ := rfl
  rw [h2, h1]
  calc ∫⁻ ω, ∫⁻ y, ‖(Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y)‖ₑ ^ (2 + τ)
        ∂κ (θ n ω) ∂μ
      ≤ ∫⁻ _, 2 ^ (2 + τ - 1) * (M + (1 + M) ^ (2 + τ)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : θ n ω ∈ N
        · have e1 (y : 𝒳) : (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) =
              centred κ H (θ n ω, y) :=
            Set.indicator_of_mem (show (θ n ω, y) ∈ Prod.fst ⁻¹' N from hω) _
          simp only [e1]
          exact lintegral_eNorm_centred_rpow_le hτ (hmom _ hω)
        · have e2 (y : 𝒳) : (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) = 0 :=
            Set.indicator_of_notMem (show (θ n ω, y) ∉ Prod.fst ⁻¹' N from hω) _
          simp only [e2, eNorm_zero, ENNReal.zero_rpow_of_pos (show 0 < 2 + τ by linarith),
            lintegral_zero]
          exact zero_le
    _ = 2 ^ (2 + τ - 1) * (M + (1 + M) ^ (2 + τ)) := by
        rw [lintegral_const, measure_univ, mul_one]

omit [IsProbabilityMeasure μ] in
 
theorem aestronglyMeasurable_nearNoise (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hN : MeasurableSet N) (n : ℕ) : AEStronglyMeasurable (nearNoise κ H N θ X (n + 1)) μ :=
  (((measurable_centred hH).indicator (measurable_fst hN)).comp_aemeasurable
    ((hθ n).aemeasurable.prodMk (hlaw n).aemeasurable_snd)).aestronglyMeasurable

 
theorem memLp_two_nearNoise (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hN : MeasurableSet N) (hτ : 0 < τ)
    (hmom : ∀ x ∈ N, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) (n : ℕ) :
    MemLp (nearNoise κ H N θ X (n + 1)) 2 μ := by
  obtain ⟨C, hC⟩ := exists_lintegral_eNorm_nearNoise_rpow_le hθ hH hlaw hN hτ hmom
  exact memLp_two_of_lintegral_rpow_le (aestronglyMeasurable_nearNoise hθ hH hlaw hN n)
    (by linarith) (hC n)

 
theorem condExp_nearNoise (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hN : MeasurableSet N) (hτ : 0 < τ)
    (hmom : ∀ x ∈ N, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) (n : ℕ) :
    μ[nearNoise κ H N θ X (n + 1) |
      Filtration.natural θ (fun n => (hθ n).stronglyMeasurable) n] =ᵐ[μ] 0 := by
  have hg : StronglyMeasurable ((Prod.fst ⁻¹' N).indicator (centred κ H)) :=
    ((measurable_centred hH).indicator (measurable_fst hN)).stronglyMeasurable
  have h0 : nearNoise κ H N θ X (n + 1) =
      fun ω => (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, X n ω) := rfl
  have hint := (memLp_two_nearNoise hθ hH hlaw hN hτ hmom n).integrable one_le_two
  rw [h0] at hint ⊢
  refine (condExp_natural_comp_of_hasCondDistrib (fun n => (hθ n).stronglyMeasurable) hlaw hg n
    hint).trans (ae_of_all _ fun ω => ?_)
  show ∫ y, (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) ∂κ (θ n ω) = 0
  by_cases hω : θ n ω ∈ N
  · have e1 (y : 𝒳) : (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) =
        centred κ H (θ n ω, y) :=
      Set.indicator_of_mem (show (θ n ω, y) ∈ Prod.fst ⁻¹' N from hω) _
    simp only [e1]
    exact integral_centred_eq_zero hH hτ (hmom _ hω)
  · have e2 (y : 𝒳) : (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) = 0 :=
      Set.indicator_of_notMem (show (θ n ω, y) ∉ Prod.fst ⁻¹' N from hω) _
    simp only [e2, integral_zero]

variable [DecidableEq m]



theorem condExp_inner_nearNoise_sq (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hN : MeasurableSet N) (hτ : 0 < τ)
    (hmom : ∀ x ∈ N, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) (n : ℕ) (w : EuclideanSpace ℝ m) :
    μ[fun ω => ⟪w, nearNoise κ H N θ X (n + 1) ω⟫ ^ 2 |
      Filtration.natural θ (fun n => (hθ n).stronglyMeasurable) n] =ᵐ[μ]
        fun ω => ⟪w, N.indicator
          (fun x => toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H x)) (θ n ω) w⟫ := by
  have hg : StronglyMeasurable fun p : EuclideanSpace ℝ m × 𝒳 =>
      ⟪w, (Prod.fst ⁻¹' N).indicator (centred κ H) p⟫ ^ 2 :=
    ((measurable_const.inner ((measurable_centred hH).indicator
      (measurable_fst hN))).pow_const 2).stronglyMeasurable
  have h0 : (fun ω => ⟪w, nearNoise κ H N θ X (n + 1) ω⟫ ^ 2) =
      fun ω => ⟪w, (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, X n ω)⟫ ^ 2 := rfl
  have hint := ((memLp_two_nearNoise hθ hH hlaw hN hτ hmom n).const_inner w).integrable_sq
  rw [h0] at hint ⊢
  refine (condExp_natural_comp_of_hasCondDistrib (fun n => (hθ n).stronglyMeasurable) hlaw hg n
    hint).trans (ae_of_all _ fun ω => ?_)
  show ∫ y, ⟪w, (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y)⟫ ^ 2 ∂κ (θ n ω) = _
  by_cases hω : θ n ω ∈ N
  · have e1 (y : 𝒳) : (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) =
        centred κ H (θ n ω, y) :=
      Set.indicator_of_mem (show (θ n ω, y) ∈ Prod.fst ⁻¹' N from hω) _
    simp only [e1]
    rw [Set.indicator_of_mem hω]
    exact integral_inner_centred_sq hH hτ (hmom _ hω) w
  · have e2 (y : 𝒳) : (Prod.fst ⁻¹' N).indicator (centred κ H) (θ n ω, y) = 0 :=
      Set.indicator_of_notMem (show (θ n ω, y) ∉ Prod.fst ⁻¹' N from hω) _
    simp only [e2]
    rw [Set.indicator_of_notMem hω]
    show ∫ _, ⟪w, (0 : EuclideanSpace ℝ m)⟫ ^ 2 ∂κ (θ n ω) = ⟪w, (0 : EuclideanSpace ℝ m)⟫
    simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]

end Recursion

section Conditions

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]
  {𝒳 : Type*} [MeasurableSpace 𝒳] {κ : Kernel (EuclideanSpace ℝ m) 𝒳} [IsMarkovKernel κ]
  {H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ m} {X : ℕ → Ω → 𝒳}
  {N : Set (EuclideanSpace ℝ m)} {ϑ : EuclideanSpace ℝ m} {J : Matrix m m ℝ} {L τ : ℝ}
  {M : ℝ≥0}

 
noncomputable def covShift (κ : Kernel (EuclideanSpace ℝ m) 𝒳)
    (H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m) (N : Set (EuclideanSpace ℝ m))
    (θ : ℕ → Ω → EuclideanSpace ℝ m) (ϑ : EuclideanSpace ℝ m) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  N.indicator (fun x => toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H x)) (θ k ω) -
    toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H ϑ)










theorem weakFortConditions_kernelRecursion
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • H (θ n ω, X n ω))
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hγ : ∀ n, γ (n + 1) ≠ 0) (hN : MeasurableSet N) (hNϑ : N ∈ 𝓝 ϑ) (hτ : 0 < τ)
    (hmom : ∀ x ∈ N, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M) (h0 : meanField κ H ϑ = 0)
    (hJ : HasFDerivAt (meanField κ H) (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ)
    (hL : 0 < L ∧ IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L))
    (hR : ContinuousAt (covField κ H) ϑ) (hpos : (covField κ H ϑ).PosDef) :
    WeakFortConditions μ (Filtration.natural θ fun n => (hθ n).stronglyMeasurable) γ θ
      (nearNoise κ H N θ X) (farNoise κ H N θ X) (fun _ _ => 0) (meanField κ H) ϑ J
      (covField κ H ϑ) (covShift κ H N θ ϑ) (fun _ _ => 0) (fun _ _ => Set.univ)
      (fun _ => Set.univ) L where
  recursion := fun n ω => by
    show θ (n + 1) ω = θ n ω + γ (n + 1) • meanField κ H (θ n ω) +
      γ (n + 1) • nearNoise κ H N θ X (n + 1) ω + γ (n + 1) • (farNoise κ H N θ X (n + 1) ω + 0)
    rw [add_zero, add_assoc, add_assoc, ← smul_add, ← smul_add, nearNoise_add_farNoise]
    show θ (n + 1) ω = θ n ω +
      γ (n + 1) • (meanField κ H (θ n ω) + (H (θ n ω, X n ω) - meanField κ H (θ n ω)))
    rw [add_sub_cancel]
    exact hrec n ω
  initial := by
    exact (Filtration.stronglyAdapted_natural fun n => (hθ n).stronglyMeasurable) 0
  root := h0
  measurable_field := by exact measurable_meanField hH
  gradient := hJ
  hurwitz := hL
  adapted_increment := fun n => by
    exact stronglyMeasurable_indicator_centred hθ hH hrec hN n (hγ n)
  memLp_increment := fun n => by exact memLp_two_nearNoise hθ hH hlaw hN hτ hmom n
  increment := fun n => by exact condExp_nearNoise hθ hH hlaw hN hτ hmom n
  measurable_events := fun _ _ => by exact MeasurableSet.univ
  moment := fun _ => by
    obtain ⟨C, hC⟩ := exists_lintegral_eNorm_nearNoise_rpow_le hθ hH hlaw hN hτ hmom
    refine ⟨τ, hτ, C, fun k => ?_⟩
    rw [Measure.restrict_univ]
    exact hC k
  tendsto_events := fun _ => by
    exact ae_of_all _ fun ω _ => Eventually.of_forall fun k => Iff.rfl
  tendsto_prob := by
    simp only [measure_univ]
    exact tendsto_const_nhds
  covariance := fun k w => by
    refine (condExp_inner_nearNoise_sq hθ hH hlaw hN hτ hmom k w).trans
      (ae_of_all _ fun ω => ?_)
    show _ = ⟪w, (toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H ϑ) +
      covShift κ H N θ ϑ k ω + 0) w⟫
    rw [add_zero, covShift, add_sub_cancel]
  posDef := hpos
  tendsto_D₁ := by
    refine ae_of_all _ fun ω hω => ?_
    have h1 : ∀ᶠ k in atTop, θ k ω ∈ N := hω hNϑ
    have hc : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
      (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    have h2 : Tendsto (fun k => toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H (θ k ω)) -
        toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H ϑ)) atTop (𝓝 0) := by
      have h3 := ((hc.tendsto _).comp (hR.tendsto.comp hω)).sub_const
        (toEuclideanCLM (n := m) (𝕜 := ℝ) (covField κ H ϑ))
      rwa [sub_self] at h3
    refine h2.congr' ?_
    filter_upwards [h1] with k hk
    rw [covShift, Set.indicator_of_mem hk]
  measurable_D₂ := fun _ => by exact aestronglyMeasurable_const
  tendsto_D₂ := fun i => by
    refine Tendsto.congr (f₁ := fun _ => (0 : ℝ≥0∞)) (fun n => ?_) tendsto_const_nhds
    rw [sum_const_zero, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero, lintegral_zero, mul_zero]
  adapted_remainder := fun n => by
    simp only [add_zero]
    exact stronglyMeasurable_indicator_centred hθ hH hrec hN.compl n (hγ n)
  measurable_remainder₂ := fun _ => by exact aestronglyMeasurable_const
  remainder₁ := fun i => by
    have hx (n : ℕ) : AEStronglyMeasurable
        (fun ω => (√(γ (n + 1)))⁻¹ • farNoise κ H N θ X (n + 1) ω) μ :=
      (((stronglyMeasurable_indicator_centred hθ hH hrec hN.compl n (hγ n)).mono
        ((Filtration.natural θ fun n => (hθ n).stronglyMeasurable).le _)).const_smul
          (√(γ (n + 1)))⁻¹).aestronglyMeasurable
    have hW (n : ℕ) : Integrable (fun _ : Ω => (2 : ℝ)⁻¹ ^ n) μ := integrable_const _
    have hW0 : Tendsto (fun n : ℕ => ∫ _ : Ω, |(2 : ℝ)⁻¹ ^ n| ∂μ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine h1.congr fun n => ?_
      rw [integral_const, probReal_univ, one_smul, abs_of_nonneg (by positivity)]
    refine exists_bounded_smul_of_norm_le hx hW hW0 (.of_forall fun ω hω => ?_)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (show ∀ᶠ k in atTop, θ k ω ∈ N from hω.1 hNϑ)
    refine ⟨∑ k ∈ range K, ‖(√(γ (k + 1)))⁻¹ • farNoise κ H N θ X (k + 1) ω‖ * 2 ^ k,
      fun n => ?_⟩
    rw [abs_of_nonneg (by positivity)]
    rcases lt_or_ge n K with hn | hn
    · have h1 : ‖(√(γ (n + 1)))⁻¹ • farNoise κ H N θ X (n + 1) ω‖ * 2 ^ n ≤
          ∑ k ∈ range K, ‖(√(γ (k + 1)))⁻¹ • farNoise κ H N θ X (k + 1) ω‖ * 2 ^ k :=
        single_le_sum
          (f := fun k => ‖(√(γ (k + 1)))⁻¹ • farNoise κ H N θ X (k + 1) ω‖ * 2 ^ k)
          (fun k _ => by positivity) (mem_range.2 hn)
      calc ‖(√(γ (n + 1)))⁻¹ • farNoise κ H N θ X (n + 1) ω‖
          = ‖(√(γ (n + 1)))⁻¹ • farNoise κ H N θ X (n + 1) ω‖ * 2 ^ n * (2 : ℝ)⁻¹ ^ n := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
        _ ≤ (∑ k ∈ range K, ‖(√(γ (k + 1)))⁻¹ • farNoise κ H N θ X (k + 1) ω‖ * 2 ^ k) *
            (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
    · have h2 : (θ n ω, X n ω) ∉ (Prod.fst ⁻¹' N : Set (EuclideanSpace ℝ m × 𝒳))ᶜ :=
        fun h => h (hK n hn)
      have h1 : farNoise κ H N θ X (n + 1) ω = 0 := Set.indicator_of_notMem h2 _
      rw [h1, smul_zero, norm_zero]
      positivity
  remainder₂ := fun i => by
    refine ⟨fun _ _ => 1, fun _ _ => 0, .of_forall fun ω => ⟨1, fun n => by rw [abs_one]⟩,
      fun n => integrable_zero _ _ _, ?_, .of_forall fun ω _ n => ?_⟩
    · simp only [norm_zero, integral_zero]
      exact tendsto_const_nhds
    · rw [sum_const_zero, smul_zero, smul_zero]

end Conditions

end CovarianceLoss.ExternalLimit
