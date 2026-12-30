import CovarianceLoss.BergerCorollary.NoiseArray
















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling
open scoped Topology ENNReal RealInnerProductSpace

section InMeasure

variable {Ω I : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype I]

 
theorem tendstoInMeasure_sum_const_mul (c : I → ℝ) {X : I → ℕ → Ω → ℝ} {l : I → ℝ}
    (h : ∀ a, TendstoInMeasure μ (X a) atTop fun _ => l a) :
    TendstoInMeasure μ (fun n ω => ∑ a, c a * X a n ω) atTop fun _ => ∑ a, c a * l a := by
  simp only [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  set K := ∑ a, |c a| + 1 with hK
  have hK0 : 0 < K := by positivity
  have h1 : Tendsto (fun n => ∑ a, μ {ω | ε / K ≤ ‖X a n ω - l a‖}) atTop (𝓝 0) := by
    have := tendsto_finsetSum univ fun a _ => h a (ε / K) (div_pos hε hK0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le univ _)
  rw [Set.mem_ofPred_eq] at hω
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le, mem_univ,
    forall_true_left] at hcon
  have h2 : ‖∑ a, c a * X a n ω - ∑ a, c a * l a‖ ≤ ∑ a, |c a| * (ε / K) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (c a)]
    exact mul_le_mul_of_nonneg_left (hcon a).le (abs_nonneg _)
  rw [← sum_mul] at h2
  have h3 : (∑ a, |c a|) * (ε / K) < K * (ε / K) :=
    mul_lt_mul_of_pos_right (by linarith) (div_pos hε hK0)
  rw [mul_div_cancel₀ ε hK0.ne'] at h3
  linarith

end InMeasure

section Directions

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : J → H)
  (t : J → ℝ)

theorem sum_range_ite_lt {m n : ℕ} (h : m ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ range n, (if k < m then f k else 0) = ∑ k ∈ range m, f k := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

 
noncomputable def stepDir (n k : ℕ) : H := ∑ j, if k < ⌊(n : ℝ) * t j⌋₊ then x j else 0

 
noncomputable def polCoef (a : J × J × Bool) : ℝ := if a.2.2 then 1 / 4 else -(1 / 4)

 
noncomputable def polDir (a : J × J × Bool) : H :=
  if a.2.2 then x a.1 + x a.2.1 else x a.1 - x a.2.1

 
noncomputable def polTime (a : J × J × Bool) : ℝ := min (t a.1) (t a.2.1)

omit [Fintype J] in
theorem lt_floor_polTime (n k : ℕ) (a : J × J × Bool) :
    k < ⌊(n : ℝ) * polTime t a⌋₊ ↔
      k < ⌊(n : ℝ) * t a.1⌋₊ ∧ k < ⌊(n : ℝ) * t a.2.1⌋₊ := by
  simp only [← Nat.succ_le_iff, Nat.le_floor_iff' (Nat.succ_ne_zero k), polTime,
    mul_min_of_nonneg _ _ n.cast_nonneg, le_min_iff]

theorem inner_stepDir (v : H) (n k : ℕ) :
    ⟪v, stepDir x t n k⟫ = ∑ j, if k < ⌊(n : ℝ) * t j⌋₊ then ⟪v, x j⟫ else 0 := by
  rw [stepDir, inner_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

 
theorem inner_stepDir_sq (v : H) (n k : ℕ) :
    ⟪v, stepDir x t n k⟫ ^ 2 = ∑ a : J × J × Bool, polCoef a *
      if k < ⌊(n : ℝ) * polTime t a⌋₊ then ⟪v, polDir x a⟫ ^ 2 else 0 := by
  rw [inner_stepDir, sq, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j' _ => ?_
  rw [Fintype.sum_bool]
  simp only [lt_floor_polTime, polCoef, polDir, ite_true, Bool.false_eq_true, ite_false,
    inner_add_right, inner_sub_right]
  by_cases h1 : k < ⌊(n : ℝ) * t j⌋₊ <;> by_cases h2 : k < ⌊(n : ℝ) * t j'⌋₊ <;>
    simp only [h1, h2, ite_true, ite_false, and_true, and_false] <;> ring

omit [InnerProductSpace ℝ H] in
theorem stepDir_eq_sum_filter (n k : ℕ) :
    stepDir x t n k = ∑ j ∈ univ.filter fun j => k < ⌊(n : ℝ) * t j⌋₊, x j := by
  rw [stepDir, sum_filter]

end Directions

section Limit

variable {J H Ω' : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω'] {P : Measure Ω'} {S : H →L[ℝ] H} {W : ℝ → Ω' → H}

 
theorem inner_covariance_comm (hW : BrownianMoments P S W) (x y : H) : ⟪x, S y⟫ = ⟪y, S x⟫ := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have h2 := hW.moment 1 h1 1 h1 x y
  have h3 := hW.moment 1 h1 1 h1 y x
  rw [min_self, one_mul] at h2 h3
  rw [← h2, ← h3]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

 
theorem integral_sum_inner_sq (hW : BrownianMoments P S W) (x : J → H)
    (t : J → Set.Ioc (0 : ℝ) 1) :
    ∫ ω, (∑ j, ⟪x j, W (t j) ω⟫) ^ 2 ∂P = ∑ a : J × J × Bool, polCoef a *
      (polTime (fun j => (t j : ℝ)) a * ⟪S (polDir x a), polDir x a⟫) := by
  have hi (j j' : J) : Integrable (fun ω => ⟪x j, W (t j) ω⟫ * ⟪x j', W (t j') ω⟫) P :=
    (hW.memLp _ (t j).2 _).integrable_mul (hW.memLp _ (t j').2 _)
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hi j j',
    Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ => hi j j', Fintype.sum_prod_type]
  refine sum_congr rfl fun j' _ => ?_
  rw [hW.moment _ (t j).2 _ (t j').2, Fintype.sum_bool]
  simp only [polCoef, polDir, polTime, ite_true, Bool.false_eq_true, ite_false, map_add, map_sub,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm (x j') (S (x j)), real_inner_comm (x j) (S (x j')),
    inner_covariance_comm hW (x j') (x j)]
  ring

end Limit

section Rows

variable {Ω J H : Type*} [Fintype J] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H}
  {S : H →L[ℝ] H} {τ : ℝ} {x : J → H} {t : J → ℝ}

 
noncomputable def rowTerm (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (τ : ℝ)
    (x : J → H) (t : J → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (√n)⁻¹ * ⟪cutNoise μ ℱ V (rowLevel τ n) k ω, stepDir x t n k⟫

 
theorem sum_rowTerm_eq (ht : ∀ j, t j ≤ 1) {n : ℕ} {ω : Ω}
    (hω : ∑ i ∈ range n, condSq μ ℱ V i ω ≤ (τ + 1) * n) :
    ∑ k ∈ range n, rowTerm μ ℱ V τ x t n k ω = ∑ j, ⟪x j, partialPath V n (t j) ω⟫ := by
  have h1 (j : J) : ⌊(n : ℝ) * t j⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_right n.cast_nonneg (ht j))
  have h2 (k : ℕ) (hk : k ∈ range n) : rowTerm μ ℱ V τ x t n k ω =
      ∑ j, if k < ⌊(n : ℝ) * t j⌋₊ then (√n)⁻¹ * ⟪V (k + 1) ω, x j⟫ else 0 := by
    rw [rowTerm, cutNoise_eq_of_sum_le (mem_range.1 hk) hω, inner_stepDir, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_ite_lt (h1 j), partialPath, real_inner_smul_right, inner_sum, mul_sum]
  exact sum_congr rfl fun k _ => by rw [real_inner_comm]

theorem inner_cutNoise_sq (g : ℕ → ℝ) (k : ℕ) (ω : Ω) (z : H) :
    ⟪cutNoise μ ℱ V g k ω, z⟫ ^ 2 =
      (levelSet (condSq μ ℱ V) g k).indicator (fun ω => ⟪V (k + 1) ω, z⟫ ^ 2) ω := by
  by_cases hω : ω ∈ levelSet (condSq μ ℱ V) g k <;> simp [cutNoise, hω]

variable [IsFiniteMeasure μ]

theorem memLp_rowTerm (h : LocalDifferences μ ℱ V) (n k : ℕ) :
    MemLp (rowTerm μ ℱ V τ x t n k) 2 μ :=
  ((h.memLp_cutNoise _ k).inner_const (𝕜 := ℝ) _).const_mul _

 
theorem condExp_rowTerm_sq (h : LocalDifferences μ ℱ V) (n k : ℕ) :
    μ[fun ω => rowTerm μ ℱ V τ x t n k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω =>
      (n : ℝ)⁻¹ * ∑ a : J × J × Bool, polCoef a * if k < ⌊(n : ℝ) * polTime t a⌋₊ then
        (levelSet (condSq μ ℱ V) (rowLevel τ n) k).indicator
          (condInner μ ℱ V (polDir x a) k) ω else 0 := by
  set B := levelSet (condSq μ ℱ V) (rowLevel τ n) k with hB
  set c : J × J × Bool → ℝ := fun a =>
    polCoef a * if k < ⌊(n : ℝ) * polTime t a⌋₊ then 1 else 0 with hc
  set f : J × J × Bool → Ω → ℝ := fun a => B.indicator fun ω => ⟪V (k + 1) ω, polDir x a⟫ ^ 2
    with hf
  have hfm (a : J × J × Bool) :
      AEStronglyMeasurable (fun ω => ⟪V (k + 1) ω, polDir x a⟫ ^ 2) μ :=
    (((h.stronglyMeasurable k).inner stronglyMeasurable_const).pow 2).aestronglyMeasurable
  have hfi (a : J × J × Bool) : Integrable (f a) μ :=
    h.integrable_cut (sq_nonneg ‖polDir x a‖) (hfm a) (fun ω => sq_nonneg _)
      (fun ω => inner_sq_le _ _) _
  have e : (fun ω => rowTerm μ ℱ V τ x t n k ω ^ 2) = (n : ℝ)⁻¹ • ∑ a, c a • f a := by
    funext ω
    rw [rowTerm, mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg, inner_stepDir_sq, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hc, hf]
    simp only [inner_cutNoise_sq, ← hB]
    split_ifs <;> simp
  have h2 : ∀ᵐ ω ∂μ, ∀ a, (μ[c a • f a | ℱ k]) ω =
      c a * B.indicator (condInner μ ℱ V (polDir x a) k) ω := by
    refine ae_all_iff.2 fun a => ?_
    filter_upwards [condExp_smul (μ := μ) (c a) (f a) (ℱ k),
      h.condExp_cut (sq_nonneg ‖polDir x a‖) (hfm a) (fun ω => sq_nonneg _)
        (fun ω => inner_sq_le _ _) (rowLevel τ n)] with ω h3 h4
    rw [h3, Pi.smul_apply, smul_eq_mul, h4]
    rfl
  rw [e]
  filter_upwards [condExp_smul (μ := μ) ((n : ℝ)⁻¹) (∑ a, c a • f a) (ℱ k),
    condExp_finsetSum (μ := μ) (s := univ) (f := fun a => c a • f a)
      (fun a _ => (hfi a).smul (c a)) (ℱ k), h2] with ω h3 h4 h5
  rw [h3, Pi.smul_apply, smul_eq_mul, h4, Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [h5 a, hc]
  simp only
  split_ifs <;> simp

end Rows

end CovarianceLoss.BergerCorollary
