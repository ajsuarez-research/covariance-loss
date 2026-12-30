import CovarianceLoss.BergerCorollary.Approximation
import CovarianceLoss.BergerCorollary.PathMoments
import CovarianceLoss.BergerCorollary.RowLimit
import Mathlib.Probability.CramerWold













namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling
open scoped Topology ENNReal RealInnerProductSpace

section Product

variable {Ω H J : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [Fintype J]

 
theorem measureReal_pi_norm_ge_le {X : Ω → J → H} (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖X ω‖} ≤ ∑ j, (∫ ω, ‖X ω j‖ ^ 2 ∂μ) / ε ^ 2 := by
  have h1 : {ω | ε ≤ ‖X ω‖} ⊆ ⋃ j ∈ (univ : Finset J), {ω | ε ≤ ‖X ω j‖} := by
    intro ω hω
    by_contra hcon
    simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
      not_le] at hcon
    exact absurd hω (not_le.2 ((pi_norm_lt_iff hε).2 hcon))
  refine (measureReal_mono h1 (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  exact sum_le_sum fun j _ => measureReal_norm_ge_le (hX j) hε

end Product

variable {Ω H J ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H} {S : H →L[ℝ] H} {τ : ℝ}

 
theorem integral_norm_sum_tail_le [IsFiniteMeasure μ] [CompleteSpace H]
    (h : LocalDifferences μ ℱ V) (b : ι → H) (F : Finset ι) (g : ℕ → ℝ) (m : ℕ) :
    MemLp (fun ω => ∑ k ∈ range m, (cutNoise μ ℱ V g k ω - proj b F (cutNoise μ ℱ V g k ω))) 2 μ ∧
    ∫ ω, ‖∑ k ∈ range m, (cutNoise μ ℱ V g k ω - proj b F (cutNoise μ ℱ V g k ω))‖ ^ 2 ∂μ ≤
      ∑ k ∈ range m, ∫ ω, ‖cutNoise μ ℱ V g k ω - proj b F (cutNoise μ ℱ V g k ω)‖ ^ 2 ∂μ := by
  set T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - proj b F with hT
  have e (k : ℕ) (ω : Ω) : cutNoise μ ℱ V g k ω - proj b F (cutNoise μ ℱ V g k ω) =
      T (cutNoise μ ℱ V g k ω) := rfl
  simp only [e]
  have hD (k : ℕ) : MemLp (fun ω => T (cutNoise μ ℱ V g k ω)) 2 μ :=
    T.comp_memLp' (h.memLp_cutNoise g k)
  refine ⟨memLp_finsetSum _ fun k _ => hD k, ?_⟩
  have had (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => T (cutNoise μ ℱ V g k ω) :=
    T.continuous.comp_stronglyMeasurable (h.adapted_cutNoise g k)
  have h0 (k : ℕ) : μ[fun ω => T (cutNoise μ ℱ V g k ω) | ℱ k] =ᵐ[μ] 0 := by
    have h1 := T.comp_condExp_comm (m := ℱ k) ((h.memLp_cutNoise g k).integrable one_le_two)
    refine h1.symm.trans ?_
    filter_upwards [h.condExp_cutNoise g k] with ω hω
    rw [Function.comp_apply, hω, Pi.zero_apply, map_zero]
  have h2 := integral_norm_sum_sq_le hD had h0 (fun _ => 1) m
  refine h2.trans (sum_le_sum fun k _ => ?_)
  refine mul_le_of_le_one_left (integral_nonneg fun ω => sq_nonneg _) ?_
  exact pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le

variable [IsProbabilityMeasure μ] [Fintype J] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  [IsProbabilityMeasure P] {W : ℝ → Ω' → H} [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

 
theorem NoiseArray.tendstoInDistribution_proj_path (h : NoiseArray μ ℱ V S τ)
    (hW : BrownianMoments P S W) (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P)
    (b : ι → H) (F : Finset ι) (t : J → Set.Ioc (0 : ℝ) 1) :
    TendstoInDistribution (fun (n : ℕ) ω (j : J) => proj b F (partialPath V n (t j) ω)) atTop
      (fun ω j => proj b F (W (t j) ω)) (fun _ => μ) P := by
  classical
  let ξ : (J → H) → EuclideanSpace ℝ (J × F) := fun w => WithLp.toLp 2 fun a => ⟪b a.2, w a.1⟫
  let r : EuclideanSpace ℝ (J × F) → J → H := fun c j => ∑ i : F, c (j, i) • b i
  have hξ : Continuous ξ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    exact continuous_const.inner (continuous_apply a.1)
  have hr : Continuous r := by
    refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
    exact (PiLp.continuous_apply 2 _ (j, i)).smul continuous_const
  have hrξ (w : J → H) : r (ξ w) = fun j => proj b F (w j) := by
    funext j
    rw [proj_apply, ← Finset.sum_coe_sort F fun i => ⟪b i, w j⟫ • b i]
  have hin (w : J → H) (u : EuclideanSpace ℝ (J × F)) :
      ⟪ξ w, u⟫ = ∑ j, ⟪∑ i : F, u (j, i) • b i, w j⟫ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    rfl
  have hm1 (n : ℕ) : Measurable fun ω (j : J) => partialPath V n (t j) ω :=
    .of_eval fun j =>
      (stronglyMeasurable_partialPath h.toLocalDifferences n (t j)).measurable
  have hm2 : Measurable fun ω (j : J) => W (t j) ω :=
    .of_eval fun j => (stronglyMeasurable_path hW (t j)).measurable
  have h1 : TendstoInDistribution (fun (n : ℕ) ω => ξ fun j => partialPath V n (t j) ω) atTop
      (fun ω => ξ fun j => W (t j) ω) (fun _ => μ) P := by
    refine MeasureTheory.TendstoInDistribution.of_inner (hξ.measurable.comp hm2).aemeasurable
      (fun n => (hξ.measurable.comp (hm1 n)).aemeasurable) fun u => ?_
    simp only [hin]
    exact h.tendstoInDistribution_sum_inner hW hG (fun j => ∑ i : F, u (j, i) • b i) t
  have h2 := h1.continuous_comp hr
  simp only [Function.comp_def, hrξ] at h2
  exact h2




theorem NoiseArray.tendstoInDistribution_path (h : NoiseArray μ ℱ V S τ)
    (hW : BrownianMoments P S W) (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P)
    (b : HilbertBasis ι ℝ H) (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ)
    (t : J → Set.Ioc (0 : ℝ) 1) :
    TendstoInDistribution (fun (n : ℕ) ω (j : J) => partialPath V n (t j) ω) atTop
      (fun ω j => W (t j) ω) (fun _ => μ) P := by
  have hm1 (n : ℕ) : Measurable fun ω (j : J) => partialPath V n (t j) ω :=
    .of_eval fun j =>
      (stronglyMeasurable_partialPath h.toLocalDifferences n (t j)).measurable
  have hm2 : Measurable fun ω (j : J) => W (t j) ω :=
    .of_eval fun j => (stronglyMeasurable_path hW (t j)).measurable
  refine tendstoInDistribution_of_forall_approx (fun n => (hm1 n).aemeasurable) hm2.aemeasurable
    fun ε hε => ?_
  set N : ℝ := Fintype.card J + 1 with hN
  have hN0 : 0 < N := by positivity
  set δ := ε ^ 3 / (4 * N) with hδdef
  have hδ : 0 < δ := by positivity
  have hδN : N * (2 * δ / ε ^ 2) = ε / 2 := by
    rw [hδdef]
    field_simp
    ring
  have hτ0 : 0 ≤ τ := h.trace_nonneg
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, |tailTrace S τ b F| < δ := by
    have h1 := (hτ.eventually (Metric.ball_mem_nhds τ hδ)).exists
    obtain ⟨F, hF⟩ := h1
    refine ⟨F, ?_⟩
    rw [Real.dist_eq, abs_sub_comm] at hF
    exact hF
  refine ⟨_, _, h.tendstoInDistribution_proj_path hW hG b F t, ?_, ?_⟩
  · have h1 := h.eventually_sum_tail_le b.orthonormal F hδ (g := rowLevel τ) (c := τ + 1)
      (by linarith) fun n j _ => le_rfl
    have h2 : ∀ᶠ n : ℕ in atTop,
        μ {ω | (τ + 1) * n < ∑ i ∈ range n, condSq μ ℱ V i ω} ≤ ENNReal.ofReal (ε / 2) :=
      h.tendsto_measure_cut.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hε))
    filter_upwards [h1, h2, eventually_gt_atTop 0] with n h3 h4 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set X : Ω → J → H := fun ω j => (√(n : ℝ))⁻¹ • ∑ k ∈ range ⌊(n : ℝ) * t j⌋₊,
      (cutNoise μ ℱ V (rowLevel τ n) k ω - proj b F (cutNoise μ ℱ V (rowLevel τ n) k ω)) with hX
    have hfl (j : J) : ⌊(n : ℝ) * t j⌋₊ ≤ n := by
      refine Nat.floor_le_of_le ?_
      exact mul_le_of_le_one_right hn'.le (t j).2.2
    have hXm (j : J) := integral_norm_sum_tail_le h.toLocalDifferences b F (rowLevel τ n)
      ⌊(n : ℝ) * t j⌋₊
    have hsub : {ω | ε ≤ ‖(fun j => partialPath V n (t j) ω) -
        fun j => proj b F (partialPath V n (t j) ω)‖} ⊆
        {ω | (τ + 1) * n < ∑ i ∈ range n, condSq μ ℱ V i ω} ∪ {ω | ε ≤ ‖X ω‖} := by
      intro ω hω
      by_cases h5 : (τ + 1) * n < ∑ i ∈ range n, condSq μ ℱ V i ω
      · exact Or.inl h5
      · refine Or.inr ?_
        have e : X ω = (fun j => partialPath V n (t j) ω) -
            fun j => proj b F (partialPath V n (t j) ω) := by
          funext j
          rw [hX, Pi.sub_apply, partialPath, map_smul, ← smul_sub, map_sum, ← sum_sub_distrib]
          simp only
          congr 1
          refine sum_congr rfl fun k hk => ?_
          rw [cutNoise_eq_of_sum_le ((mem_range.1 hk).trans_le (hfl j)) (not_lt.1 h5)]
        rw [Set.mem_ofPred_eq, e]
        exact hω
    have h6 : μ.real {ω | ε ≤ ‖X ω‖} ≤ ε / 2 := by
      refine (measureReal_pi_norm_ge_le (fun j => (hXm j).1.const_smul (√(n : ℝ))⁻¹) hε).trans ?_
      have h7 (j : J) : (∫ ω, ‖X ω j‖ ^ 2 ∂μ) / ε ^ 2 ≤ 2 * δ / ε ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have e (ω : Ω) : ‖X ω j‖ ^ 2 = (n : ℝ)⁻¹ * ‖∑ k ∈ range ⌊(n : ℝ) * t j⌋₊,
            (cutNoise μ ℱ V (rowLevel τ n) k ω -
              proj b F (cutNoise μ ℱ V (rowLevel τ n) k ω))‖ ^ 2 := by
          rw [hX]
          simp only
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt n.cast_nonneg]
        simp only [e]
        rw [integral_const_mul]
        have h8 := (hXm j).2.trans (sum_le_sum_of_subset_of_nonneg (range_mono (hfl j))
          fun k _ _ => integral_nonneg fun ω => sq_nonneg _)
        have h9 : max (tailTrace S τ b F) 0 ≤ δ := max_le ((le_abs_self _).trans hF.le) hδ.le
        linarith [mul_le_mul_of_nonneg_left h8 (inv_nonneg.2 hn'.le)]
      refine (sum_le_sum fun j _ => h7 j).trans ?_
      rw [sum_const, nsmul_eq_mul, ← hδN, card_univ]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hN]
      linarith
    calc μ.real {ω | ε ≤ ‖(fun j => partialPath V n (t j) ω) -
          fun j => proj b F (partialPath V n (t j) ω)‖}
        ≤ μ.real ({ω | (τ + 1) * n < ∑ i ∈ range n, condSq μ ℱ V i ω} ∪ {ω | ε ≤ ‖X ω‖}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real {ω | (τ + 1) * n < ∑ i ∈ range n, condSq μ ℱ V i ω} + μ.real {ω | ε ≤ ‖X ω‖} :=
          measureReal_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h4) h6
      _ = ε := add_halves ε
  · have hmem (j : J) : MemLp (fun ω => proj b F (W (t j) ω) - W (t j) ω) 2 P :=
      ((proj (b : ι → H) F).comp_memLp' (memLp_path b hW hτ (t j).2).1).sub
        (memLp_path b hW hτ (t j).2).1
    refine (measureReal_pi_norm_ge_le (X := fun ω => (fun j => proj b F (W (t j) ω)) -
      fun j => W (t j) ω) hmem hε).trans ?_
    have h7 (j : J) : (∫ ω, ‖((fun j => proj b F (W (t j) ω)) - fun j => W (t j) ω) j‖ ^ 2 ∂P) /
        ε ^ 2 ≤ 2 * δ / ε ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [Pi.sub_apply, norm_sub_rev (proj (b : ι → H) F _)]
      rw [integral_norm_sub_proj_path b hW hτ F (t j).2]
      have h8 : (t j : ℝ) * tailTrace S τ b F ≤ 1 * |tailTrace S τ b F| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (t j).2.1.le).trans
          (mul_le_mul_of_nonneg_right (t j).2.2 (abs_nonneg _))
      linarith
    refine (sum_le_sum fun j _ => h7 j).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    have h9 : (Fintype.card J : ℝ) * (2 * δ / ε ^ 2) ≤ N * (2 * δ / ε ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hN]; linarith) (by positivity)
    linarith

end CovarianceLoss.BergerCorollary
