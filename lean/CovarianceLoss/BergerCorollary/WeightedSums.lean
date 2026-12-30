import CovarianceLoss.BergerCorollary.BrownianFunctional
import CovarianceLoss.BergerCorollary.FiniteLaws
















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling SpectralCollapse
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω H ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀} {V : ℕ → Ω → H} {S Λ : H →L[ℝ] H} {τ κ c : ℝ}



def BoundedAverages (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) : Prop :=
  ∀ᵐ ω ∂μ, ∃ c : ℝ, ∀ n : ℕ, ∑ i ∈ range n, condSq μ ℱ V i ω ≤ c * n

 
def averagesLe (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H) (c : ℝ) : Set Ω :=
  {ω | ∀ n : ℕ, ∑ i ∈ range n, condSq μ ℱ V i ω ≤ c * n}

 
def linLevel (c : ℝ) (j : ℕ) : ℝ := c * (j + 1)

omit [InnerProductSpace ℝ H] in
theorem measurableSet_averagesLe (c : ℝ) : MeasurableSet (averagesLe μ ℱ V c) := by
  have h : averagesLe μ ℱ V c = ⋂ n : ℕ, {ω | ∑ i ∈ range n, condSq μ ℱ V i ω ≤ c * n} := by
    ext ω
    simp [averagesLe]
  rw [h]
  refine MeasurableSet.iInter fun n => measurableSet_le ?_ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((stronglyMeasurable_condSq i).mono (ℱ.le i)).measurable

omit [InnerProductSpace ℝ H] in
theorem averagesLe_mono {c c' : ℝ} (h : c ≤ c') : averagesLe μ ℱ V c ⊆ averagesLe μ ℱ V c' :=
  fun _ hω n => (hω n).trans (mul_le_mul_of_nonneg_right h n.cast_nonneg)

omit [InnerProductSpace ℝ H] in
theorem cutNoise_eq_of_mem_averagesLe {ω : Ω} (hω : ω ∈ averagesLe μ ℱ V c) (k : ℕ) :
    cutNoise μ ℱ V (linLevel c) k ω = V (k + 1) ω := by
  refine cutNoise_of_mem (n := k) (fun j _ => ?_) le_rfl
  have h := hω (j + 1)
  push_cast at h
  exact h

omit [InnerProductSpace ℝ H] in
 
theorem BoundedAverages.exists_level [IsFiniteMeasure μ] (hB : BoundedAverages μ ℱ V) {ε : ℝ}
    (hε : 0 < ε) : ∃ c : ℝ, 0 ≤ c ∧ μ.real (averagesLe μ ℱ V c)ᶜ ≤ ε := by
  have h1 : Tendsto (fun m : ℕ => μ (averagesLe μ ℱ V m)ᶜ) atTop
      (𝓝 (μ (⋂ m : ℕ, (averagesLe μ ℱ V m)ᶜ))) := by
    refine tendsto_measure_iInter_atTop
      (fun m => (measurableSet_averagesLe _).compl.nullMeasurableSet) (fun i j hij => ?_)
        ⟨0, measure_ne_top _ _⟩
    exact Set.compl_subset_compl.2 (averagesLe_mono (by exact_mod_cast hij))
  have h2 : μ (⋂ m : ℕ, (averagesLe μ ℱ V m)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hB)
    rintro ⟨c, hc⟩
    obtain ⟨m, hm⟩ := exists_nat_ge c
    exact Set.mem_iInter.1 hω m (averagesLe_mono hm hc)
  rw [h2] at h1
  obtain ⟨m, hm⟩ := (h1.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨m, m.cast_nonneg, ENNReal.toReal_le_of_le_ofReal hε.le hm⟩

 
theorem LocalDifferences.sum_integral_cut_linear_le [IsProbabilityMeasure μ]
    (h : LocalDifferences μ ℱ V) (hc : 0 ≤ c) (m : ℕ) :
    ∑ k ∈ range m, ∫ ω, ‖cutNoise μ ℱ V (linLevel c) k ω‖ ^ 2 ∂μ ≤ c * m := by
  refine h.sum_integral_norm_cutNoise_sq_le (mul_nonneg hc m.cast_nonneg) fun j hj => ?_
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact_mod_cast hj



theorem LocalDifferences.integral_norm_weighted_sq_le [IsProbabilityMeasure μ] [CompleteSpace H]
    (h : LocalDifferences μ ℱ V) (hc : 0 ≤ c) (A : ℕ → H →L[ℝ] H) {B p : ℝ} (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hp1 : p < 1) {n : ℕ}
    (hA : ∀ k < n, ‖A k‖ ^ 2 ≤ B * (((k : ℝ) + 1) / n) ^ (-p)) :
    ∫ ω, ‖∑ k ∈ range n, A k (cutNoise μ ℱ V (linLevel c) k ω)‖ ^ 2 ∂μ ≤
      B * (c / (1 - p) * n) := by
  refine (integral_norm_sum_sq_le (h.memLp_cutNoise _) (h.adapted_cutNoise _)
    (h.condExp_cutNoise _) A n).trans ?_
  have h1 := sum_rpow_neg_mul_le hc hp hp1 (h.sum_integral_cut_linear_le hc) n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hB)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA k (mem_range.1 hk)) (integral_nonneg fun ω => sq_nonneg _)

 
noncomputable def weightedSum (Λ : H →L[ℝ] H) (V : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  (√n)⁻¹ • ∑ k ∈ range n, algPow Λ (((k : ℝ) + 1) / n) (V (k + 1) ω)

 
theorem sum_ite_telescope {E : Type*} [AddCommGroup E] (f : ℕ → E) {q M : ℕ} (h1 : 1 ≤ M)
    (hM : M ≤ q + 1) :
    ∑ j ∈ range q, (if M ≤ j + 1 then f (j + 2) - f (j + 1) else 0) = f (q + 1) - f M := by
  induction q with
  | zero => simp [le_antisymm hM h1]
  | succ q ih =>
    rw [sum_range_succ]
    rcases hM.eq_or_lt with rfl | h2
    · rw [ite_eq_right (by omega), add_zero, sub_self]
      exact sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.1 hj; omega)
    · rw [ih (by omega), ite_eq_left (by omega)]
      abel



theorem gridFunctional_partialPath (Λ : H →L[ℝ] H) (V : ℕ → Ω → H) (q : ℕ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) : gridFunctional Λ q (fun s => partialPath V n s ω) =
      (√n)⁻¹ • ∑ k ∈ range n, algPow Λ (gridTime q (((k : ℝ) + 1) / n)) (V (k + 1) ω) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) < q + 1 := by positivity
  set a : ℕ → H →L[ℝ] H := fun k => algPow Λ ((k : ℝ) / (q + 1)) with ha
  set M : ℕ → ℕ := fun k => ⌈((q : ℝ) + 1) * (((k : ℝ) + 1) / n)⌉₊ with hM
  have h0 : partialPath V n 1 ω = (√n)⁻¹ • ∑ k ∈ range n, V (k + 1) ω := by
    rw [partialPath, mul_one, Nat.floor_natCast]
  have h1 (j : ℕ) (hj : j < q) : partialPath V n ((j + 1 : ℕ) / (q + 1)) ω =
      (√n)⁻¹ • ∑ k ∈ range n, if M k ≤ j + 1 then V (k + 1) ω else 0 := by
    have h2 : ⌊(n : ℝ) * ((j + 1 : ℕ) / (q + 1))⌋₊ ≤ n := by
      refine Nat.floor_le_of_le (mul_le_of_le_one_right hn'.le ?_)
      rw [div_le_one hq]
      exact_mod_cast Nat.succ_le_succ hj.le
    have h3 (k : ℕ) : k < ⌊(n : ℝ) * ((j + 1 : ℕ) / (q + 1))⌋₊ ↔ M k ≤ j + 1 := by
      rw [← Nat.succ_le_iff, Nat.le_floor_iff (by positivity), hM, Nat.ceil_le]
      rw [← mul_div_assoc, le_div_iff₀ hq, ← mul_div_assoc, div_le_iff₀ hn']
      push_cast
      constructor <;> intro h <;> linarith
    rw [partialPath, ← sum_filter]
    congr 2
    ext k
    rw [mem_range, mem_filter, mem_range, ← h3]
    exact ⟨fun h => ⟨h.trans_le h2, h⟩, fun h => h.2⟩
  have h2 (k : ℕ) (hk : k < n) : 1 ≤ M k ∧ M k ≤ q + 1 := by
    refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne', ?_⟩
    refine ceil_le_succ q ?_
    rw [div_le_one hn']
    exact_mod_cast hk
  have h3 : a (q + 1) = 1 := by
    rw [ha]
    simp only
    push_cast
    rw [div_self hq.ne', algPow_one]
  rw [gridFunctional, h0]
  have h4 : ∑ j ∈ range q, (algPow Λ (((j + 1 : ℕ) + 1 : ℝ) / (q + 1)) -
      algPow Λ ((j + 1 : ℕ) / (q + 1))) (partialPath V n ((j + 1 : ℕ) / (q + 1)) ω) =
      (√n)⁻¹ • ∑ k ∈ range n, (V (k + 1) ω - a (M k) (V (k + 1) ω)) := by
    have h5 (j : ℕ) (hj : j ∈ range q) : (algPow Λ (((j + 1 : ℕ) + 1 : ℝ) / (q + 1)) -
        algPow Λ ((j + 1 : ℕ) / (q + 1))) (partialPath V n ((j + 1 : ℕ) / (q + 1)) ω) =
        (√n)⁻¹ • ∑ k ∈ range n, (if M k ≤ j + 1 then a (j + 2) - a (j + 1) else 0)
          (V (k + 1) ω) := by
      have e1 : algPow Λ (((j + 1 : ℕ) + 1 : ℝ) / (q + 1)) = a (j + 2) := by
        rw [ha]
        push_cast
        congr 2
        ring
      rw [h1 j (mem_range.1 hj), map_smul, map_sum, e1]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      by_cases h6 : M k ≤ j + 1
      · rw [ite_eq_left h6, ite_eq_left h6]
      · rw [ite_eq_right h6, ite_eq_right h6, map_zero, _root_.zero_apply]
    rw [sum_congr rfl h5, ← smul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h6, h7⟩ := h2 k (mem_range.1 hk)
    rw [← _root_.sum_apply, sum_ite_telescope a h6 h7, h3]
    rfl
  rw [h4, ← smul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sub_sub_cancel]
  rfl

 
theorem LocalDifferences.measureReal_weightedSum_sub_le [IsProbabilityMeasure μ] [CompleteSpace H]
    (h : LocalDifferences μ ℱ V) (hc : 0 ≤ c) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) (q : ℕ) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖weightedSum Λ V n ω - gridFunctional Λ q (fun s => partialPath V n s ω)‖} ≤
      μ.real (averagesLe μ ℱ V c)ᶜ +
        ((2 + ‖Λ‖) * ((q : ℝ) + 1)⁻¹ ^ κ) ^ 2 * (c / (2 * κ)) / ε ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A : ℕ → H →L[ℝ] H := fun k => algPow Λ (((k : ℝ) + 1) / n) -
    algPow Λ (gridTime q (((k : ℝ) + 1) / n)) with hAdef
  set B := ((2 + ‖Λ‖) * ((q : ℝ) + 1)⁻¹ ^ κ) ^ 2 with hB
  have hB0 : 0 ≤ B := sq_nonneg _
  have hA (k : ℕ) (hk : k < n) : ‖A k‖ ^ 2 ≤ B * (((k : ℝ) + 1) / n) ^ (-(1 - 2 * κ)) := by
    set s := ((k : ℝ) + 1) / n with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one hn']
      exact_mod_cast hk
    have ht := gridTime_mem q (s := s) ⟨hs0, hs1⟩
    have h1 := norm_algPow_sub_le_rpow (κ := κ) (by linarith [hκ.2]) hΛ
      ⟨hκ.1.le, by linarith [hκ.2]⟩ hs0 (le_gridTime q s) ht.2
    have h2 : (gridTime q s - s) ^ κ ≤ ((q : ℝ) + 1)⁻¹ ^ κ :=
      Real.rpow_le_rpow (sub_nonneg.2 (le_gridTime q s)) (gridTime_sub_le q hs0.le) hκ.1.le
    have h3 : ‖A k‖ ≤ (2 + ‖Λ‖) * (s ^ (2 * κ - 1 / 2 - κ) * ((q : ℝ) + 1)⁻¹ ^ κ) := by
      rw [hAdef]
      simp only
      rw [norm_sub_rev]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs0.le _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
    have h4 : (s ^ (2 * κ - 1 / 2 - κ)) ^ 2 = s ^ (-(1 - 2 * κ)) := by
      rw [sq, ← Real.rpow_add hs0]
      congr 1
      ring
    rw [hB, ← h4]
    ring
  set X : Ω → H := fun ω => (√n)⁻¹ • ∑ k ∈ range n, A k (cutNoise μ ℱ V (linLevel c) k ω) with hX
  have hXm : MemLp X 2 μ := (memLp_finsetSum _ fun k _ =>
    (A k).comp_memLp' (h.memLp_cutNoise (linLevel c) k)).const_smul _
  have h1 : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ B * (c / (2 * κ)) := by
    have h2 := h.integral_norm_weighted_sq_le hc A hB0 (p := 1 - 2 * κ) (by linarith [hκ.2])
      (by linarith [hκ.1]) hA
    have e (ω : Ω) : ‖X ω‖ ^ 2 =
        (n : ℝ)⁻¹ * ‖∑ k ∈ range n, A k (cutNoise μ ℱ V (linLevel c) k ω)‖ ^ 2 := by
      rw [hX]
      simp only
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt n.cast_nonneg]
    simp only [e]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hn'.le)).trans (le_of_eq ?_)
    rw [sub_sub_cancel]
    field_simp
  have hsub : {ω | ε ≤ ‖weightedSum Λ V n ω -
      gridFunctional Λ q (fun s => partialPath V n s ω)‖} ⊆
        (averagesLe μ ℱ V c)ᶜ ∪ {ω | ε ≤ ‖X ω‖} := by
    intro ω hω
    by_cases h2 : ω ∈ averagesLe μ ℱ V c
    · refine Or.inr ?_
      have e : weightedSum Λ V n ω - gridFunctional Λ q (fun s => partialPath V n s ω) = X ω := by
        rw [weightedSum, gridFunctional_partialPath Λ V q hn, ← smul_sub, ← sum_sub_distrib, hX]
        simp only
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [cutNoise_eq_of_mem_averagesLe h2]
        rfl
      rw [Set.mem_ofPred_eq, e] at hω
      exact hω
    · exact Or.inl h2
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add_right ((measureReal_norm_ge_le hXm hε).trans ?_) _
  exact div_le_div_of_nonneg_right h1 (by positivity)

section Limit

variable [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
  [IsProbabilityMeasure P] {W : ℝ → Ω' → H} [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

 
theorem NoiseArray.tendstoInDistribution_gridFunctional (h : NoiseArray μ ℱ V S τ)
    (hW : BrownianMoments P S W) (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P)
    (b : HilbertBasis ι ℝ H) (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (Λ : H →L[ℝ] H) (q : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => gridFunctional Λ q (fun s => partialPath V n s ω)) atTop
      (fun ω => gridFunctional Λ q (fun s => W s ω)) (fun _ => μ) P := by
  let G : (Fin (q + 1) → H) → H := fun u => u (Fin.last q) - ∑ j : Fin q,
    (algPow Λ (((j + 1 : ℕ) + 1 : ℝ) / (q + 1)) - algPow Λ ((j + 1 : ℕ) / (q + 1))) (u j.castSucc)
  have hGc : Continuous G := (continuous_apply _).sub (continuous_finsetSum _ fun j _ =>
    (ContinuousLinearMap.continuous _).comp (continuous_apply _))
  have e (w : ℝ → H) : G (fun j => w (gridPoint q j)) = gridFunctional Λ q w := by
    have h1 : (gridPoint q (Fin.last q) : ℝ) = 1 := by
      rw [gridPoint]
      simp only [Fin.val_last]
      exact div_self (by positivity)
    simp only [G]
    rw [h1, gridFunctional, Finset.sum_range]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have h2 : (gridPoint q j.castSucc : ℝ) = (j + 1 : ℕ) / (q + 1) := by
      rw [gridPoint]
      push_cast
      rfl
    rw [h2]
  have h1 := (h.tendstoInDistribution_path hW hG b hτ (gridPoint q)).continuous_comp hGc
  simp only [Function.comp_def] at h1
  have e1 (n : ℕ) (ω : Ω) := e fun s => partialPath V n s ω
  have e2 (ω : Ω') := e fun s => W s ω
  simp only [e1, e2] at h1
  exact h1






theorem NoiseArray.tendstoInDistribution_weightedSum (h : NoiseArray μ ℱ V S τ)
    (hB : BoundedAverages μ ℱ V) (hW : BrownianMoments P S W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) P) (b : HilbertBasis ι ℝ H)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hκ : κ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ (2 * κ - 1 / 2)) :
    TendstoInDistribution (weightedSum Λ V) atTop (bergerFunctional Λ W) (fun _ => μ) P := by
  have hm (n : ℕ) : StronglyMeasurable (weightedSum Λ V n) :=
    (Finset.stronglyMeasurable_fun_sum _ fun k _ => (ContinuousLinearMap.continuous _
      ).comp_stronglyMeasurable (h.stronglyMeasurable k)).const_smul _
  refine tendstoInDistribution_of_forall_approx (fun n => (hm n).measurable.aemeasurable)
    (stronglyMeasurable_bergerFunctional hW Λ).measurable.aemeasurable fun ε hε => ?_
  obtain ⟨c, hc, hcε⟩ := hB.exists_level (half_pos hε)
  have hu : Tendsto (fun q : ℕ => ((q : ℝ) + 1)⁻¹ ^ κ) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at h1
    have h2 := h1.rpow_const (p := κ) (Or.inr hκ.1.le)
    rwa [Real.zero_rpow hκ.1.ne'] at h2
  have h1 : Tendsto (fun q : ℕ => ((2 + ‖Λ‖) * ((q : ℝ) + 1)⁻¹ ^ κ) ^ 2 * (c / (2 * κ)) / ε ^ 2)
      atTop (𝓝 0) := by
    have h2 := (((hu.const_mul (2 + ‖Λ‖)).pow 2).mul_const (c / (2 * κ))).div_const (ε ^ 2)
    simpa using h2
  have h2 : Tendsto (fun q : ℕ => ‖Λ‖ * (√τ * ((q : ℝ) + 1)⁻¹ ^ κ / κ) / ε) atTop (𝓝 0) := by
    have h3 := (((hu.const_mul √τ).div_const κ).const_mul ‖Λ‖).div_const ε
    simpa using h3
  obtain ⟨q, hq1, hq2⟩ := ((h1.eventually_le_const (half_pos hε)).and
    (h2.eventually_le_const hε)).exists
  refine ⟨_, _, h.tendstoInDistribution_gridFunctional hW hG b hτ Λ q, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 := h.measureReal_weightedSum_sub_le hc hκ hΛ q hn hε
    linarith
  · exact (measureReal_gridFunctional_sub_le b hW hτ ⟨hκ.1, by linarith [hκ.2]⟩ hΛ q hε).trans hq2

end Limit

end CovarianceLoss.BergerCorollary
