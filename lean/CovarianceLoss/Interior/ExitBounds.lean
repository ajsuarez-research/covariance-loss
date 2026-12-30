import CovarianceLoss.Interior.Centering
import CovarianceLoss.Interior.StoppedLikelihood
import CovarianceLoss.SpectralCollapse.MaximalNorm
import CovarianceLoss.SpectralCollapse.WindowRecursion





















namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Tools

 
theorem le_mul_exp_of_le_add_sum {u c : ℕ → ℝ} {A : ℝ} {K : ℕ} (hA : 0 ≤ A) (hc : ∀ j, 0 ≤ c j)
    (h : ∀ k ≤ K, u k ≤ A + ∑ j ∈ range k, c j * u j) :
    ∀ k ≤ K, u k ≤ A * Real.exp (∑ j ∈ range k, c j) := by
  have h1 : ∀ k ≤ K, A + ∑ j ∈ range k, c j * u j ≤ A * Real.exp (∑ j ∈ range k, c j) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := ih (Nat.le_of_succ_le hk)
      have h3 := mul_le_mul_of_nonneg_left ((h k (Nat.le_of_succ_le hk)).trans h2) (hc k)
      have h4 : 0 ≤ A * Real.exp (∑ j ∈ range k, c j) := by positivity
      have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c k)) h4
      rw [sum_range_succ, sum_range_succ, Real.exp_add]
      linarith
  exact fun k hk => (h k hk).trans (h1 k hk)

 
theorem sum_range_gain_sq_le {a : ℝ} {n : ℕ} (ha : 0 < a + n) (K : ℕ) :
    ∑ j ∈ range K, ((a + (n + j : ℕ) + 1)⁻¹ : ℝ) ^ 2 ≤ (a + n)⁻¹ := by
  have h := SpectralCollapse.sum_gain_sq_le ha (Nat.le_add_right n K)
  rwa [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h

 
theorem sum_range_gain_le {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ j ∈ range k, ((a + (n + j : ℕ) + 1)⁻¹ : ℝ) ≤ k / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ j ∈ range k, ((a + (n + j : ℕ) + 1)⁻¹ : ℝ) ≤ (n : ℝ)⁻¹ := fun j _ => by
    refine inv_anti₀ hn' ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul, div_eq_mul_inv]

 
theorem lintegral_iSup_sq_le_of_moment {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ} (h : BoundedMartingale μ ℱ S b) {C : ℝ}
    (hC : ∀ k, ∫ ω, ‖S k ω‖ ^ 2 ∂μ ≤ C) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (‖S k ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (4 * C) := by
  exact h.lintegral_iSup_norm_sq_le_of_moment_le hC

end Tools

section Error

variable {E : Type u} [MeasurableSpace E] [Fintype E] {a : ℝ} (R : HarmonicRule E a)

 
noncomputable def forecastError (P : Measure E) (m : ℕ) (z : Fin m → E) : EuclideanSpace ℝ E :=
  R.stateVec m z - massVec P

 
noncomputable def transposeAct (m : ℕ) (z : Fin m → E) (v : EuclideanSpace ℝ E) :
    EuclideanSpace ℝ E :=
  ∑ y, v y • R.kernelRow m z y

theorem transposeAct_apply (m : ℕ) (z : Fin m → E) (v : EuclideanSpace ℝ E) (j : E) :
    transposeAct R m z v j = ∑ i, v i * R.kernelMatrix m z i j := by
  rw [transposeAct, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem transposeAct_sub (m : ℕ) (z : Fin m → E) (v w : EuclideanSpace ℝ E) :
    transposeAct R m z (v - w) = transposeAct R m z v - transposeAct R m z w := by
  simp only [transposeAct, PiLp.sub_apply, sub_smul, sum_sub_distrib]

 
noncomputable def externalNoise (P : Measure E) (m : ℕ) (z : Fin m → E) (y : E) :
    EuclideanSpace ℝ E :=
  R.kernelRow m z y - transposeAct R m z (massVec P)

variable [MeasurableSingletonClass E]

 
theorem transposeAct_stateVec (m : ℕ) (z : Fin m → E) :
    transposeAct R m z (R.stateVec m z) = R.stateVec m z := by
  ext j
  rw [transposeAct_apply, R.sum_stateVec_mul_kernelMatrix]

 
theorem norm_transposeAct_le (m : ℕ) (z : Fin m → E) (v : EuclideanSpace ℝ E) :
    ‖transposeAct R m z v‖ ≤ √(Fintype.card E) * ‖v‖ := by
  have h1 : ‖transposeAct R m z v‖ ≤ ∑ y, |v y| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (R.norm_kernelRow_le_one m z y)
  refine h1.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact sq_sum_abs_le v

variable (P : Measure E) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in


theorem forecastError_snoc (ha : 0 ≤ a) (m : ℕ) (z : Fin m → E) (y : E) :
    forecastError R P (m + 1) (Fin.snoc (α := fun _ => E) z y) =
      forecastError R P m z - (a + m + 1)⁻¹ • transposeAct R m z (forecastError R P m z) +
        (a + m + 1)⁻¹ • externalNoise R P m z y := by
  rw [forecastError, R.stateVec_snoc ha, forecastError, transposeAct_sub, transposeAct_stateVec,
    externalNoise]
  simp only [smul_sub]
  abel

theorem integral_kernelRow_external (m : ℕ) (z : Fin m → E) :
    ∫ y, R.kernelRow m z y ∂P = transposeAct R m z (massVec P) :=
  integral_eq_sum_massVec P _

 
theorem integral_externalNoise (m : ℕ) (z : Fin m → E) : ∫ y, externalNoise R P m z y ∂P = 0 := by
  simp only [externalNoise]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_kernelRow_external,
    integral_const, probReal_univ, one_smul, sub_self]

 
theorem norm_externalNoise_le (m : ℕ) (z : Fin m → E) (y : E) :
    ‖externalNoise R P m z y‖ ≤ √2 := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := R.norm_kernelRow_le_one m z y
  have h2 : ‖transposeAct R m z (massVec P)‖ ≤ 1 := by
    rw [← integral_kernelRow_external]
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := R.kernelRow m z)
      (ae_of_all _ (R.norm_kernelRow_le_one m z))
    rwa [probReal_univ, mul_one] at h
  have h3 : 0 ≤ ⟪R.kernelRow m z y, transposeAct R m z (massVec P)⟫ := by
    rw [PiLp.inner_apply]
    refine sum_nonneg fun j _ => ?_
    have h4 : 0 ≤ transposeAct R m z (massVec P) j := by
      rw [transposeAct_apply]
      exact sum_nonneg fun i _ => mul_nonneg (massVec_nonneg _ _) measureReal_nonneg
    have h5 : 0 ≤ R.kernelRow m z y j := massVec_nonneg _ _
    simpa using mul_nonneg h4 h5
  rw [externalNoise, norm_sub_sq_real]
  nlinarith [norm_nonneg (R.kernelRow m z y), norm_nonneg (transposeAct R m z (massVec P))]

end Error

section Continuation

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν] {n : ℕ}

omit [Fintype E] [MeasurableSingletonClass E] [Nonempty E] in
theorem stateVec_samplePrefix_succ (ha : 0 ≤ a) (m : ℕ) (ω : ℕ → E) :
    R.stateVec (m + 1) (samplePrefix (m + 1) ω) = R.stateVec m (samplePrefix m ω) +
      (a + m + 1)⁻¹ • (R.kernelRow m (samplePrefix m ω) (ω m) -
        R.stateVec m (samplePrefix m ω)) := by
  rw [samplePrefix_succ, R.stateVec_snoc ha]

 
theorem boundedMartingale_stateVec (ha : 0 ≤ a) (h : DrawsFrom ν R.opinion n) :
    BoundedMartingale ν (shiftedFiltration E n)
      (fun k ω => R.stateVec (n + k) (samplePrefix (n + k) ω) - R.stateVec n (samplePrefix n ω))
      fun _ => 2 := by
  have hstep (k : ℕ) (ω : ℕ → E) :
      (R.stateVec (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) - R.stateVec n (samplePrefix n ω)) -
        (R.stateVec (n + k) (samplePrefix (n + k) ω) - R.stateVec n (samplePrefix n ω)) =
      (a + (n + k : ℕ) + 1)⁻¹ • (R.kernelRow (n + k) (samplePrefix (n + k) ω) (ω (n + k)) -
        R.stateVec (n + k) (samplePrefix (n + k) ω)) := by
    rw [sub_sub_sub_cancel_right, ← Nat.add_assoc, stateVec_samplePrefix_succ R ha,
      add_sub_cancel_left]
  have hb (m : ℕ) (z : Fin m → E) (y : E) :
      ‖(a + m + 1)⁻¹ • (R.kernelRow m z y - R.stateVec m z)‖ ≤ 2 := by
    have hpos : (1 : ℝ) ≤ a + m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : ‖R.kernelRow m z y - R.stateVec m z‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [R.norm_kernelRow_le_one m z y, norm_massVec_le_one (R.opinion m z),
          show ‖R.stateVec m z‖ = ‖massVec (R.opinion m z)‖ from rfl])
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hpos)).trans h1
  exact {
    start := ae_of_all _ fun ω => by simp
    adapted := fun k => by
      have hm (i : ℕ) (hi : i ≤ n + k) : StronglyMeasurable[prefixFiltration E (n + k)]
          fun ω : ℕ → E => R.stateVec i (samplePrefix i ω) :=
        (StronglyMeasurable.comp_measurable (StronglyMeasurable.of_discrete (f := R.stateVec i))
          (comap_measurable (samplePrefix i))).mono ((prefixFiltration E).mono hi)
      exact (hm (n + k) le_rfl).sub (hm n (Nat.le_add_right n k))
    bound := fun k => ae_of_all _ fun ω => by
      rw [hstep]
      exact hb _ _ _
    centred := fun k => by
      simp only [hstep]
      refine (h.condExp_next (Nat.le_add_right n k)
        (g := fun p => (a + (n + k : ℕ) + 1)⁻¹ • (R.kernelRow (n + k) p.1 p.2 -
          R.stateVec (n + k) p.1)) StronglyMeasurable.of_discrete
        fun p => hb _ _ _).trans (ae_of_all _ fun ω => ?_)
      simp only
      rw [integral_smul, integral_sub Integrable.of_finite Integrable.of_finite,
        integral_kernelRow_opinion, integral_const, probReal_univ, one_smul, sub_self, smul_zero]
      rfl }

 
theorem integral_sq_stateVec_sub_le (ha : 0 ≤ a) (hn : 0 < n) (h : DrawsFrom ν R.opinion n)
    (k : ℕ) : ∫ ω, ‖R.stateVec (n + k) (samplePrefix (n + k) ω) -
      R.stateVec n (samplePrefix n ω)‖ ^ 2 ∂ν ≤ (a + n)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM := boundedMartingale_stateVec R ha h
  refine le_trans ?_ (sum_range_gain_sq_le (a := a) (by positivity) k)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hM.second_moment_succ k, sum_range_succ]
    refine add_le_add ih ?_
    have h1 (ω : ℕ → E) :
        ‖(R.stateVec (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) -
          R.stateVec n (samplePrefix n ω)) -
          (R.stateVec (n + k) (samplePrefix (n + k) ω) - R.stateVec n (samplePrefix n ω))‖ ^ 2 =
        ‖-((a + (n + k : ℕ) + 1)⁻¹ • R.stateVec (n + k) (samplePrefix (n + k) ω)) +
          (a + (n + k : ℕ) + 1)⁻¹ •
            R.kernelRow (n + k) (samplePrefix (n + k) ω) (ω (n + k))‖ ^ 2 := by
      rw [sub_sub_sub_cancel_right, ← Nat.add_assoc, stateVec_samplePrefix_succ R ha,
        add_sub_cancel_left, smul_sub]
      congr 2
      abel
    simp only [h1]
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : (Fin (n + k) → E) × E =>
      ‖‖-((a + (n + k : ℕ) + 1)⁻¹ • R.stateVec (n + k) p.1) +
        (a + (n + k : ℕ) + 1)⁻¹ • R.kernelRow (n + k) p.1 p.2‖ ^ 2‖).bddAbove
    have h2 := h.integral_next (Nat.le_add_right n k)
      (g := fun p => ‖-((a + (n + k : ℕ) + 1)⁻¹ • R.stateVec (n + k) p.1) +
        (a + (n + k : ℕ) + 1)⁻¹ • R.kernelRow (n + k) p.1 p.2‖ ^ 2)
      StronglyMeasurable.of_discrete (C := C) fun p => hC ⟨p, rfl⟩
    rw [h2]
    have h3 (ω : ℕ → E) : ∫ y, ‖-((a + (n + k : ℕ) + 1)⁻¹ •
        R.stateVec (n + k) (samplePrefix (n + k) ω)) + (a + (n + k : ℕ) + 1)⁻¹ •
          R.kernelRow (n + k) (samplePrefix (n + k) ω) y‖ ^ 2
            ∂(R.opinion (n + k) (samplePrefix (n + k) ω)) ≤ (a + (n + k : ℕ) + 1)⁻¹ ^ 2 := by
      refine (integral_sq_norm_add_smul_le _ _ _ fun y =>
        R.norm_kernelRow_le_one (n + k) _ y).trans (le_of_eq ?_)
      rw [integral_kernelRow_opinion, neg_add_cancel, norm_zero]
      ring
    refine (integral_mono (integrable_samplePrefix fun z => ∫ y, ‖-((a + (n + k : ℕ) + 1)⁻¹ •
      R.stateVec (n + k) z) + (a + (n + k : ℕ) + 1)⁻¹ • R.kernelRow (n + k) z y‖ ^ 2
        ∂(R.opinion (n + k) z)) (integrable_const _) h3).trans (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]

 
theorem lintegral_iSup_stateVec_sub_le (ha : 0 ≤ a) (hn : 0 < n) (h : DrawsFrom ν R.opinion n) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (‖R.stateVec (n + k) (samplePrefix (n + k) ω) -
      R.stateVec n (samplePrefix n ω)‖ ^ 2) ∂ν ≤ ENNReal.ofReal (4 / (a + n)) :=
  lintegral_iSup_sq_le_of_moment (boundedMartingale_stateVec R ha h) fun k =>
    integral_sq_stateVec_sub_le R ha hn h k



theorem real_lt_sqrt_mul_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {C r : ℝ} (hX : Integrable (fun ω => X ω ^ 2) μ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hn : 0 < n) (hr : 0 < r) (h : ∫ ω, X ω ^ 2 ∂μ ≤ C / (a + n)) :
    μ.real {ω | r < √n * X ω} ≤ C / r ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {ω | r < √n * X ω} ⊆ {ω | r ^ 2 ≤ n * X ω ^ 2} := fun ω hω => by
    have h0 : r < √n * X ω := hω
    have h1 := pow_le_pow_left₀ hr.le h0.le 2
    rwa [mul_pow, Real.sq_sqrt hn'.le] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg r)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity)
    (hX.const_mul (n : ℝ)) (r ^ 2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h hn'.le).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hC ha]



theorem exit_continuation_le (ha : 0 ≤ a) (hn : 0 < n) (h : DrawsFrom ν R.opinion n)
    (P : Measure E) {M : ℝ} (hM : 0 < M) (K : ℕ) :
    ν.real {ω | exitTime (fun m z => ‖forecastError R P m z‖) n (M / √n) ω ≤
        WithTop.some (n + K)} ≤
      ν.real {ω | M / 2 < √n * ‖forecastError R P n (samplePrefix n ω)‖} + 16 / M ^ 2 := by
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hB := boundedMartingale_stateVec R ha h
  set S : ℕ → (ℕ → E) → EuclideanSpace ℝ E := fun k ω =>
    R.stateVec (n + k) (samplePrefix (n + k) ω) - R.stateVec n (samplePrefix n ω) with hS
  set X : (ℕ → E) → ℝ := fun ω => partialSups (fun k => ‖S k ω‖) K with hX
  have h1 : ∫ ω, X ω ^ 2 ∂ν ≤ 4 / (a + n) := by
    refine (hB.integral_sq_partialSups_le K).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (integral_sq_stateVec_sub_le R ha hn h K) (by norm_num)
  have h2 := real_lt_sqrt_mul_le (hB.memLp_partialSups K).integrable_sq (by norm_num) ha hn
    (half_pos hM) h1
  have h3 : (4 : ℝ) / (M / 2) ^ 2 = 16 / M ^ 2 := by
    field_simp
    norm_num
  rw [h3] at h2
  refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl h2))
  obtain ⟨i, hni, hiK, hi⟩ := exitTime_le_iff.1 hω
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hni
  by_cases h4 : M / 2 < √n * ‖forecastError R P n (samplePrefix n ω)‖
  · exact Or.inl h4
  · refine Or.inr ?_
    have h5 : ‖forecastError R P (n + j) (samplePrefix (n + j) ω)‖ ≤
        X ω + ‖forecastError R P n (samplePrefix n ω)‖ := by
      have h6 : forecastError R P (n + j) (samplePrefix (n + j) ω) =
          S j ω + forecastError R P n (samplePrefix n ω) := by
        simp only [hS, forecastError]
        abel
      rw [h6]
      exact (norm_add_le _ _).trans (add_le_add
        (le_partialSups_of_le (fun k => ‖S k ω‖) (Nat.le_of_add_le_add_left hiK)) le_rfl)
    have h7 : M < √n * (X ω + ‖forecastError R P n (samplePrefix n ω)‖) := by
      rw [div_lt_iff₀ hn', mul_comm] at hi
      exact hi.trans_le (mul_le_mul_of_nonneg_left h5 hn'.le)
    rw [mul_add] at h7
    rw [Set.mem_ofPred_eq]
    linarith [not_lt.1 h4]

end Continuation

section External

variable {E : Type u} [MeasurableSpace E] [Fintype E] {a : ℝ} (R : HarmonicRule E a)
  (P : Measure E) {n : ℕ}

 
noncomputable def externalNoiseSum (n k : ℕ) (ω : ℕ → E) : EuclideanSpace ℝ E :=
  ∑ j ∈ range k, (a + (n + j : ℕ) + 1)⁻¹ •
    externalNoise R P (n + j) (samplePrefix (n + j) ω) (ω (n + j))

variable [MeasurableSingletonClass E]

 
theorem forecastError_eq (ha : 0 ≤ a) (n k : ℕ) (ω : ℕ → E) :
    forecastError R P (n + k) (samplePrefix (n + k) ω) =
      forecastError R P n (samplePrefix n ω) + externalNoiseSum R P n k ω -
        ∑ j ∈ range k, (a + (n + j : ℕ) + 1)⁻¹ • transposeAct R (n + j) (samplePrefix (n + j) ω)
          (forecastError R P (n + j) (samplePrefix (n + j) ω)) := by
  induction k with
  | zero => simp [externalNoiseSum]
  | succ k ih =>
    have h1 : forecastError R P (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) =
        forecastError R P (n + k + 1)
          (Fin.snoc (α := fun _ => E) (samplePrefix (n + k) ω) (ω (n + k))) := by
      rw [← samplePrefix_succ]
      rfl
    rw [h1, forecastError_snoc R P ha, externalNoiseSum, sum_range_succ, sum_range_succ]
    rw [externalNoiseSum] at ih
    nth_rewrite 1 [ih]
    abel



theorem norm_forecastError_le (ha : 0 ≤ a) (hn : 0 < n) {τ : ℝ} {K k : ℕ}
    (hK : (K : ℝ) ≤ τ * n) (hk : k ≤ K) (ω : ℕ → E) :
    ‖forecastError R P (n + k) (samplePrefix (n + k) ω)‖ ≤ Real.exp (√(Fintype.card E) * τ) *
      (‖forecastError R P n (samplePrefix n ω)‖ +
        partialSups (fun j => ‖externalNoiseSum R P n j ω‖) K) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A := ‖forecastError R P n (samplePrefix n ω)‖ +
    partialSups (fun j => ‖externalNoiseSum R P n j ω‖) K with hA
  have hA0 : 0 ≤ A := add_nonneg (norm_nonneg _) (BoundedMartingale.partialSups_nonneg K ω)
  have h1 := le_mul_exp_of_le_add_sum
    (u := fun k => ‖forecastError R P (n + k) (samplePrefix (n + k) ω)‖)
    (c := fun j => √(Fintype.card E) * (a + (n + j : ℕ) + 1)⁻¹) (K := K) hA0
    (fun j => by positivity) (fun k hk => ?_) k hk
  · refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hA0
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_range_gain_le ha hn k).trans ?_) (Real.sqrt_nonneg _)
    rw [div_le_iff₀ hn']
    exact (Nat.cast_le.2 hk).trans hK
  · rw [forecastError_eq R P ha n k ω]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
      (le_partialSups_of_le (fun j => ‖externalNoiseSum R P n j ω‖) hk))) ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have h2 : (0 : ℝ) ≤ (a + (n + j : ℕ) + 1)⁻¹ := by positivity
    rw [norm_smul, Real.norm_of_nonneg h2, mul_comm √_, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_transposeAct_le R _ _ _) h2

variable [IsProbabilityMeasure P] [Nonempty E] {ρ : Measure (ℕ → E)} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure P] [Nonempty E] in
theorem stronglyMeasurable_externalNoiseSum (n k : ℕ) :
    StronglyMeasurable[prefixFiltration E (n + k)] (externalNoiseSum R P n k) := by
  have h1 (j : ℕ) (hj : j ∈ range k) : StronglyMeasurable[prefixFiltration E (n + k)]
      fun ω : ℕ → E => (a + (n + j : ℕ) + 1)⁻¹ •
        externalNoise R P (n + j) (samplePrefix (n + j) ω) (ω (n + j)) := by
    have h2 : StronglyMeasurable fun p : (Fin (n + j) → E) × E =>
        externalNoise R P (n + j) p.1 p.2 := StronglyMeasurable.of_discrete
    have h3 : StronglyMeasurable[prefixFiltration E (n + k)] fun ω : ℕ → E =>
        externalNoise R P (n + j) (samplePrefix (n + j) ω) (ω (n + j)) :=
      StronglyMeasurable.comp_measurable
        (f := fun p : (Fin (n + j) → E) × E => externalNoise R P (n + j) p.1 p.2)
        (g := fun ω : ℕ → E => (samplePrefix (n + j) ω, ω (n + j))) h2
        (measurable_prefix_next (Nat.add_lt_add_left (mem_range.1 hj) n))
    exact h3.const_smul ((a + (n + j : ℕ) + 1)⁻¹)
  exact Finset.stronglyMeasurable_fun_sum _ h1

 
theorem boundedMartingale_externalNoiseSum (ha : 0 ≤ a)
    (h : DrawsFrom ρ (fun m => Kernel.const (Fin m → E) P) n) :
    BoundedMartingale ρ (shiftedFiltration E n) (externalNoiseSum R P n)
      fun j => (a + (n + j : ℕ) + 1)⁻¹ * √2 := by
  have hstep (k : ℕ) (ω : ℕ → E) :
      externalNoiseSum R P n (k + 1) ω - externalNoiseSum R P n k ω =
        (a + (n + k : ℕ) + 1)⁻¹ •
          externalNoise R P (n + k) (samplePrefix (n + k) ω) (ω (n + k)) := by
    rw [externalNoiseSum, sum_range_succ, externalNoiseSum, add_sub_cancel_left]
  have hb (k : ℕ) (z : Fin (n + k) → E) (y : E) :
      ‖(a + (n + k : ℕ) + 1)⁻¹ • externalNoise R P (n + k) z y‖ ≤
        (a + (n + k : ℕ) + 1)⁻¹ * √2 := by
    have h2 : (0 : ℝ) ≤ (a + (n + k : ℕ) + 1)⁻¹ := by positivity
    rw [norm_smul, Real.norm_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left (norm_externalNoise_le R P _ _ _) h2
  have hcentred (k : ℕ) : ρ[fun ω => externalNoiseSum R P n (k + 1) ω -
      externalNoiseSum R P n k ω | prefixFiltration E (n + k)] =ᵐ[ρ] 0 := by
    have h1 := h.condExp_next (Nat.le_add_right n k)
      (g := fun p => (a + (n + k : ℕ) + 1)⁻¹ • externalNoise R P (n + k) p.1 p.2)
      StronglyMeasurable.of_discrete fun p => hb k p.1 p.2
    have h2 : (fun ω => externalNoiseSum R P n (k + 1) ω - externalNoiseSum R P n k ω) =
        fun ω => (a + (n + k : ℕ) + 1)⁻¹ •
          externalNoise R P (n + k) (samplePrefix (n + k) ω) (ω (n + k)) := funext (hstep k)
    rw [h2]
    refine h1.trans (ae_of_all _ fun ω => ?_)
    have h3 : ∫ y, (a + (n + k : ℕ) + 1)⁻¹ • externalNoise R P (n + k) (samplePrefix (n + k) ω) y
        ∂P = 0 := by
      rw [integral_smul, integral_externalNoise, smul_zero]
    exact h3
  have hbound (k : ℕ) (ω : ℕ → E) : ‖externalNoiseSum R P n (k + 1) ω -
      externalNoiseSum R P n k ω‖ ≤ (a + (n + k : ℕ) + 1)⁻¹ * √2 := by
    rw [hstep]
    exact hb _ _ _
  have hstart (ω : ℕ → E) : externalNoiseSum R P n 0 ω = 0 := by
    rw [externalNoiseSum, sum_range_zero]
  exact ⟨ae_of_all _ hstart, stronglyMeasurable_externalNoiseSum R P n,
    fun k => ae_of_all _ (hbound k), hcentred⟩

 
theorem integral_sq_partialSups_externalNoiseSum_le (ha : 0 ≤ a) (hn : 0 < n)
    (h : DrawsFrom ρ (fun m => Kernel.const (Fin m → E) P) n) (K : ℕ) :
    ∫ ω, partialSups (fun j => ‖externalNoiseSum R P n j ω‖) K ^ 2 ∂ρ ≤ 8 / (a + n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB := boundedMartingale_externalNoiseSum R P ha h
  refine (hB.integral_sq_partialSups_le K).trans ?_
  have h1 : ∑ j ∈ range K, ((a + (n + j : ℕ) + 1)⁻¹ * √2) ^ 2 =
      2 * ∑ j ∈ range K, ((a + (n + j : ℕ) + 1)⁻¹ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  have h2 := (hB.second_moment_le K).trans_eq h1
  have h3 := sum_range_gain_sq_le (a := a) (n := n) (by positivity) K
  rw [div_eq_mul_inv]
  linarith



theorem exit_external_le (ha : 0 ≤ a) (hn : 0 < n)
    (h : DrawsFrom ρ (fun m => Kernel.const (Fin m → E) P) n) {M : ℝ} (hM : 0 < M) {τ : ℝ}
    {K : ℕ} (hK : (K : ℝ) ≤ τ * n) :
    ρ.real {ω | exitTime (fun m z => ‖forecastError R P m z‖) n (M / √n) ω ≤
        WithTop.some (n + K)} ≤
      ρ.real {ω | M * Real.exp (-(√(Fintype.card E) * τ)) / 2 <
        √n * ‖forecastError R P n (samplePrefix n ω)‖} +
          8 / (M * Real.exp (-(√(Fintype.card E) * τ)) / 2) ^ 2 := by
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set e := Real.exp (-(√(Fintype.card E) * τ)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h2 := real_lt_sqrt_mul_le
    ((boundedMartingale_externalNoiseSum R P ha h).memLp_partialSups K).integrable_sq
    (by norm_num) ha hn (show 0 < M * e / 2 by positivity)
    (integral_sq_partialSups_externalNoiseSum_le R P ha hn h K)
  refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl h2))
  obtain ⟨i, hni, hiK, hi⟩ := exitTime_le_iff.1 hω
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hni
  by_cases h4 : M * e / 2 < √n * ‖forecastError R P n (samplePrefix n ω)‖
  · exact Or.inl h4
  · refine Or.inr ?_
    have h5 := norm_forecastError_le R P ha hn hK (Nat.le_of_add_le_add_left hiK) ω
    set X := partialSups (fun j => ‖externalNoiseSum R P n j ω‖) K with hX
    set D := ‖forecastError R P n (samplePrefix n ω)‖ with hD
    have h6 : M * e < √n * (D + X) := by
      have h7 : M < √n * (Real.exp (√(Fintype.card E) * τ) * (D + X)) := by
        rw [div_lt_iff₀ hn', mul_comm] at hi
        exact hi.trans_le (mul_le_mul_of_nonneg_left h5 hn'.le)
      have h8 := mul_lt_mul_of_pos_right h7 he0
      have h9 : Real.exp (√(Fintype.card E) * τ) * e = 1 := by
        rw [he, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc M * e < √n * (Real.exp (√(Fintype.card E) * τ) * (D + X)) * e := h8
        _ = √n * (D + X) * (Real.exp (√(Fintype.card E) * τ) * e) := by ring
        _ = √n * (D + X) := by rw [h9, mul_one]
    rw [mul_add] at h6
    rw [Set.mem_ofPred_eq]
    linarith [not_lt.1 h4]

end External

end CovarianceLoss.Interior
