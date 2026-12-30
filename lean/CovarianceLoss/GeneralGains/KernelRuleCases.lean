import CovarianceLoss.GeneralGains.BertiPratelliRigo



















namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E}
  {α : Kernel E E} {M : Kernel (ℕ → E) E} {q w d : ℕ → ℝ} {f : E → ℝ} {a c : ℝ}

section Existence

 
theorem exists_hasCondDistrib (Q : ∀ n, Kernel (Fin n → E) E) [∀ n, IsMarkovKernel (Q n)] :
    ∃ P : Measure (ℕ → E), IsProbabilityMeasure P ∧
      ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P := by
  let F : (k : ℕ) → Kernel (History PUnit.{u + 1} E k) E := fun k =>
    (Q k).comap Prod.snd measurable_snd
  have hF (k : ℕ) : IsMarkovKernel (F k) := by unfold F; infer_instance
  exact ⟨continuation F PUnit.unit, inferInstance, fun n =>
    (continuation_draw F PUnit.unit n).comp_right⟩

 
noncomputable def mixingRule (ν : Measure E) (α : Kernel E E) (q : ℕ → ℝ) :
    ∀ n, Kernel (Fin n → E) E
  | 0 => Kernel.const _ ν
  | n + 1 =>
    { toFun := fun x => ENNReal.ofReal (q n) • mixingRule ν α q n (fun i => x i.castSucc) +
        ENNReal.ofReal (1 - q n) • α (x (Fin.last n))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        simp only [add_apply, smul_apply, smul_eq_mul]
        have h1 : Measurable fun x : Fin (n + 1) → E => fun i : Fin n => x i.castSucc :=
          Measurable.of_eval fun i => measurable_pi_apply _
        exact ((((mixingRule ν α q n).measurable_coe hs).comp h1).const_mul _).add
          (((α.measurable_coe hs).comp (measurable_pi_apply _)).const_mul _) }

theorem mixingRule_succ (ν : Measure E) (α : Kernel E E) (q : ℕ → ℝ) (n : ℕ)
    (x : Fin (n + 1) → E) : mixingRule ν α q (n + 1) x =
      ENNReal.ofReal (q n) • mixingRule ν α q n (fun i => x i.castSucc) +
        ENNReal.ofReal (1 - q n) • α (x (Fin.last n)) := by
  rw [mixingRule]
  rfl

theorem isMarkovKernel_mixingRule (ν : Measure E) [IsProbabilityMeasure ν] (α : Kernel E E)
    [IsMarkovKernel α] (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1) (n : ℕ) :
    IsMarkovKernel (mixingRule ν α q n) := by
  induction n with
  | zero =>
    rw [mixingRule]
    infer_instance
  | succ n ih =>
    refine ⟨fun x => ⟨?_⟩⟩
    rw [mixingRule_succ, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (h0 n) (sub_nonneg.2 (h1 n)),
      add_sub_cancel, ENNReal.ofReal_one]



theorem exists_isKernelRule {ν : Measure E} [IsProbabilityMeasure ν] [IsMarkovKernel α]
    (hα : IsRegularConditional ν α) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1) :
    ∃ P : Measure (ℕ → E), IsProbabilityMeasure P ∧ P.map (fun ω => ω 0) = ν ∧
      IsKernelRule P (mixingRule ν α q) α q := by
  have := isMarkovKernel_mixingRule (q := q) ν α h0 h1
  obtain ⟨P, hP, h⟩ := exists_hasCondDistrib (mixingRule ν α q)
  have h2 : P.map (fun ω => ω 0) = ν := by
    have h3 := h 0
    rw [mixingRule] at h3
    exact h3.hasLaw_of_const.map_eq
  refine ⟨P, hP, h2, h, fun n => ae_of_all _ fun ω => ?_, by rwa [h2]⟩
  rw [mixingRule_succ]
  rfl

end Existence

 
theorem isRegularConditional_id [StandardBorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    IsRegularConditional ν (Kernel.id : Kernel E E) :=
  isRegularConditional_iff.2 ⟨Measure.id_comp, ae_of_all _ fun _ => Measure.id_comp⟩

section Variance

variable [IsProbabilityMeasure P] [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel α]
  [IsMarkovKernel M] [StandardBorelSpace E]

 
theorem IsKernelRule.ae_integral_cellMean (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) (hM : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hC : ∃ C, ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂P, ∫ y, cellMean α f y ∂M ω = ∫ y, f y ∂M ω := by
  obtain ⟨C, hC⟩ := hC
  filter_upwards [ae_tendsto_forecast hM (measurable_cellMean hf) (abs_cellMean_le (K := α) hC),
    ae_tendsto_forecast hM hf hC,
    ae_all_iff.2 fun n => (h.gainRecursion h0 h1).ae_integral_rowMean hf hC n] with ω h2 h3 h4
  exact tendsto_nhds_unique h2 (h3.congr fun n => (h4 n).symm)

 
theorem IsKernelRule.ae_limitVariance_eq_variance (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) (hM : IsDirectingMeasure P Q M) (hf : Measurable f)
    (hC : ∃ C, ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂P, limitVariance α (M ω) f = Var[cellMean α f; M ω] := by
  filter_upwards [h.ae_integral_cellMean h0 h1 hM hf hC] with ω h2
  obtain ⟨C, hC⟩ := hC
  have h3 : MemLp (cellMean α f) 2 (M ω) :=
    .of_bound (measurable_cellMean hf).aestronglyMeasurable C (ae_of_all _ (abs_cellMean_le hC))
  rw [variance_eq_sub h3, h2, limitVariance]
  rfl

end Variance

 
theorem isScale_sqrt (h : GainCondition q 1 c) (h1 : ∀ n, q n ≤ 1) :
    IsScale (fun n => 1 - q n) (fun n : ℕ => √(n : ℝ)) (c ^ 2) := by
  have h2 := isScale_rpow h h1
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h4 : c ^ 2 / (2 * 1 - 1) = c ^ 2 := by norm_num
  simpa only [h3, h4, ← Real.sqrt_eq_rpow] using h2



theorem isScale_sqrt_of_le {C τ : ℝ} (h0 : ∀ n, 0 ≤ w n) (hC : ∀ n : ℕ, w n ≤ C / (n + 1))
    (hτ : Tendsto (fun n : ℕ => (n : ℝ) * ∑' k, w (n + k) ^ 2) atTop (𝓝 τ)) :
    IsScale w (fun n : ℕ => √(n : ℝ)) τ := by
  have hC0 : 0 ≤ C := by simpa using (h0 0).trans (hC 0)
  have hn (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨?_, hτ.congr fun n => by rw [Real.sq_sqrt (Nat.cast_nonneg n)], ?_⟩
  · have h2 : Summable fun n : ℕ => C ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have h3 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      push_cast at h3
      exact h3.mul_left _
    refine .of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h2
    refine (pow_le_pow_left₀ (h0 n) (hC n) 2).trans (le_of_eq ?_)
    rw [div_pow, mul_one_div]
  · have h2 : Tendsto (fun n : ℕ => C * (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using ((Real.tendsto_sqrt_atTop.comp h3).inv_tendsto_atTop).const_mul C
    refine squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (Real.iSup_nonneg fun k => h0 _))
      (fun n => ?_) h2
    have h3 : ⨆ k, w (n + k) ≤ C / (n + 1) := by
      refine ciSup_le fun k => (hC _).trans (div_le_div_of_nonneg_left hC0 (hn n) ?_)
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h4 : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h5 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (hn n)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul h4 h3 (Real.iSup_nonneg fun k => h0 _) h5.le).trans (le_of_eq ?_)
    have h6 : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (hn n).le
    generalize √((n : ℝ) + 1) = s at h5 h6 ⊢
    rw [← h6]
    field_simp

section Cases

variable [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]

omit [StandardBorelSpace E] [Nonempty E] in


theorem isKernelRule_of_isUrnLaw {p : Measure E} [IsProbabilityMeasure p] {K : Kernel E E}
    [IsMarkovKernel K] (h : IsUrnLaw p K a P) (ha : 0 < a) (hK : IsRegularConditional p K) :
    IsKernelRule P (cellOpinion p K a) K fun n => 1 - (a + n + 1)⁻¹ where
  predicts := h
  update n := ae_of_all _ fun ω => by
    rw [samplePrefix_succ, cellOpinion_snoc ha, sub_sub_cancel]
  regular := by rwa [h.map_zero ha]





theorem ae_tendsto_condExp_of_isUrnLaw {p : Measure E} [IsProbabilityMeasure p] {K : Kernel E E}
    [IsMarkovKernel K] (h : IsUrnLaw p K a P) (ha : 0 < a) (hK : IsRegularConditional p K)
    [IsMarkovKernel M] (hM : IsDirectingMeasure P (cellOpinion p K a) M) (hf : Measurable f)
    (hC : ∃ C, ∀ y, |f y| ≤ C) (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (P[fun ω => g (√(n : ℝ) * (forecast (cellOpinion p K a) f n ω - ∫ y, f y ∂M ω)) |
        prefixFiltration E n]) ω) atTop
          (𝓝 (∫ x, g x ∂gaussianReal 0 (Var[cellMean K f; M ω]).toNNReal)) := by
  have hQ := isMarkovKernel_cellOpinion (Q₀ := p) (K := K) ha
  have h1 := isKernelRule_of_isUrnLaw h ha hK
  have hn (n : ℕ) : 1 ≤ a + n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 (n : ℕ) : 0 ≤ 1 - (a + n + 1)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (hn n))
  have h3 (n : ℕ) : 1 - (a + n + 1)⁻¹ ≤ 1 :=
    sub_le_self _ (inv_nonneg.2 (zero_le_one.trans (hn n)))
  filter_upwards [h1.ae_tendsto_condExp h2 h3 (isScale_sqrt (gainCondition_harmonic a) h3) hM hf hC
    g, h1.ae_limitVariance_eq_variance h2 h3 hM hf hC] with ω h4 h5
  rwa [one_pow, one_mul, h5] at h4

variable [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel M]

 
theorem ae_tendsto_condExp_of_identity_updates_scale
    (hQ : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hw : ∀ n, ∀ᵐ ω ∂P, Q (n + 1) (samplePrefix (n + 1) ω) =
      ENNReal.ofReal (1 - w n) • Q n (samplePrefix n ω) + ENNReal.ofReal (w n) • .dirac (ω n))
    (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) (hd : IsScale w d c) (hM : IsDirectingMeasure P Q M)
    (hf : Measurable f) (hC : ∃ C, ∀ y, |f y| ≤ C) (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[fun ω => g (d n * (forecast Q f n ω - ∫ y, f y ∂M ω)) | prefixFiltration E n]) ω) atTop
        (𝓝 (∫ x, g x ∂gaussianReal 0 (c * Var[f; M ω]).toNNReal)) := by
  have h2 : IsKernelRule P Q Kernel.id fun n => 1 - w n :=
    ⟨hQ, fun n => (hw n).mono fun ω hω => by rw [hω, sub_sub_cancel, Kernel.id_apply],
      isRegularConditional_id _⟩
  have h3 (n : ℕ) : 0 ≤ 1 - w n := sub_nonneg.2 (h1 n)
  have h4 (n : ℕ) : 1 - w n ≤ 1 := sub_le_self _ (h0 n)
  have h5 : cellMean Kernel.id f = f := funext fun x => by
    rw [cellMean, Kernel.id_apply, integral_dirac' _ _ hf.stronglyMeasurable]
  filter_upwards [h2.ae_tendsto_condExp h3 h4 (by simpa only [sub_sub_cancel] using hd) hM hf hC g,
    h2.ae_limitVariance_eq_variance h3 h4 hM hf hC] with ω h6 h7
  rwa [h7, h5] at h6



theorem ae_tendsto_condExp_of_identity_updates
    (hQ : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hw : ∀ n, ∀ᵐ ω ∂P, Q (n + 1) (samplePrefix (n + 1) ω) =
      ENNReal.ofReal (1 - w n) • Q n (samplePrefix n ω) + ENNReal.ofReal (w n) • .dirac (ω n))
    (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) (hc : 0 < c)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * w n) atTop (𝓝 c)) (hM : IsDirectingMeasure P Q M)
    (hf : Measurable f) (hC : ∃ C, ∀ y, |f y| ≤ C) (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (P[fun ω => g (√(n : ℝ) * (forecast Q f n ω - ∫ y, f y ∂M ω)) | prefixFiltration E n]) ω)
        atTop (𝓝 (∫ x, g x ∂gaussianReal 0 (c ^ 2 * Var[f; M ω]).toNNReal)) := by
  have h2 : GainCondition (fun n => 1 - w n) 1 c :=
    ⟨by norm_num, hc, by simpa only [Real.rpow_one, sub_sub_cancel] using hlim⟩
  have h3 := isScale_sqrt h2 fun n => sub_le_self _ (h0 n)
  simp only [sub_sub_cancel] at h3
  exact ae_tendsto_condExp_of_identity_updates_scale hQ hw h0 h1 h3 hM hf hC g




theorem ae_tendsto_condExp_of_identity_freezes {C τ : ℝ}
    (hQ : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hw : ∀ n, ∀ᵐ ω ∂P, Q (n + 1) (samplePrefix (n + 1) ω) =
      ENNReal.ofReal (1 - w n) • Q n (samplePrefix n ω) + ENNReal.ofReal (w n) • .dirac (ω n))
    (h0 : ∀ n, 0 ≤ w n) (h1 : ∀ n, w n ≤ 1) (hwC : ∀ n : ℕ, w n ≤ C / (n + 1))
    (hτ : Tendsto (fun n : ℕ => (n : ℝ) * ∑' k, w (n + k) ^ 2) atTop (𝓝 τ))
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hC : ∃ C, ∀ y, |f y| ≤ C)
    (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (P[fun ω => g (√(n : ℝ) * (forecast Q f n ω - ∫ y, f y ∂M ω)) | prefixFiltration E n]) ω)
        atTop (𝓝 (∫ x, g x ∂gaussianReal 0 (τ * Var[f; M ω]).toNNReal)) :=
  ae_tendsto_condExp_of_identity_updates_scale hQ hw h0 h1 (isScale_sqrt_of_le h0 hwC hτ) hM hf hC g

end Cases

end CovarianceLoss.GeneralGains
