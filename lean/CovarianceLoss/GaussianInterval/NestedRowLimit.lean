import CovarianceLoss.GaussianInterval.FastSubsequences
import CovarianceLoss.GaussianInterval.StableProjection














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m₀} {ψ : ℕ → ℕ → Ω → ℝ} {T : ℕ → Ω → ℝ} {U : Ω → ℝ}

omit [IsProbabilityMeasure μ] in



theorem exists_row_bound (hψ : ∀ i j, Measurable (ψ i j))
    (h : ∑' i, ((i + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, ⨆ j, ENNReal.ofReal |ψ i j ω| ∂μ ≠ ∞) :
    ∃ W : Ω → ℝ, Integrable W μ ∧ (∀ᵐ ω ∂μ, ∀ i j, |ψ i j ω| ≤ W ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun i => ⨆ j, |ψ i j ω|) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i : ℕ => (i : ℝ) * ⨆ j, |ψ i j ω|) atTop (𝓝 0) := by
  obtain ⟨W, hW, hWb, hW0⟩ := exists_dominating_of_tsum (μ := μ)
    (S := fun i ω => ⨆ j, ENNReal.ofReal |ψ i j ω|)
    (fun i => (Measurable.iSup fun j => (hψ i j).norm.ennreal_ofReal).aemeasurable) h
  have hsup (i : ℕ) (ω : Ω) : (⨆ j, ENNReal.ofReal |ψ i j ω|).toReal = ⨆ j, |ψ i j ω| := by
    rw [ENNReal.toReal_iSup fun j => ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  have hsup0 (i : ℕ) (ω : Ω) : 0 ≤ ⨆ j, |ψ i j ω| := Real.iSup_nonneg fun j => abs_nonneg _
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · filter_upwards [hWb] with ω hω i j
    refine le_trans ?_ (hω i).2
    rw [← ENNReal.toReal_ofReal (abs_nonneg (ψ i j ω))]
    exact ENNReal.toReal_mono (hω i).1 (le_iSup (fun j => ENNReal.ofReal |ψ i j ω|) j)
  · filter_upwards [hW0] with ω hω
    refine squeeze_zero (fun i => hsup0 i ω) (fun i => ?_) hω
    rw [hsup i ω]
    exact le_mul_of_one_le_left (hsup0 i ω) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))
  · filter_upwards [hW0] with ω hω
    refine squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg i) (hsup0 i ω)) (fun i => ?_) hω
    rw [hsup i ω]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (hsup0 i ω)





theorem stableLimit_nested (hψ : ∀ n j, StronglyMeasurable[𝒢 (j + 1)] (ψ n j))
    (hi : ∀ n j, Integrable (ψ n j) μ) (hc : ∀ n j, μ[ψ n j | 𝒢 j] =ᵐ[μ] 0)
    (hT : ∀ n, StronglyMeasurable[⨆ n, 𝒢 n] (T n))
    (hTl : ∀ n, TendstoInMeasure μ (fun h ω => ∑ j ∈ range h, ψ n j ω) atTop (T n))
    (hU : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω)
    (hmax : Tendsto (fun n => ∫⁻ ω, ⨆ j, ENNReal.ofReal |ψ n j ω| ∂μ) atTop (𝓝 0))
    (hsq : TendstoInMeasure μ (fun n ω => ∑' j, ENNReal.ofReal (ψ n j ω ^ 2)) atTop
      fun ω => ENNReal.ofReal (U ω)) : StableLimit μ T (normalKernel hU) := by
  have h𝒰 : (⨆ n, 𝒢 n) ≤ m₀ := iSup_le 𝒢.le
  have hψm (n j : ℕ) : Measurable (ψ n j) := ((hψ n j).mono (𝒢.le _)).measurable
  refine stableLimit_of_charFun (fun n => ((hT n).mono h𝒰).measurable) fun Z hZ D hD t => ?_
  have hZi : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable D (ae_of_all _ hD)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ks, hks, hsq₁⟩ := exists_seq_tendsto_ae_edist (hsq.comp hns)
  obtain ⟨ms, hms, hfast⟩ := exists_fast_subseq (hmax.comp (hns.comp hks.tendsto_atTop))
  refine ⟨fun i => ks (ms i), ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun i => ns (ks (ms i)) := ⟨_, rfl⟩
  obtain ⟨W, hW, hWb, hW0, hW1⟩ := exists_row_bound (μ := μ) (ψ := fun i => ψ (p i))
    (fun i j => hψm (p i) j) (by rw [hp]; exact hfast)
  have hsq₂ : ∀ᵐ ω ∂μ, Tendsto (fun i => ∑' j, ENNReal.ofReal (ψ (p i) j ω ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (U ω))) := by
    filter_upwards [hsq₁] with ω hω
    rw [hp]
    exact hω.comp hms.tendsto_atTop
  obtain ⟨U', hU'm, hUU'⟩ := exists_measurable_version (𝒰 := ⨆ n, 𝒢 n) (μ := μ) (fun i =>
    measurable_tsum_ofReal_sq fun j =>
      ((hψ (p i) j).mono (le_iSup (fun n => 𝒢 n) (j + 1))).measurable) (ae_of_all _ hU0) hsq₂
  have hA : ArrayConditions μ (fun _ => 𝒢) (fun i => ψ (p i)) (fun i => T (p i)) (fun i => i)
      (⨆ n, 𝒢 n) W U' :=
    { field_le := h𝒰
      asymptotic := asymptoticField_iSup 𝒢
      adapted := fun i j => hψ (p i) j
      integrable := fun i j => hi (p i) j
      centred := fun i j => hc (p i) j
      sum_meas := fun i => ((hT (p i)).mono h𝒰).aestronglyMeasurable
      sum_limit := fun i => hTl (p i)
      dominating := hW
      dominated := hWb
      small := hW0
      small_start := hW1
      squares := by
        filter_upwards [hsq₂, hUU'] with ω h1 h2
        rwa [← h2]
      limit_field := hU'm
      limit_nonneg := by
        filter_upwards [hUU'] with ω h1
        rw [← h1]
        exact hU0 ω }
  have h1 := tendsto_integral_smul_of_condExp (𝒢 := 𝒢) (m := fun i => i) tendsto_id
    (Y := fun i ω => Complex.exp (((t * T (p i) ω : ℝ) : ℂ) * Complex.I)) (C := 1) (fun i => ?_)
    (fun i ω => by rw [Complex.norm_exp_ofReal_mul_I]) (hA.tendsto_condExp_exp t) hZi
  · rw [hp] at h1
    simp only [Complex.real_smul] at h1
    refine h1.trans_eq (congrArg 𝓝 (integral_congr_ae ?_))
    filter_upwards [hUU'] with ω hω
    rw [charFun_normalKernel hU (hU0 ω), hω]
  · exact (Continuous.stronglyMeasurable (by fun_prop :
      Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I))).comp_measurable
        (hT (p i)).measurable

 
theorem edist_ofReal_ofReal_le (x y : ℝ) :
    edist (ENNReal.ofReal x) (ENNReal.ofReal y) ≤ edist x y := by
  have h := Real.lipschitzWith_toNNReal.edist_le_mul x y
  rwa [ENNReal.coe_one, one_mul] at h




theorem stableLimit_nested_finite {k : ℕ → ℕ} (hψ : ∀ n j, StronglyMeasurable[𝒢 (j + 1)] (ψ n j))
    (hi : ∀ n j, Integrable (ψ n j) μ) (hc : ∀ n j, μ[ψ n j | 𝒢 j] =ᵐ[μ] 0)
    (hU : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω)
    (hmax : Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ range (k n), ENNReal.ofReal |ψ n j ω| ∂μ) atTop (𝓝 0))
    (hsq : TendstoInMeasure μ (fun n ω => ∑ j ∈ range (k n), ψ n j ω ^ 2) atTop U) :
    StableLimit μ (fun n ω => ∑ j ∈ range (k n), ψ n j ω) (normalKernel hU) := by
  classical
  have h0 {n j : ℕ} (hj : j ∉ range (k n)) (ω : Ω) :
      (if j ∈ range (k n) then ψ n j else 0) ω = 0 := by rw [ite_eq_right hj, Pi.zero_apply]
  have h1 {n j : ℕ} (hj : j ∈ range (k n)) (ω : Ω) :
      (if j ∈ range (k n) then ψ n j else 0) ω = ψ n j ω := by rw [ite_eq_left hj]
  have hsum {n h : ℕ} (hh : k n ≤ h) (ω : Ω) :
      ∑ j ∈ range h, (if j ∈ range (k n) then ψ n j else 0) ω = ∑ j ∈ range (k n), ψ n j ω := by
    rw [← sum_subset (range_mono hh) fun j _ hj => h0 hj ω]
    exact sum_congr rfl fun j hj => h1 hj ω
  refine stableLimit_nested (𝒢 := 𝒢) (ψ := fun n j => if j ∈ range (k n) then ψ n j else 0)
    (fun n j => ?_) (fun n j => ?_) (fun n j => ?_) (fun n => ?_) (fun n => ?_) hU hU0 ?_ ?_
  · split_ifs
    · exact hψ n j
    · exact stronglyMeasurable_zero
  · split_ifs
    · exact hi n j
    · exact integrable_zero _ _ _
  · split_ifs
    · exact hc n j
    · rw [condExp_zero]
  · exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (hψ n j).mono (le_iSup (fun n => 𝒢 n) (j + 1))
  · refine tendstoInMeasure_of_tendsto_ae (fun h => ?_) (ae_of_all _ fun ω => ?_)
    · refine (Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_).aestronglyMeasurable
      split_ifs
      · exact (hψ n j).mono (𝒢.le _)
      · exact stronglyMeasurable_zero
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (k n)] with h hh using (hsum hh ω).symm)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => lintegral_mono fun ω => iSup_le fun j => ?_
    beta_reduce
    by_cases hj : j ∈ range (k n)
    · rw [h1 hj]
      exact le_iSup₂ (f := fun j (_ : j ∈ range (k n)) => ENNReal.ofReal |ψ n j ω|) j hj
    · rw [h0 hj, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    have h2 : ∑' j, ENNReal.ofReal ((if j ∈ range (k n) then ψ n j else 0) ω ^ 2) =
        ENNReal.ofReal (∑ j ∈ range (k n), ψ n j ω ^ 2) := by
      rw [tsum_eq_sum (s := range (k n)) fun j hj => by rw [h0 hj]; simp,
        ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
      exact sum_congr rfl fun j hj => by rw [h1 hj]
    have h3 : ε ≤ edist (ENNReal.ofReal (∑ j ∈ range (k n), ψ n j ω ^ 2))
        (ENNReal.ofReal (U ω)) := by
      rw [← h2]
      exact hω
    exact h3.trans (edist_ofReal_ofReal_le _ _)

end CovarianceLoss.GaussianInterval
