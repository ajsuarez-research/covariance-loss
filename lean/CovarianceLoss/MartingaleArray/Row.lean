import CovarianceLoss.GaussianInterval.LindebergRows
import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.GaussianInterval.MomentConvergence





















namespace CovarianceLoss.MartingaleArray

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Step

variable [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} {y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
 
theorem integrable_truncated (hy : MemLp y 2 μ) (ε : ℝ) :
    Integrable ({ω | ε ≤ |y ω|}.indicator fun ω => y ω ^ 2) μ ∧
      ∫ ω, {ω | ε ≤ |y ω|}.indicator (fun ω => y ω ^ 2) ω ∂μ =
        ∫ ω in {ω | ε ≤ |y ω|}, y ω ^ 2 ∂μ := by
  have hs : NullMeasurableSet {ω | ε ≤ |y ω|} μ :=
    nullMeasurableSet_le aemeasurable_const hy.aestronglyMeasurable.norm.aemeasurable
  exact ⟨hy.integrable_sq.indicator₀ hs, integral_indicator₀ hs⟩



theorem integral_condExp_sq_le (hm : m ≤ m₀) (hy : MemLp y 2 μ) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, (μ[fun ω => y ω ^ 2 | m]) ω ≤ M) (ε : ℝ) :
    Integrable (fun ω => (μ[fun ω => y ω ^ 2 | m]) ω ^ 2) μ ∧
      ∫ ω, (μ[fun ω => y ω ^ 2 | m]) ω ^ 2 ∂μ ≤
        ε ^ 2 * ∫ ω, y ω ^ 2 ∂μ + M * ∫ ω in {ω | ε ≤ |y ω|}, y ω ^ 2 ∂μ := by
  set v : Ω → ℝ := μ[fun ω => y ω ^ 2 | m] with hv
  obtain ⟨hT, hTe⟩ := integrable_truncated hy ε
  set T : Ω → ℝ := μ[{ω | ε ≤ |y ω|}.indicator fun ω => y ω ^ 2 | m] with hTdef
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ v ω := condExp_nonneg (.of_forall fun ω => sq_nonneg _)
  have hT0 : ∀ᵐ ω ∂μ, 0 ≤ T ω :=
    condExp_nonneg (.of_forall fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have h1 : ∀ᵐ ω ∂μ, v ω ≤ ε ^ 2 + T ω := by
    have h2 : (fun ω => y ω ^ 2) ≤ᵐ[μ]
        fun ω => ε ^ 2 + {ω | ε ≤ |y ω|}.indicator (fun ω => y ω ^ 2) ω := by
      refine .of_forall fun ω => ?_
      by_cases h : ε ≤ |y ω|
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | ε ≤ |y ω|} from h)]
        linarith [sq_nonneg ε]
      · simp only [Set.indicator_of_notMem (show ω ∉ {ω | ε ≤ |y ω|} from h), add_zero]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 h).le 2
    have h3 := condExp_mono (m := m) hy.integrable_sq ((integrable_const (ε ^ 2)).add hT) h2
    have h4 := condExp_add (integrable_const (μ := μ) (ε ^ 2)) hT m
    rw [condExp_const hm] at h4
    filter_upwards [h3, h4] with ω h5 h6
    exact h5.trans_eq h6
  have hvi : Integrable v μ := integrable_condExp
  have hvb : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ M := by
    filter_upwards [h0, hM] with ω h2 h3
    rwa [Real.norm_of_nonneg h2]
  have i1 : Integrable (fun ω => v ω ^ 2) μ := by
    have h2 := hvi.bdd_mul hvi.aestronglyMeasurable hvb
    exact h2.congr (.of_forall fun ω => (sq _).symm)
  have i2 : Integrable (fun ω => ε ^ 2 * v ω + M * T ω) μ :=
    (hvi.const_mul _).add (integrable_condExp.const_mul _)
  refine ⟨i1, (integral_mono_ae i1 i2 ?_).trans_eq ?_⟩
  · filter_upwards [h0, hM, h1, hT0] with ω h2 h3 h4 h5
    have h6 := mul_le_mul_of_nonneg_left h4 h2
    have h7 := mul_le_mul_of_nonneg_right h3 h5
    calc v ω ^ 2 = v ω * v ω := sq _
      _ ≤ v ω * (ε ^ 2 + T ω) := h6
      _ = ε ^ 2 * v ω + v ω * T ω := by ring
      _ ≤ ε ^ 2 * v ω + M * T ω := by linarith
  · have e1 : ∫ ω, v ω ∂μ = ∫ ω, y ω ^ 2 ∂μ := integral_condExp hm
    have e2 : ∫ ω, T ω ∂μ = ∫ ω in {ω | ε ≤ |y ω|}, y ω ^ 2 ∂μ := (integral_condExp hm).trans hTe
    have i3 : Integrable T μ := integrable_condExp
    rw [integral_add (hvi.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
      e1, e2]



theorem norm_integral_step_le (hm : m ≤ m₀) {G : Ω → ℂ} (hG : StronglyMeasurable[m] G) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C) (hy : MemLp y 2 μ) (h0 : μ[y | m] =ᵐ[μ] 0) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, (μ[fun ω => y ω ^ 2 | m]) ω ≤ M) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ ω, G ω * (Complex.exp (((t * y ω : ℝ) : ℂ) * Complex.I) -
        (Real.exp (-(t ^ 2 / 2 * (μ[fun ω => y ω ^ 2 | m]) ω)) : ℂ)) ∂μ‖ ≤
      C * ((4 * |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * ∫ ω, y ω ^ 2 ∂μ +
        (4 * t ^ 2 + t ^ 4 / 4 * M) * ∫ ω in {ω | ε ≤ |y ω|}, y ω ^ 2 ∂μ) := by
  obtain ⟨hv2, hv2le⟩ := integral_condExp_sq_le hm hy hM ε
  obtain ⟨hT, hTe⟩ := integrable_truncated hy ε
  set v : Ω → ℝ := μ[fun ω => y ω ^ 2 | m] with hv
  have hy2 : Integrable (fun ω => y ω ^ 2) μ := hy.integrable_sq
  have hvi : Integrable v μ := integrable_condExp
  have hv0 : ∀ᵐ ω ∂μ, 0 ≤ v ω := condExp_nonneg (.of_forall fun ω => sq_nonneg _)
  have h4 : μ[fun ω => y ω ^ 2 - v ω | m] =ᵐ[μ] 0 := by
    have h5 : μ[v | m] = v := condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hvi
    filter_upwards [condExp_sub hy2 hvi m] with ω h6
    refine h6.trans ?_
    rw [Pi.sub_apply, h5, sub_self, Pi.zero_apply]
  obtain ⟨hi1, hz1⟩ := integral_smul_eq_zero_of_condExp hm (η := y)
    (hG.const_mul ((t : ℂ) * Complex.I)) (C := |t| * C) (by
      filter_upwards [hC] with ω hω
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)) (hy.integrable one_le_two) h0
  obtain ⟨hi2, hz2⟩ := integral_smul_eq_zero_of_condExp hm (η := fun ω => y ω ^ 2 - v ω)
    (hG.const_mul ((t ^ 2 / 2 : ℝ) : ℂ)) (C := t ^ 2 / 2 * C) (by
      filter_upwards [hC] with ω hω
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hω (by positivity)) (hy2.sub hvi) h4
  set F : Ω → ℂ := fun ω => G ω * (Complex.exp (((t * y ω : ℝ) : ℂ) * Complex.I) -
    (Real.exp (-(t ^ 2 / 2 * v ω)) : ℂ)) with hF
  set r : Ω → ℂ := fun ω => G ω * ((Complex.exp (((t * y ω : ℝ) : ℂ) * Complex.I) - 1 -
    ((t * y ω : ℝ) : ℂ) * Complex.I + ((t * y ω : ℝ) : ℂ) ^ 2 / 2) -
      ((Real.exp (-(t ^ 2 / 2 * v ω)) - (1 - t ^ 2 / 2 * v ω) : ℝ) : ℂ)) with hr
  have he (ω : Ω) : r ω = F ω - y ω • ((t : ℂ) * Complex.I * G ω) +
      (y ω ^ 2 - v ω) • (((t ^ 2 / 2 : ℝ) : ℂ) * G ω) := by
    rw [hr, hF]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hFm : AEStronglyMeasurable[m₀] F μ := by
    have h5 : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by fun_prop
    have h6 : Continuous fun x : ℝ => (Real.exp (-(t ^ 2 / 2 * x)) : ℂ) := by fun_prop
    exact (hG.mono hm).aestronglyMeasurable.mul
      ((h5.comp_aestronglyMeasurable hy.aestronglyMeasurable).sub
        (h6.comp_aestronglyMeasurable hvi.aestronglyMeasurable))
  have hFi : Integrable F μ := by
    refine Integrable.of_bound hFm (C * 2) ?_
    filter_upwards [hC, hv0] with ω h5 h6
    rw [hF, norm_mul]
    refine mul_le_mul h5 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hC0
    have h7 : Real.exp (-(t ^ 2 / 2 * v ω)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ t ^ 2 / 2 * v ω := by positivity
      linarith)
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith
  have hint : ∫ ω, F ω ∂μ = ∫ ω, r ω ∂μ := by
    have i1 : Integrable (fun ω => F ω - y ω • ((t : ℂ) * Complex.I * G ω)) μ := hFi.sub hi1
    simp_rw [he]
    rw [integral_add i1 hi2, integral_sub hFi hi1, hz1, hz2, sub_zero, add_zero]
  have i3 : Integrable (fun ω => 4 * |t| ^ 3 * ε * y ω ^ 2 +
      4 * t ^ 2 * {ω | ε ≤ |y ω|}.indicator (fun ω => y ω ^ 2) ω) μ :=
    (hy2.const_mul _).add (hT.const_mul _)
  have i4 : Integrable (fun ω => C * (4 * |t| ^ 3 * ε * y ω ^ 2 +
      4 * t ^ 2 * {ω | ε ≤ |y ω|}.indicator (fun ω => y ω ^ 2) ω + t ^ 4 / 4 * v ω ^ 2)) μ :=
    (i3.add (hv2.const_mul _)).const_mul _
  rw [hint]
  refine (norm_integral_le_of_norm_le i4 ?_).trans ?_
  · filter_upwards [hC, hv0] with ω h5 h6
    rw [hr, norm_mul]
    refine mul_le_mul h5 ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hC0
    · refine (norm_cexp_remainder_le t (y ω) hε).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
      split_ifs with h7
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ε ≤ |y ω|} from h7.le)]
      · exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    · rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_exp_neg_sub_linear_le (by positivity)).trans_eq ?_
      ring
  · rw [integral_const_mul, integral_add i3 (hv2.const_mul _),
      integral_add (hy2.const_mul _) (hT.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hTe]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h5 := mul_le_mul_of_nonneg_left hv2le (by positivity : 0 ≤ t ^ 4 / 4)
    linarith

end Step



structure DifferenceRow (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) : Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k)
  memLp : ∀ k, MemLp (Y k) 2 μ
  centred : ∀ k, μ[Y k | ℱ k] =ᵐ[μ] 0

 
noncomputable def predVar (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  μ[fun ω => Y k ω ^ 2 | ℱ k]

 
noncomputable def rowSum (Y : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range K, Y k ω

variable {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}

theorem rowSum_succ (Y : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : rowSum Y (K + 1) ω = rowSum Y K ω + Y K ω :=
  sum_range_succ _ _

theorem predVar_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂μ, ∀ k, 0 ≤ predVar μ ℱ Y k ω :=
  ae_all_iff.2 fun _ => condExp_nonneg (.of_forall fun _ => sq_nonneg _)

 
theorem monotone_rowSum_predVar (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂μ, Monotone fun K => rowSum (predVar μ ℱ Y) K ω := by
  filter_upwards [predVar_nonneg μ ℱ Y] with ω hω
  exact monotone_nat_of_le_succ fun K => by
    rw [rowSum_succ]
    linarith [hω K]

theorem stronglyMeasurable_rowSum_predVar {i k : ℕ} (hi : i ≤ k + 1) :
    StronglyMeasurable[ℱ k] (rowSum (predVar μ ℱ Y) i) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ hj => stronglyMeasurable_condExp.mono
    (ℱ.mono (Nat.lt_succ_iff.1 ((mem_range.1 hj).trans_le hi)))

theorem integrable_rowSum_predVar (K : ℕ) : Integrable (rowSum (predVar μ ℱ Y) K) μ :=
  integrable_finsetSum _ fun _ _ => integrable_condExp

namespace DifferenceRow

theorem stronglyMeasurable_rowSum (h : DifferenceRow μ ℱ Y) (K : ℕ) :
    StronglyMeasurable[ℱ K] (rowSum Y K) :=
  Finset.stronglyMeasurable_fun_sum _ fun k hk =>
    (h.adapted k).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hk)))

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
 
theorem integral_rowSum_predVar [IsFiniteMeasure μ] (K : ℕ) :
    ∫ ω, rowSum (predVar μ ℱ Y) K ω ∂μ = ∑ k ∈ range K, ∫ ω, Y k ω ^ 2 ∂μ := by
  have h1 (k : ℕ) : Integrable (predVar μ ℱ Y k) μ := integrable_condExp
  unfold rowSum
  rw [integral_finsetSum _ fun k _ => h1 k]
  exact sum_congr rfl fun k _ => integral_condExp (ℱ.le k)

theorem integrable_compensatedExp {S V : Ω → ℝ} (hS : AEStronglyMeasurable S μ)
    (hV : AEStronglyMeasurable V μ) {M : ℝ} (hM : ∀ᵐ ω ∂μ, V ω ≤ M) (t : ℝ) :
    Integrable (fun ω => compensatedExp t (S ω) (V ω)) μ := by
  have hc : Continuous fun z : ℝ × ℝ => compensatedExp t z.1 z.2 := by
    unfold compensatedExp
    fun_prop
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable (hS.prodMk hV))
    (Real.exp (t ^ 2 / 2 * M)) ?_
  filter_upwards [hM] with ω hω
  rw [norm_compensatedExp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω (by positivity))

 
theorem norm_integral_compensatedExp_succ_sub_le (h : DifferenceRow μ ℱ Y) {K k : ℕ} (hk : k < K)
    {M : ℝ} (hM : ∀ᵐ ω ∂μ, rowSum (predVar μ ℱ Y) K ω ≤ M) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ ω, compensatedExp t (rowSum Y (k + 1) ω) (rowSum (predVar μ ℱ Y) (k + 1) ω) ∂μ -
        ∫ ω, compensatedExp t (rowSum Y k ω) (rowSum (predVar μ ℱ Y) k ω) ∂μ‖ ≤
      Real.exp (t ^ 2 / 2 * M) *
        ((4 * |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * ∫ ω, Y k ω ^ 2 ∂μ +
          (4 * t ^ 2 + t ^ 4 / 4 * M) * ∫ ω in {ω | ε ≤ |Y k ω|}, Y k ω ^ 2 ∂μ) := by
  have hle (i : ℕ) (hi : i ≤ K) : ∀ᵐ ω ∂μ, rowSum (predVar μ ℱ Y) i ω ≤ M := by
    filter_upwards [monotone_rowSum_predVar μ ℱ Y, hM] with ω h1 h2
    exact (h1 hi).trans h2
  have hvM : ∀ᵐ ω ∂μ, predVar μ ℱ Y k ω ≤ M := by
    filter_upwards [hle (k + 1) hk, monotone_rowSum_predVar μ ℱ Y] with ω h1 h2
    have h3 : 0 ≤ rowSum (predVar μ ℱ Y) k ω := by simpa [rowSum] using h2 (Nat.zero_le k)
    rw [rowSum_succ] at h1
    linarith
  have hSm (i : ℕ) : AEStronglyMeasurable (rowSum Y i) μ :=
    ((h.stronglyMeasurable_rowSum i).mono (ℱ.le i)).aestronglyMeasurable
  have hVm (i : ℕ) : AEStronglyMeasurable (rowSum (predVar μ ℱ Y) i) μ :=
    (integrable_rowSum_predVar i).aestronglyMeasurable
  set G : Ω → ℂ := fun ω => compensatedExp t (rowSum Y k ω) (rowSum (predVar μ ℱ Y) (k + 1) ω)
    with hG
  have hGm : StronglyMeasurable[ℱ k] G := stronglyMeasurable_compensatedExp
    (h.stronglyMeasurable_rowSum k) (stronglyMeasurable_rowSum_predVar le_rfl) t
  have hGb : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ Real.exp (t ^ 2 / 2 * M) := by
    filter_upwards [hle (k + 1) hk] with ω hω
    rw [hG, norm_compensatedExp]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω (by positivity))
  rw [← integral_sub (integrable_compensatedExp (hSm _) (hVm _) (hle _ hk) t)
    (integrable_compensatedExp (hSm _) (hVm _) (hle _ hk.le) t)]
  have e (ω : Ω) : compensatedExp t (rowSum Y (k + 1) ω) (rowSum (predVar μ ℱ Y) (k + 1) ω) -
      compensatedExp t (rowSum Y k ω) (rowSum (predVar μ ℱ Y) k ω) =
        G ω * (Complex.exp (((t * Y k ω : ℝ) : ℂ) * Complex.I) -
          (Real.exp (-(t ^ 2 / 2 * predVar μ ℱ Y k ω)) : ℂ)) := by
    rw [mul_sub, hG]
    simp only
    rw [rowSum_succ Y, compensatedExp_add_left, rowSum_succ (predVar μ ℱ Y),
      compensatedExp_add_right t (rowSum Y k ω) (rowSum (predVar μ ℱ Y) k ω) (predVar μ ℱ Y k ω)]
  simp_rw [e]
  exact norm_integral_step_le (ℱ.le k) hGm (Real.exp_pos _).le hGb (h.memLp k) (h.centred k) hvM t
    hε




theorem norm_integral_compensatedExp_sub_one_le (h : DifferenceRow μ ℱ Y) {K : ℕ} {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, rowSum (predVar μ ℱ Y) K ω ≤ M) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ ω, compensatedExp t (rowSum Y K ω) (rowSum (predVar μ ℱ Y) K ω) ∂μ - 1‖ ≤
      Real.exp (t ^ 2 / 2 * M) * ((4 * |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) * M +
        (4 * t ^ 2 + t ^ 4 / 4 * M) *
          ∑ k ∈ range K, ∫ ω in {ω | ε ≤ |Y k ω|}, Y k ω ^ 2 ∂μ) := by
  have key (k : ℕ) (hk : k ≤ K) :
      ‖∫ ω, compensatedExp t (rowSum Y k ω) (rowSum (predVar μ ℱ Y) k ω) ∂μ - 1‖ ≤
        Real.exp (t ^ 2 / 2 * M) * ((4 * |t| ^ 3 * ε + t ^ 4 / 4 * ε ^ 2) *
          ∑ j ∈ range k, ∫ ω, Y j ω ^ 2 ∂μ + (4 * t ^ 2 + t ^ 4 / 4 * M) *
            ∑ j ∈ range k, ∫ ω in {ω | ε ≤ |Y j ω|}, Y j ω ^ 2 ∂μ) := by
    induction k with
    | zero => simp [rowSum, compensatedExp]
    | succ k ih =>
      have h1 := h.norm_integral_compensatedExp_succ_sub_le (Nat.lt_of_succ_le hk) hM t hε
      have h2 := ih (Nat.le_of_succ_le hk)
      rw [← sub_add_sub_cancel _
        (∫ ω, compensatedExp t (rowSum Y k ω) (rowSum (predVar μ ℱ Y) k ω) ∂μ) 1]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [sum_range_succ, sum_range_succ]
      ring
  refine (key K le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  rw [← integral_rowSum_predVar (ℱ := ℱ) K]
  exact (integral_mono_ae (integrable_rowSum_predVar K) (integrable_const M) hM).trans (by simp)

end DifferenceRow




theorem norm_integral_cexp_sub_le_of_compensatedExp [IsProbabilityMeasure μ] {S V : Ω → ℝ}
    (hS : AEStronglyMeasurable S μ) (hV : Integrable V μ) {M w : ℝ} (hM : ∀ᵐ ω ∂μ, V ω ≤ M)
    (hw : 0 ≤ w) (hwM : w ≤ M) (t : ℝ) :
    ‖∫ ω, Complex.exp (((t * S ω : ℝ) : ℂ) * Complex.I) ∂μ - (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖ ≤
      ‖∫ ω, compensatedExp t (S ω) (V ω) ∂μ - 1‖ +
        Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2 * ∫ ω, |V ω - w| ∂μ) := by
  have hY := DifferenceRow.integrable_compensatedExp hS hV.aestronglyMeasurable hM t
  have hYw := DifferenceRow.integrable_compensatedExp hS (aestronglyMeasurable_const (b := w))
    (M := M) (.of_forall fun _ => hwM) t
  have h1 : ∫ ω, Complex.exp (((t * S ω : ℝ) : ℂ) * Complex.I) ∂μ =
      (∫ ω, compensatedExp t (S ω) w ∂μ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have h2 := compensatedExp_add_right t (S ω) 0 w
    rw [zero_add] at h2
    simp only
    rw [← h2, compensatedExp]
    simp
  have h3 : ‖∫ ω, compensatedExp t (S ω) w ∂μ - ∫ ω, compensatedExp t (S ω) (V ω) ∂μ‖ ≤
      Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2 * ∫ ω, |V ω - w| ∂μ) := by
    rw [← integral_sub hYw hY, ← integral_const_mul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hV.sub (integrable_const w)).abs.const_mul _).const_mul _) ?_
    filter_upwards [hM] with ω hω
    have h4 : compensatedExp t (S ω) w - compensatedExp t (S ω) (V ω) =
        ((Real.exp (t ^ 2 / 2 * w) - Real.exp (t ^ 2 / 2 * V ω) : ℝ) : ℂ) *
          Complex.exp ((t * S ω : ℝ) * Complex.I) := by
      rw [compensatedExp, compensatedExp]
      push_cast
      ring
    rw [h4, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_exp_sub_exp_le (mul_le_mul_of_nonneg_left hwM (by positivity))
      (mul_le_mul_of_nonneg_left hω (by positivity))).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2), abs_sub_comm w]
  have h7 : Real.exp (-(t ^ 2 / 2 * w)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ t ^ 2 / 2 * w := by positivity
    linarith)
  have h10 : ‖(Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖ = Real.exp (-(t ^ 2 / 2 * w)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h11 : ‖∫ ω, compensatedExp t (S ω) w ∂μ - 1‖ ≤
      ‖∫ ω, compensatedExp t (S ω) (V ω) ∂μ - 1‖ +
        Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2 * ∫ ω, |V ω - w| ∂μ) := by
    rw [← sub_add_sub_cancel _ (∫ ω, compensatedExp t (S ω) (V ω) ∂μ) 1, add_comm ‖_ - 1‖]
    exact (norm_add_le _ _).trans (add_le_add h3 le_rfl)
  refine le_trans ?_ h11
  rw [h1]
  calc ‖(∫ ω, compensatedExp t (S ω) w ∂μ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) -
        (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖
      = ‖∫ ω, compensatedExp t (S ω) w ∂μ - 1‖ * Real.exp (-(t ^ 2 / 2 * w)) := by
        conv_rhs => rw [← h10, ← norm_mul, sub_mul, one_mul]
    _ ≤ ‖∫ ω, compensatedExp t (S ω) w ∂μ - 1‖ := mul_le_of_le_one_right (norm_nonneg _) h7

end CovarianceLoss.MartingaleArray
