import CovarianceLoss.QuantilePosterior.IndicatorLimit
import CovarianceLoss.QuantileUpdate
import CovarianceLoss.SpectralCollapse.StepAsymptotics
import Mathlib.Probability.ConditionalExpectation























namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology unitInterval BoundedContinuousFunction

section Steps

 
noncomputable def stepSize (a : ℝ) (j : ℕ) : ℝ := a / ((j : ℝ) + 2)

theorem stepSize_add_sq (a : ℝ) (n i : ℕ) :
    stepSize a (n + i) ^ 2 = a ^ 2 * ((1 + (n : ℝ) + i + 1) ^ 2)⁻¹ := by
  rw [stepSize, div_pow, div_eq_mul_inv, Nat.cast_add]
  congr 3
  ring

theorem summable_stepSize_sq (a : ℝ) : Summable fun j => stepSize a j ^ 2 := by
  have h1 := (SpectralCollapse.tsum_inv_sq_bounds (b := 1) one_pos).1.mul_left (a ^ 2)
  refine h1.congr fun i => ?_
  have h2 := stepSize_add_sq a 0 i
  rw [zero_add, Nat.cast_zero, add_zero] at h2
  exact h2.symm

 
theorem tendsto_mul_tsum_stepSize_sq (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∑' i, stepSize a (n + i) ^ 2) atTop (𝓝 (a ^ 2)) := by
  have h1 := (SpectralCollapse.tendsto_mul_tsum_inv_sq (a := 1) zero_le_one).const_mul (a ^ 2)
  rw [mul_one] at h1
  refine h1.congr fun n => ?_
  simp only [stepSize_add_sq]
  rw [tsum_mul_left, mul_left_comm]

 
theorem tendsto_succ_mul_tsum_stepSize_sq (a : ℝ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ∑' i, stepSize a (n + i) ^ 2) atTop
      (𝓝 (a ^ 2)) := by
  have h1 := ((SpectralCollapse.tendsto_mul_tsum_inv_sq (a := 0) le_rfl).comp
    (tendsto_add_atTop_nat 1)).const_mul (a ^ 2)
  rw [mul_one] at h1
  refine h1.congr fun n => ?_
  simp only [stepSize_add_sq, Function.comp_apply]
  rw [tsum_mul_left, mul_left_comm]
  congr 3
  funext i
  push_cast
  ring_nf

theorem abs_sqrt_mul_stepSize_le (a : ℝ) (n i : ℕ) :
    |√((n + 1 : ℕ) : ℝ) * stepSize a (n + i)| ≤ |a| * (√((n + 1 : ℕ) : ℝ))⁻¹ := by
  have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 h0
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + i : ℕ) : ℝ) + 2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [abs_mul, abs_of_pos h1, stepSize, abs_div, abs_of_pos (h0.trans_le h2), mul_div_assoc',
    div_le_iff₀ (h0.trans_le h2), mul_comm (√((n + 1 : ℕ) : ℝ)) |a|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  rw [inv_mul_eq_div, le_div_iff₀ h1, Real.mul_self_sqrt h0.le]
  exact h2

theorem tendsto_const_mul_inv_sqrt (a : ℝ) :
    Tendsto (fun n : ℕ => |a| * (√((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa using (tendsto_inv_atTop_zero.comp h1).const_mul |a|

end Steps

 
def rankKernel (κ : ℕ → ℝ → Path) (i : ℕ) (v : Interior) : Path := κ i v

theorem IndicatorFamily.measurable_rankKernel {κ : ℕ → ℝ → Path} (hκ : IndicatorFamily κ) :
    ∀ j : ℕ, 0 < j → ∀ t : I, Measurable fun v => rankKernel κ j v t :=
  fun j _ t => (hκ.measurable_apply j t).comp measurable_subtypeVal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : ℕ → ℝ → Path} {a : ℝ}
  {V : ℕ → Ω → Interior} {S : ℕ → Ω → Path}

 
theorem orderedTails_iff : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P ↔
    ∀ n, IsLimitSum (fun i => stepSize a (n + i)) (fun i ω => κ (n + i + 1) (V (n + i) ω))
      (S (n + 1)) P := Iff.rfl

theorem IsUniformSeq.measurable_rank (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P) (j : ℕ) :
    Measurable (V j) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurable_comp_iff.1 (hV.measurable j)

 
theorem IsUniformSeq.measurable_ranks (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P) (n : ℕ) :
    Measurable fun ω (j : Set.Ici n) => V j ω :=
  Measurable.of_eval fun j => hV.measurable_rank j

theorem IsUniformSeq.iIndepFun_rank (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P) :
    iIndepFun V P := by
  have h1 := hV.indep
  rw [iIndepFun_iff_iIndep] at h1 ⊢
  refine Eq.mp (congrArg (iIndep · P) (funext fun j => ?_)) h1
  rw [← (MeasurableEmbedding.subtypeVal (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).comap_eq,
    MeasurableSpace.comap_comp]
  rfl

section Recursion

variable (a) (V)



noncomputable def rawQuantile (H : ℕ → Interior → Path) (q : I → ℝ) (n m : ℕ) (ω : Ω) (t : I) : ℝ :=
  q t + (∑ j ∈ range m, update a H (n + j) (V (n + j) ω)) t

variable {a V} {H : ℕ → Interior → Path} {q : I → ℝ}

omit mΩ in
 
theorem rawQuantile_succ (n m : ℕ) (ω : Ω) (t : I) : rawQuantile a V H q n (m + 1) ω t =
    rawQuantile a V H q n m ω t +
      a / (((n + m + 1 : ℕ) : ℝ) + 1) * ((t : ℝ) - H (n + m + 1) (V (n + m) ω) t) := by
  rw [rawQuantile, rawQuantile, sum_range_succ, _root_.add_apply, ← add_assoc]
  congr 1
  change a / (((n + m : ℕ) : ℝ) + 2) * ((t : ℝ) - H (n + m + 1) (V (n + m) ω) t) = _
  congr 2
  push_cast
  ring



theorem ae_eq_of_tendsto_eLpNorm {x : ℕ → Path} {y : Path} (h : Tendsto x atTop (𝓝 y)) {z : I → ℝ}
    (h2 : Tendsto (fun k => eLpNorm (⇑(x k) - z) 2 volume) atTop (𝓝 0)) : z =ᵐ[volume] y := by
  have h3 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h2
  have h4 : TendstoInMeasure volume (fun k => ⇑(x k)) atTop y :=
    tendstoInMeasure_of_tendsto_ae (fun k => (x k).continuous.aestronglyMeasurable)
      (ae_of_all _ fun t => ((continuous_eval_const t).tendsto y).comp h)
  exact tendstoInMeasure_ae_unique h3 h4




theorem sub_rawQuantile_ae_eq (ht : OrderedTails (fun j => update a H j ∘ V j) S P)
    {q R : Ω → I → ℝ} {n : ℕ} (hlim : ∀ᵐ ω ∂P,
      Tendsto (fun m => eLpNorm (rawQuantile a V H (q ω) n m ω - R ω) 2 volume) atTop (𝓝 0))
    (m : ℕ) :
    ∀ᵐ ω ∂P, R ω - rawQuantile a V H (q ω) n m ω =ᵐ[volume] S (n + m + 1) ω := by
  filter_upwards [hlim, ht n, ht.block n m] with ω h3 h4 h5
  have h6 (l : ℕ) : rawQuantile a V H (q ω) n l ω - R ω =
      ⇑(∑ j ∈ range l, update a H (n + j) (V (n + j) ω)) - (R ω - q ω) := by
    funext t
    simp only [Pi.sub_apply, rawQuantile]
    ring
  simp only [h6] at h3
  filter_upwards [ae_eq_of_tendsto_eLpNorm h4 h3] with t h7
  have h8 : (∑ j ∈ range m, update a H (n + j) (V (n + j) ω)) t =
      S (n + 1) ω t - S (n + m + 1) ω t := congrArg (· t) h5
  rw [Pi.sub_apply] at h7 ⊢
  rw [rawQuantile, h8]
  linarith

end Recursion

variable [IsProbabilityMeasure P]



theorem exists_orderedTails (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P) (a : ℝ) : ∃ S : ℕ → Ω → Path,
      (∀ j, Measurable (S j)) ∧ OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P := by
  have H := (hκ.shift 1).rankPaths hV
  have h1 (n : ℕ) : Summable fun i => stepSize a (n + i) ^ 2 := by
    simpa only [add_comm] using (summable_nat_add_iff n).2 (summable_stepSize_sq a)
  choose X hX hX' using fun n => (H.shift n).exists_isLimitSum (h1 n)
  exact ⟨fun j => X (j - 1), fun j => hX _, orderedTails_iff.2 hX'⟩

section Theorem2

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {U : Ω' → Path}

 
theorem tendstoInDistribution_raw (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P)
    (hU : IsGaussianPath U (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q) :
    TendstoInDistribution (fun (j : ℕ) ω => √(j : ℝ) • S j ω) atTop U (fun _ => P) Q := by
  have h1 := tendstoInDistribution_tail ((hκ.shift 1).rankPaths hV) (summable_stepSize_sq a)
    (orderedTails_iff.1 ht) (c := fun n => √((n + 1 : ℕ) : ℝ)) (s := a) ?_
    (tendsto_const_mul_inv_sqrt a) (abs_sqrt_mul_stepSize_le a) ((hκ.shift 1).tendsto_rankCov hV) hU
  · exact ⟨ht.scaled_measurable fun j => (update_measurable a
      (kernel_measurable hκ.measurable_rankKernel) j).comp (hV.measurable_rank j),
      h1.aemeasurable_limit, (tendsto_add_atTop_iff_nat 1).1 h1.tendsto⟩
  · simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact tendsto_succ_mul_tsum_stepSize_sq a



theorem tendsto_raw (hκ : IndicatorFamily κ) (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P)
    (hU : IsGaussianPath U (fun u v => a ^ 2 * (min (u : ℝ) v - u * v)) Q) :
    ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun j : ℕ => ∫ ω, f (restrictPath (√(j : ℝ) • S j ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (U ω)) ∂Q)) := by
  have h1 := tendstoInDistribution_raw hκ hV ht hU
  exact (weak_iff_supremum_tests h1.forall_aemeasurable h1.aemeasurable_limit).1 h1

end Theorem2

section Proposition5

 
theorem memLp_pathMean (hκ : IndicatorFamily κ) (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) (n : ℕ) :
    MemLp (pathMean ∘ S (n + 1)) 2 P :=
  (orderedTails_iff.1 ht n).memLp_dual (((hκ.shift 1).rankPaths hV).shift n)
    (by simpa only [add_comm] using (summable_nat_add_iff n).2 (summable_stepSize_sq a)) pathMean

 
theorem integral_pathMean (hκ : IndicatorFamily κ) (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) (n : ℕ) :
    ∫ ω, pathMean (S (n + 1) ω) ∂P = 0 :=
  (orderedTails_iff.1 ht n).integral_dual_eq_zero (((hκ.shift 1).rankPaths hV).shift n)
    (by simpa only [add_comm] using (summable_nat_add_iff n).2 (summable_stepSize_sq a)) pathMean

 
theorem tendsto_mul_integral_pathMean_sq (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, pathMean (S (n + 1) ω) ^ 2 ∂P) atTop
      (𝓝 (a ^ 2 / 12)) := by
  have h1 := tendsto_integral_dual_sq_tail ((hκ.shift 1).rankPaths hV) (summable_stepSize_sq a)
    (orderedTails_iff.1 ht) (c := fun n => √(n : ℝ)) (s := a) ?_ pathMean
    ((hκ.shift 1).tendsto_integral_pathMean_sq hV)
  · simpa only [Real.sq_sqrt (Nat.cast_nonneg _), mul_one_div] using h1
  · simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact tendsto_mul_tsum_stepSize_sq a

omit [IsProbabilityMeasure P] in
 
theorem exists_eq_comp_ranks (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) (n : ℕ) :
    ∃ g : (Set.Ici n → Interior) → Path, Measurable g ∧
      (fun ω => g fun j => V j ω) =ᵐ[P] S (n + 1) := by
  have hu := update_measurable a (kernel_measurable hκ.measurable_rankKernel)
  obtain ⟨g, hg, h1⟩ := ht.factor (fun j => (hu j).comp (hV.measurable_rank j)) n
  exact ⟨fun y => g fun j => update a (rankKernel κ) j (y j),
    hg.comp (Measurable.of_eval fun j => (hu j).comp (measurable_pi_apply j)), h1⟩



theorem condExp_tail (hκ : IndicatorFamily κ) (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) {n : ℕ}
    {𝒴 : MeasurableSpace Ω} (h𝒴 : 𝒴 ≤ mΩ) (hind : Indep 𝒴
      (MeasurableSpace.comap (fun ω (j : Set.Ici n) => V j ω) inferInstance) P)
    {φ : Path → ℝ} (hφ : Measurable φ) :
    P[fun ω => φ (S (n + 1) ω) | 𝒴] =ᵐ[P] fun _ => ∫ ω, φ (S (n + 1) ω) ∂P := by
  obtain ⟨g, hg, h1⟩ := exists_eq_comp_ranks hκ hV ht n
  have h3 : (fun ω => φ (g fun j => V j ω)) =ᵐ[P] fun ω => φ (S (n + 1) ω) :=
    h1.mono fun ω hω => congrArg φ hω
  have h4 := condExp_indep_eq (μ := P) (f := fun ω => φ (g fun j => V j ω))
    (hV.measurable_ranks n).comap_le h𝒴
    ((hφ.comp hg).comp (comap_measurable _)).stronglyMeasurable hind.symm
  rw [integral_congr_ae h3] at h4
  exact (condExp_congr_ae h3).symm.trans h4

variable {𝒴 : ℕ → MeasurableSpace Ω} {q q' : ℕ → Ω → I → ℝ}

omit [IsProbabilityMeasure P] in


theorem rearranged_mean_sub {n : ℕ} (hq : ∀ᵐ ω ∂P, Integrable (q n ω) volume)
    (hd : ∀ᵐ ω ∂P, IdentDistrib (q' n ω) (fun t => q n ω t + S (n + 1) ω t) volume volume) :
    (fun ω => (∫ t, q' n ω t) - ∫ t, q n ω t) =ᵐ[P] fun ω => pathMean (S (n + 1) ω) := by
  filter_upwards [hq, hd] with ω h1 h2 using rearranged_mean h1 h2



theorem condExp_rearranged_mean_sub (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) (h𝒴 : ∀ n, 𝒴 n ≤ mΩ)
    (hind : ∀ n, Indep (𝒴 n)
      (MeasurableSpace.comap (fun ω (j : Set.Ici n) => V j ω) inferInstance) P)
    (hq : ∀ n, ∀ᵐ ω ∂P, Integrable (q n ω) volume)
    (hd : ∀ n, ∀ᵐ ω ∂P,
      IdentDistrib (q' n ω) (fun t => q n ω t + S (n + 1) ω t) volume volume) (n : ℕ) :
    P[fun ω => (∫ t, q' n ω t) - ∫ t, q n ω t | 𝒴 n] =ᵐ[P] 0 := by
  have h1 := condExp_tail hκ hV ht (h𝒴 n) (hind n) pathMean.continuous.measurable
  rw [integral_pathMean hκ hV ht n] at h1
  exact (condExp_congr_ae (rearranged_mean_sub (hq n) (hd n))).trans h1





theorem condExp_rearranged_mean (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) (h𝒴 : ∀ n, 𝒴 n ≤ mΩ)
    (hind : ∀ n, Indep (𝒴 n)
      (MeasurableSpace.comap (fun ω (j : Set.Ici n) => V j ω) inferInstance) P)
    (hq : ∀ n, ∀ᵐ ω ∂P, Integrable (q n ω) volume)
    (hqm : ∀ n, StronglyMeasurable[𝒴 n] fun ω => ∫ t, q n ω t)
    (hqi : ∀ n, Integrable (fun ω => ∫ t, q n ω t) P)
    (hd : ∀ n, ∀ᵐ ω ∂P,
      IdentDistrib (q' n ω) (fun t => q n ω t + S (n + 1) ω t) volume volume) (n : ℕ) :
    P[fun ω => ∫ t, q' n ω t | 𝒴 n] =ᵐ[P] fun ω => ∫ t, q n ω t := by
  have h1 := condExp_tail hκ hV ht (h𝒴 n) (hind n) pathMean.continuous.measurable
  rw [integral_pathMean hκ hV ht n] at h1
  have h2 : (fun ω => ∫ t, q' n ω t) =ᵐ[P]
      (fun ω => ∫ t, q n ω t) + fun ω => pathMean (S (n + 1) ω) := by
    filter_upwards [rearranged_mean_sub (hq n) (hd n)] with ω hω
    rw [Pi.add_apply, ← hω, add_sub_cancel]
  have h3 := condExp_add (m := 𝒴 n) (hqi n)
    ((memLp_pathMean hκ hV ht n).integrable one_le_two)
  filter_upwards [condExp_congr_ae (m := 𝒴 n) h2, h3, h1] with ω h4 h5 h6
  rw [h4]
  refine h5.trans ?_
  rw [Pi.add_apply, condExp_of_stronglyMeasurable (h𝒴 n) (hqm n) (hqi n)]
  exact (congrArg (_ + ·) h6).trans (add_zero _)



theorem tendsto_mul_condExp_rearranged_mean (hκ : IndicatorFamily κ)
    (hV : IsUniformSeq (fun j ω => (V j ω : ℝ)) P)
    (ht : OrderedTails (fun j => update a (rankKernel κ) j ∘ V j) S P) (h𝒴 : ∀ n, 𝒴 n ≤ mΩ)
    (hind : ∀ n, Indep (𝒴 n)
      (MeasurableSpace.comap (fun ω (j : Set.Ici n) => V j ω) inferInstance) P)
    (hq : ∀ n, ∀ᵐ ω ∂P, Integrable (q n ω) volume)
    (hd : ∀ n, ∀ᵐ ω ∂P,
      IdentDistrib (q' n ω) (fun t => q n ω t + S (n + 1) ω t) volume volume) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) *
      (P[fun ω => ((∫ t, q' n ω t) - ∫ t, q n ω t) ^ 2 | 𝒴 n]) ω) atTop (𝓝 (a ^ 2 / 12)) := by
  have h1 (n : ℕ) : P[fun ω => ((∫ t, q' n ω t) - ∫ t, q n ω t) ^ 2 | 𝒴 n] =ᵐ[P]
      fun _ => ∫ ω, pathMean (S (n + 1) ω) ^ 2 ∂P := by
    have h2 : (fun ω => ((∫ t, q' n ω t) - ∫ t, q n ω t) ^ 2) =ᵐ[P]
        fun ω => pathMean (S (n + 1) ω) ^ 2 :=
      (rearranged_mean_sub (hq n) (hd n)).mono fun ω hω => congrArg (· ^ 2) hω
    exact (condExp_congr_ae h2).trans (condExp_tail hκ hV ht (h𝒴 n) (hind n)
      (φ := fun x => pathMean x ^ 2) (pathMean.continuous.measurable.pow_const 2))
  filter_upwards [ae_all_iff.2 h1] with ω hω
  simp only [hω]
  exact tendsto_mul_integral_pathMean_sq hκ hV ht

end Proposition5

end CovarianceLoss.QuantilePosterior
