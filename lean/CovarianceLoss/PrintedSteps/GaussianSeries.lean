import Probability.Gaussian
import CovarianceLoss.DirectPosterior.SquareMartingale
import CovarianceLoss.GaussianForecast
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi


















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.GaussianInterval.GaussianLocation
open scoped NNReal ENNReal

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {Y : Ω → ℝ} {m : ℝ} {w : ℕ → ℝ≥0} {w' : ℝ≥0}



theorem map_eq_gaussianReal_of_tendsto (hX : ∀ l, Measurable (X l)) (hY : Measurable Y)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun l => X l ω) atTop (𝓝 (Y ω))) (hw : Tendsto w atTop (𝓝 w'))
    (hl : ∀ l, μ.map (X l) = gaussianReal m (w l)) : μ.map Y = gaussianReal m w' :=
  Agreement.Probability.map_eq_gaussianReal_of_tendsto hX hY h hw hl

theorem integral_sq_gaussianReal (w : ℝ≥0) : ∫ z, z ^ 2 ∂gaussianReal 0 w = w := by
  have h := variance_id_gaussianReal (μ := 0) (v := w)
  rwa [variance_of_integral_eq_zero aemeasurable_id (integral_id_gaussianReal)] at h

end Limit

section Variance

theorem summable_time (n : ℕ) : Summable fun j : ℕ => (((n : ℝ≥0) + j + 1) ^ 2)⁻¹ := by
  rw [← NNReal.summable_coe]
  have h : Summable fun j : ℕ => ((j : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 one_lt_two
  refine ((summable_nat_add_iff (n + 1)).2 h).congr fun j => ?_
  push_cast
  ring_nf

 
noncomputable def timeLimit (n : ℕ) : ℝ≥0 := ∑' j : ℕ, (((n : ℝ≥0) + j + 1) ^ 2)⁻¹

theorem tendsto_time (n : ℕ) : Tendsto (time n) atTop (𝓝 (timeLimit n)) :=
  (summable_time n).hasSum.tendsto_sum_nat

 
theorem time_add_timeLimit (n k : ℕ) : time n k + timeLimit (n + k) = timeLimit n := by
  have h (j : ℕ) : (((n : ℝ≥0) + (j + k : ℕ) + 1) ^ 2)⁻¹ =
      ((((n + k : ℕ) : ℝ≥0) + j + 1) ^ 2)⁻¹ := by
    push_cast
    ring_nf
  have h1 := Summable.sum_add_tsum_nat_add' (f := fun j : ℕ => (((n : ℝ≥0) + j + 1) ^ 2)⁻¹)
    (k := k) ((summable_time (n + k)).congr fun j => (h j).symm)
  simp only [h] at h1
  exact h1

 
theorem tendsto_timeLimit (n : ℕ) : Tendsto (fun k => timeLimit (n + k)) atTop (𝓝 0) := by
  have h := NNReal.tendsto_sum_nat_add fun j : ℕ => (((n : ℝ≥0) + j + 1) ^ 2)⁻¹
  have h1 (k : ℕ) : ∑' j : ℕ, (((n : ℝ≥0) + (j + k : ℕ) + 1) ^ 2)⁻¹ = timeLimit (n + k) := by
    rw [timeLimit]
    refine tsum_congr fun j => ?_
    push_cast
    ring_nf
  simpa only [h1] using h

end Variance

section Series

variable (n : ℕ) (v : ℝ≥0)

 
noncomputable def innovationPath : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun j : ℕ => gaussianReal 0 (incrementVar (n + j) v)

instance : IsProbabilityMeasure (innovationPath n v) := by
  unfold innovationPath
  infer_instance

theorem iIndepFun_innovationPath :
    iIndepFun (fun (j : ℕ) (e : ℕ → ℝ) => e j) (innovationPath n v) :=
  iIndepFun_infinitePi (P := fun j : ℕ => gaussianReal 0 (incrementVar (n + j) v))
    (X := fun _ x => x) fun _ => measurable_id

theorem map_eval_innovationPath (j : ℕ) :
    (innovationPath n v).map (fun e => e j) = gaussianReal 0 (incrementVar (n + j) v) :=
  Measure.infinitePi_map_eval (fun j : ℕ => gaussianReal 0 (incrementVar (n + j) v)) j



theorem map_block_innovationPath (k l : ℕ) :
    (innovationPath n v).map (fun e (i : Fin l) => e (k + i)) = innovations (n + k) l v := by
  have hi : Function.Injective fun i : Fin l => k + (i : ℕ) :=
    fun i j h => Fin.ext (Nat.add_left_cancel h)
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    fun i : Fin l => (measurable_pi_apply (k + (i : ℕ))).aemeasurable).1
      ((iIndepFun_innovationPath n v).precomp hi)
  rw [h, innovations]
  refine congrArg Measure.pi (funext fun i => ?_)
  rw [map_eval_innovationPath, Nat.add_assoc]

 
theorem block_law (k l : ℕ) (y : ℝ) :
    (innovationPath n v).map (fun e => y + ∑ j ∈ range l, e (k + j)) =
      gaussianReal y (v * time (n + k) l) := by
  rw [← forecast_law, forecast, ← map_block_innovationPath,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f => (innovationPath n v).map f) (funext fun e => ?_)
  rw [Function.comp_apply, Finset.sum_range]

theorem memLp_innovation (j : ℕ) : MemLp (fun e : ℕ → ℝ => e j) 2 (innovationPath n v) := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := incrementVar (n + j) v) 2 ENNReal.ofNat_ne_top
  rw [← map_eval_innovationPath n v j] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply j).aemeasurable).1 h

theorem integral_innovation (j : ℕ) : ∫ e, e j ∂innovationPath n v = 0 := by
  have h : ∫ z, z ∂(innovationPath n v).map (fun e => e j) = ∫ e, e j ∂innovationPath n v :=
    integral_map (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
  rw [← h, map_eval_innovationPath]
  exact integral_id_gaussianReal

 
theorem martingale_innovations : Martingale (fun (k : ℕ) (e : ℕ → ℝ) => ∑ j ∈ range (k + 1), e j)
    (Filtration.natural (fun (j : ℕ) (e : ℕ → ℝ) => e j)
      fun j => (measurable_pi_apply j).stronglyMeasurable) (innovationPath n v) := by
  have hsm (j : ℕ) : StronglyMeasurable fun e : ℕ → ℝ => e j :=
    (measurable_pi_apply j).stronglyMeasurable
  refine martingale_of_condExp_sub_eq_zero_nat (fun k => ?_) (fun k => ?_) fun k => ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun j hj =>
      (Filtration.stronglyAdapted_natural hsm j).mono
        ((Filtration.natural _ hsm).mono (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  · exact integrable_finsetSum _ fun j _ => (memLp_innovation n v j).integrable one_le_two
  · have h1 : ((fun e : ℕ → ℝ => ∑ j ∈ range (k + 1 + 1), e j) -
        fun e : ℕ → ℝ => ∑ j ∈ range (k + 1), e j) = fun e => e (k + 1) := by
      funext e
      rw [Pi.sub_apply, sum_range_succ _ (k + 1), add_sub_cancel_left]
    rw [h1]
    refine ((iIndepFun_innovationPath n v).condExp_natural_ae_eq_of_lt hsm
      (Nat.lt_succ_self k)).trans (ae_of_all _ fun e => ?_)
    exact integral_innovation n v (k + 1)



theorem exists_seriesLimit (x : ℝ) : ∃ Θ : (ℕ → ℝ) → ℝ, Measurable Θ ∧
    ∀ᵐ e ∂innovationPath n v, Tendsto (fun k => x + ∑ j ∈ range k, e j) atTop (𝓝 (Θ e)) := by
  have hS (k : ℕ) : Measurable fun e : ℕ → ℝ => ∑ j ∈ range k, e j := by fun_prop
  have hvar (k : ℕ) :
      ∫ e, ‖∑ j ∈ range (k + 1), e j‖ ^ 2 ∂innovationPath n v ≤ v * timeLimit n := by
    have h := block_law n v 0 (k + 1) 0
    simp only [zero_add, add_zero] at h
    have h1 : ∫ z, z ^ 2 ∂(innovationPath n v).map (fun e => ∑ j ∈ range (k + 1), e j) =
        ∫ e, (∑ j ∈ range (k + 1), e j) ^ 2 ∂innovationPath n v :=
      integral_map (hS _).aemeasurable (by fun_prop)
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← h1, h, integral_sq_gaussianReal, NNReal.coe_mul]
    refine mul_le_mul_of_nonneg_left ?_ v.2
    rw [← time_add_timeLimit n (k + 1), NNReal.coe_add]
    exact le_add_of_nonneg_right (timeLimit (n + (k + 1))).2
  obtain ⟨T, hT, -, -, hlim, -⟩ := DirectPosterior.exists_limit_of_bounded_sq
    (martingale_innovations n v)
    (fun k => memLp_finsetSum _ fun j _ => memLp_innovation n v j) hvar
  have hTm : Measurable T := (hT.mono (iSup_le fun k => Filtration.le _ k)).measurable
  refine ⟨fun e => x + T e, hTm.const_add x, hlim.mono fun e he => ?_⟩
  exact ((tendsto_add_atTop_iff_nat (f := fun k => ∑ j ∈ range k, e j) 1).1 he).const_add x

variable {n v} {x : ℝ} {Θ : (ℕ → ℝ) → ℝ}

 
theorem map_seriesLimit (hΘ : Measurable Θ)
    (h : ∀ᵐ e ∂innovationPath n v, Tendsto (fun k => x + ∑ j ∈ range k, e j) atTop (𝓝 (Θ e))) :
    (innovationPath n v).map Θ = gaussianReal x (v * timeLimit n) := by
  have h1 (l : ℕ) : (innovationPath n v).map (fun e => x + ∑ j ∈ range l, e j) =
      gaussianReal x (v * time n l) := by
    simpa only [zero_add, add_zero] using block_law n v 0 l x
  exact map_eq_gaussianReal_of_tendsto (fun l => by fun_prop) hΘ h ((tendsto_time n).const_mul v) h1

 
theorem map_truncation (hΘ : Measurable Θ)
    (h : ∀ᵐ e ∂innovationPath n v, Tendsto (fun k => x + ∑ j ∈ range k, e j) atTop (𝓝 (Θ e)))
    (k : ℕ) : (innovationPath n v).map (fun e => Θ e - (x + ∑ j ∈ range k, e j)) =
      gaussianReal 0 (v * timeLimit (n + k)) := by
  refine map_eq_gaussianReal_of_tendsto (X := fun l e => 0 + ∑ j ∈ range l, e (k + j))
    (fun l => by fun_prop) (hΘ.sub (by fun_prop)) (h.mono fun e he => ?_)
    ((tendsto_time (n + k)).const_mul v) fun l => block_law n v k l 0
  refine (((tendsto_add_atTop_iff_nat k).2 he).sub_const (x + ∑ j ∈ range k, e j)).congr
    fun l => ?_
  rw [add_comm l k, sum_range_add, zero_add]
  ring



theorem integral_truncation_sq (hΘ : Measurable Θ)
    (h : ∀ᵐ e ∂innovationPath n v, Tendsto (fun k => x + ∑ j ∈ range k, e j) atTop (𝓝 (Θ e)))
    (k : ℕ) : ∫ e, (Θ e - (x + ∑ j ∈ range k, e j)) ^ 2 ∂innovationPath n v =
      v * timeLimit (n + k) := by
  have hm : Measurable fun e : ℕ → ℝ => Θ e - (x + ∑ j ∈ range k, e j) := hΘ.sub (by fun_prop)
  have h1 := integral_map (μ := innovationPath n v) hm.aemeasurable (f := fun z : ℝ => z ^ 2)
    (by fun_prop)
  rw [← h1, map_truncation hΘ h k, integral_sq_gaussianReal, NNReal.coe_mul]

 
theorem tendsto_integral_truncation_sq (hΘ : Measurable Θ)
    (h : ∀ᵐ e ∂innovationPath n v, Tendsto (fun k => x + ∑ j ∈ range k, e j) atTop (𝓝 (Θ e))) :
    Tendsto (fun k => ∫ e, (Θ e - (x + ∑ j ∈ range k, e j)) ^ 2 ∂innovationPath n v) atTop
      (𝓝 0) := by
  simp_rw [integral_truncation_sq hΘ h]
  have h2 := ((NNReal.continuous_coe.tendsto _).comp (tendsto_timeLimit n)).const_mul (v : ℝ)
  simpa only [NNReal.coe_zero, mul_zero, Function.comp_apply] using h2

end Series

end CovarianceLoss.PrintedSteps
