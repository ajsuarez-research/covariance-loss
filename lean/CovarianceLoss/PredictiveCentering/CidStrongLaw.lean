import CovarianceLoss.DirectPosterior.HarmonicOccupation
import CovarianceLoss.DirectPosterior.LaterDraws
import CovarianceLoss.ExternalLimit.LindebergRow
import CovarianceLoss.PredictiveCentering.PrintedTheorem






























namespace CovarianceLoss.PredictiveCentering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.DirectPosterior CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

section General

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀} {X : ℕ → Ω → E} {f : E → ℝ}





theorem IsCidFor.exists_limit (h : IsCidFor μ 𝒢 X) (hf : Measurable f)
    (hfi : Integrable (fun ω => f (X 0 ω)) μ) :
    ∃ V : Ω → ℝ, Integrable V μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) | 𝒢 n]) ω) atTop (𝓝 (V ω))) ∧
      Tendsto (fun n => eLpNorm (μ[fun ω => f (X n ω) | 𝒢 n] - V) 1 μ) atTop (𝓝 0) ∧
      ∀ n, μ[V | 𝒢 n] =ᵐ[μ] μ[fun ω => f (X n ω) | 𝒢 n] := by
  have h1 := h.comp hf
  obtain ⟨V, hVi, hV, hL, hc⟩ :=
    h1.exists_limit fun n => (h1.identDistrib n).integrable_iff.2 hfi
  exact ⟨V, hVi, hV, hL, fun n => (hc n).symm⟩

 
noncomputable def centredSum (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → E) (f : E → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, (f (X i ω) - (μ[fun ω => f (X i ω) | 𝒢 i]) ω)

omit [IsProbabilityMeasure μ] in
theorem integrable_comp_of_bound (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n)) (hf : Measurable f)
    [IsFiniteMeasure μ] {C : ℝ} (hC : ∀ x, |f x| ≤ C) (k : ℕ) :
    Integrable (fun ω => f (X k ω)) μ :=
  Integrable.of_bound (hf.comp ((hX k).mono (𝒢.le _) le_rfl)).aestronglyMeasurable C
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hC (X k ω))



theorem boundedMartingale_centredSum (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n)) (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    BoundedMartingale μ 𝒢 (centredSum μ 𝒢 X f) fun _ => 2 * C where
  start := ae_of_all _ fun ω => by simp [centredSum]
  adapted k := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have hik : i + 1 ≤ k := Nat.succ_le_of_lt (mem_range.1 hi)
    exact ((hf.comp (hX i)).stronglyMeasurable.mono (𝒢.mono hik)).sub
      (stronglyMeasurable_condExp.mono (𝒢.mono (Nat.le_of_succ_le hik)))
  bound k := by
    filter_upwards [ExternalLimit.abs_condExp_le_of_abs_le (𝒢.le k)
      (integrable_comp_of_bound hX hf hC k) (ae_of_all _ fun ω => hC (X k ω))] with ω hω
    simp only [centredSum, sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs]
    calc |f (X k ω) - (μ[fun ω => f (X k ω) | 𝒢 k]) ω|
        ≤ |f (X k ω)| + |(μ[fun ω => f (X k ω) | 𝒢 k]) ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC _) hω
      _ = 2 * C := by ring
  centred k := by
    have hi := integrable_comp_of_bound (μ := μ) hX hf hC k
    have he : (fun ω => centredSum μ 𝒢 X f (k + 1) ω - centredSum μ 𝒢 X f k ω) =
        (fun ω => f (X k ω)) - μ[fun ω => f (X k ω) | 𝒢 k] := by
      funext ω
      simp only [centredSum, sum_range_succ, add_sub_cancel_left, Pi.sub_apply]
    have h1 : μ[(fun ω => f (X k ω)) - μ[fun ω => f (X k ω) | 𝒢 k] | 𝒢 k] =ᵐ[μ]
        μ[fun ω => f (X k ω) | 𝒢 k] - μ[μ[fun ω => f (X k ω) | 𝒢 k] | 𝒢 k] :=
      condExp_sub hi integrable_condExp (𝒢 k)
    rw [condExp_of_stronglyMeasurable (𝒢.le k) stronglyMeasurable_condExp integrable_condExp,
      sub_self] at h1
    rw [he]
    exact h1



theorem ae_tendsto_average_of_adapted (hX : ∀ n, Measurable[𝒢 (n + 1)] (X n)) (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {V : Ω → ℝ}
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) | 𝒢 n]) ω) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω)) atTop (𝓝 (V ω)) := by
  filter_upwards [(ae_average_of_series (boundedMartingale_centredSum hX hf hC)).2, hV]
    with ω h1 h2
  have h3 := h1.add h2.cesaro_smul
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  simp only [centredSum, smul_eq_mul, sum_sub_distrib]
  ring

omit [IsProbabilityMeasure μ] in
 
theorem tendsto_integral_abs_average [IsFiniteMeasure μ] (hX : ∀ n, Measurable (X n))
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {V : Ω → ℝ}
    (hVm : AEStronglyMeasurable V μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω)) atTop
      (𝓝 (V ω))) :
    Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) - V ω| ∂μ) atTop
      (𝓝 0) := by
  have hb (n : ℕ) (ω : Ω) : |(n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω)| ≤ |C| := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h1 : |∑ i ∈ range n, f (X i ω)| ≤ n * C :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hC (X i ω)).trans_eq (by simp))
      rw [abs_mul, abs_inv, abs_of_pos hn']
      calc (n : ℝ)⁻¹ * |∑ i ∈ range n, f (X i ω)| ≤ (n : ℝ)⁻¹ * (n * C) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn'.le)
        _ = C := by field_simp
        _ ≤ |C| := le_abs_self C
  have hV : ∀ᵐ ω ∂μ, |V ω| ≤ |C| := by
    filter_upwards [h] with ω hω
    exact le_of_tendsto' hω.abs fun n => hb n ω
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ω => |(n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) - V ω|) μ :=
    ((((Finset.measurable_fun_sum _ fun i _ => hf.comp (hX i)).const_mul
      _).aestronglyMeasurable).sub hVm).norm
  have h2 := tendsto_integral_of_dominated_convergence (fun _ => |C| + |C|) hm
    (integrable_const _) (fun n => by
      filter_upwards [hV] with ω hω
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hb n ω) hω))
    (by
      filter_upwards [h] with ω hω
      simpa using (hω.sub_const (V ω)).abs)
  simpa using h2




theorem IsCidFor.exists_limit_average (h : IsCidFor μ 𝒢 X) (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∃ V : Ω → ℝ, Integrable V μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) | 𝒢 n]) ω) atTop (𝓝 (V ω))) ∧
      Tendsto (fun n => eLpNorm (μ[fun ω => f (X n ω) | 𝒢 n] - V) 1 μ) atTop (𝓝 0) ∧
      (∀ n, μ[V | 𝒢 n] =ᵐ[μ] μ[fun ω => f (X n ω) | 𝒢 n]) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω)) atTop
        (𝓝 (V ω))) ∧
      Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) - V ω| ∂μ) atTop
        (𝓝 0) := by
  obtain ⟨V, hVi, hV, hL, hc⟩ :=
    h.exists_limit hf (integrable_comp_of_bound h.adapted hf hC 0)
  have ha := ae_tendsto_average_of_adapted h.adapted hf hC hV
  exact ⟨V, hVi, hV, hL, hc, ha, tendsto_integral_abs_average
    (fun n => (h.adapted n).mono (𝒢.le _) le_rfl) hf hC hVi.aestronglyMeasurable ha⟩

end General

section Continuation

universe u

variable {S E : Type u} [MeasurableSpace S] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {q : (k : ℕ) → Kernel (History S E k) E} [∀ k, IsMarkovKernel (q k)]




theorem _root_.CovarianceLoss.DirectPosterior.IsCid.isCidFor (h : IsCid q) (x : S) :
    IsCidFor (continuation q x) (futureFiltration E x) fun k (y : ℕ → E) => y k where
  adapted n := by
    have hg : Measurable fun z : History S E (n + 1) => z.2 (Fin.last n) :=
      (measurable_pi_apply _).comp measurable_snd
    exact hg.comp (comap_measurable (withStart x (n + 1)))
  same_mean f hf hC n j := by
    obtain ⟨C, hC⟩ := hC
    have hi : Integrable f (q 0 (start x)) :=
      Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun e => by simpa only [Real.norm_eq_abs] using hC e)
    exact (h.condExp_draw x hf.stronglyMeasurable hi (Nat.le_add_right n j)).trans
      (h.condExp_draw x hf.stronglyMeasurable hi le_rfl).symm




theorem _root_.CovarianceLoss.DirectPosterior.IsCid.exists_limit_average (h : IsCid q) (x : S)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ e, |f e| ≤ C) :
    ∃ V : (ℕ → E) → ℝ, Integrable V (continuation q x) ∧
      (∀ᵐ y ∂continuation q x, Tendsto (fun k => featureMean q f x k y) atTop (𝓝 (V y))) ∧
      Tendsto (fun k => eLpNorm (featureMean q f x k - V) 1 (continuation q x)) atTop (𝓝 0) ∧
      (∀ k, (continuation q x)[V | futureFiltration E x k]
        =ᵐ[continuation q x] featureMean q f x k) ∧
      (∀ᵐ y ∂continuation q x, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, f (y i))
        atTop (𝓝 (V y))) ∧
      Tendsto (fun n : ℕ => ∫ y, |(n : ℝ)⁻¹ * ∑ i ∈ range n, f (y i) - V y|
        ∂continuation q x) atTop (𝓝 0) := by
  have hi : Integrable f (q 0 (start x)) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun e => by simpa only [Real.norm_eq_abs] using hC e)
  have hk (k : ℕ) := h.condExp_draw x hf.stronglyMeasurable hi (le_refl k)
  obtain ⟨V, hVi, hV, hL, hc, ha, hl⟩ := (h.isCidFor x).exists_limit_average hf hC
  refine ⟨V, hVi, ?_, ?_, fun k => (hc k).trans (hk k), ha, hl⟩
  · filter_upwards [hV, ae_all_iff.2 hk] with y h1 h2
    exact h1.congr h2
  · refine hL.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hk k] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, hy]

end Continuation

section Harmonic

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {n : ℕ}




theorem _root_.CovarianceLoss.GaussianInterval.HarmonicRule.exists_limit_average
    (hn : 0 ≤ a + n) (x : Fin n → E) {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ e, |f e| ≤ C) :
    ∃ V : (ℕ → E) → ℝ, Integrable V (continuation (R.future n) x) ∧
      (∀ᵐ y ∂continuation (R.future n) x,
        Tendsto (fun k => featureMean (R.future n) f x k y) atTop (𝓝 (V y))) ∧
      Tendsto (fun k => eLpNorm (featureMean (R.future n) f x k - V) 1
        (continuation (R.future n) x)) atTop (𝓝 0) ∧
      (∀ k, (continuation (R.future n) x)[V | futureFiltration E x k]
        =ᵐ[continuation (R.future n) x] featureMean (R.future n) f x k) ∧
      (∀ᵐ y ∂continuation (R.future n) x,
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ range N, f (y i)) atTop (𝓝 (V y))) ∧
      Tendsto (fun N : ℕ => ∫ y, |(N : ℝ)⁻¹ * ∑ i ∈ range N, f (y i) - V y|
        ∂continuation (R.future n) x) atTop (𝓝 0) :=
  (harmonic_isCid R hn).exists_limit_average x hf hC

end Harmonic

end CovarianceLoss.PredictiveCentering
