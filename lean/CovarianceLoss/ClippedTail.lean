import CovarianceLoss.ClippedRow
import CovarianceLoss.SpectralCollapse.SquareMartingale

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c : ℝ}

variable {G : ℝ} {Y : ℕ → Ω → ℝ}

structure Controlled (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (b : ℝ)
    (g : ℕ → ℝ) : Prop where
  process : BoundedMartingale μ ℱ Y (fun _ => b)
  energy : ∀ i, ∫ ω, (Y (i+1) ω - Y i ω) ^ 2 ∂μ ≤ g i

variable [IsProbabilityMeasure μ]

namespace Clock

theorem controlled (h : Clock μ ℱ S v b w g G) : Controlled μ ℱ S b g := by
  refine ⟨⟨(h.row 0).start, fun i => (h.row i).adapted i le_rfl, ?_,
    fun i => (h.row (i+1)).centred i (Nat.lt_succ_self _)⟩, ?_⟩
  · intro i
    simp only [Real.norm_eq_abs]
    exact (h.row (i+1)).bound i (Nat.lt_succ_self _)
  intro i
  rw [(h.row (i+1)).integral_variance (Nat.lt_succ_self i)]
  exact (integral_mono_ae ((h.row (i+1)).integrable_variance (Nat.lt_succ_self i))
    (integrable_const (g i)) (h.ceiling i)).trans (by simp)

theorem feedback_controlled (h : Clock μ ℱ S v b w g G) (hc : 0 ≤ c)
    (hy₀ : ∀ᵐ ω ∂μ, Y 0 ω = 0) (hY : ∀ i, StronglyMeasurable[ℱ i] (Y i))
    (hy : ∀ i, ∀ᵐ ω ∂μ, Y (i+1) ω - Y i ω = slope c (w i) (S i ω) * (S (i+1) ω - S i ω)) :
    Controlled μ ℱ Y b g := by
  have hd (i : ℕ) : ∀ᵐ ω ∂μ, |Y (i+1) ω - Y i ω| ≤ |S (i+1) ω - S i ω| := by
    filter_upwards [hy i] with ω hω
    obtain ⟨h₁,h₂⟩ := slope_mem hc (w i) (S i ω)
    rw [hω, abs_mul, abs_of_nonneg h₁]
    exact mul_le_of_le_one_left (abs_nonneg _) h₂
  have hm : BoundedMartingale μ ℱ Y (fun _ => b) := by
    refine ⟨hy₀, hY, ?_, ?_⟩
    · intro i
      simp only [Real.norm_eq_abs]
      filter_upwards [hd i, (h.row (i+1)).bound i (Nat.lt_succ_self _)] with ω h₁ h₂
      exact h₁.trans h₂
    intro i
    let f := fun ω => S (i+1) ω - S i ω
    let a := fun ω => slope c (w i) (S i ω)
    have hm : StronglyMeasurable[ℱ i] a :=
      (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_slope c (w i) x).continuousAt).comp_stronglyMeasurable
          ((h.row i).adapted i le_rfl)
    have ha : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ 1 := by
      refine ae_of_all _ fun ω => ?_
      obtain ⟨h₁,h₂⟩ := slope_mem hc (w i) (S i ω)
      rwa [Real.norm_eq_abs, abs_of_nonneg h₁]
    have hf : Integrable f μ :=
      ((h.row (i+1)).memLp_increment (Nat.lt_succ_self i) 1).integrable le_rfl
    have hi : Integrable (f • a) μ :=
      hf.smul_bdd _ (hm.mono (ℱ.le i)).aestronglyMeasurable ha
    have he : (fun ω => Y (i+1) ω - Y i ω) =ᵐ[μ] f • a := by
      filter_upwards [hy i] with ω hω
      rw [hω, Pi.smul_apply', smul_eq_mul, mul_comm]
    refine (condExp_congr_ae he).trans ((condExp_smul_of_aestronglyMeasurable_right hf hi
      hm.aestronglyMeasurable).trans ?_)
    filter_upwards [(h.row (i+1)).centred i (Nat.lt_succ_self _)] with ω hω
    change μ[f | ℱ i] ω = 0 at hω
    rw [Pi.smul_apply', hω, zero_smul, Pi.zero_apply]
  refine ⟨hm, fun i => le_trans ?_ (h.controlled.energy i)⟩
  refine integral_mono_ae (hm.memLp_increment i 2).integrable_sq
    (h.controlled.process.memLp_increment i 2).integrable_sq ?_
  filter_upwards [hd i] with ω hω
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2

theorem energy_antitone (h : Clock μ ℱ S v b w g G) (hy : Controlled μ ℱ Y b g) :
    Antitone (fun i => (∫ ω, ‖Y i ω‖ ^ 2 ∂μ) + w i) := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [hy.process.second_moment_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hy.energy i, h.step i]

theorem energy_le (h : Clock μ ℱ S v b w g G) (hy : Controlled μ ℱ Y b g) (i : ℕ) :
    ∫ ω, ‖Y i ω‖ ^ 2 ∂μ ≤ 1 := by
  have h0 : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂μ = 0 := integral_eq_zero_of_ae
    (hy.process.start.mono fun ω hω => by simp [hω])
  have hu := h.energy_antitone hy (Nat.zero_le i)
  simp only [h0, h.initial] at hu
  linarith [h.positive i]

theorem has_terminal (h : Clock μ ℱ S v b w g G) (hy : Controlled μ ℱ Y b g) :
    ∃ T : Ω → ℝ, MemLp T 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω))) ∧
      Tendsto (fun i => ∫ ω, (Y i ω - T ω) ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∀ j, ∫ ω, (Y j ω - T ω) ^ 2 ∂μ ≤ w j := by
  obtain ⟨T,hT,hclose,hae,hlim⟩ :=
    SpectralCollapse.exists_limit_of_integral_norm_sq_le hy.process.martingale
      (fun i => hy.process.memLp i 2) (h.energy_le hy)
  have he (i : ℕ) : ∫ ω, ‖Y i ω - T ω‖ ^ 2 ∂μ =
      ∫ ω, ‖T ω‖ ^ 2 ∂μ - ∫ ω, ‖Y i ω‖ ^ 2 ∂μ := by
    have hp := HilbertCoupling.squared_error (W := fun _ => (0 : ℝ)) (ℱ.le i) hT
      (hclose i) (memLp_const 0) stronglyMeasurable_const.aestronglyMeasurable
    simpa only [sub_zero, norm_sub_rev (T _) (Y i _)] using hp
  refine ⟨T, hT, hae, by simpa only [Real.norm_eq_abs, sq_abs] using hlim, fun j => ?_⟩
  have hp : ∫ ω, ‖T ω‖ ^ 2 ∂μ ≤ (∫ ω, ‖Y j ω‖ ^ 2 ∂μ) + w j := by
    have hl := tendsto_const_nhds (x := ∫ ω, ‖T ω‖ ^ 2 ∂μ) |>.sub hlim
    rw [sub_zero] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop j] with i hi
    have hh := h.energy_antitone hy hi
    simp only [he]
    linarith [h.positive i]
  have hh := (he j).trans_le (sub_le_iff_le_add'.mpr hp)
  simpa only [Real.norm_eq_abs, sq_abs] using hh

theorem tail_sq (h : Clock μ ℱ S v b w g G) (hy : Controlled μ ℱ Y b g)
    {T : Ω → ℝ} (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω))) (j : ℕ) :
    MemLp T 2 μ ∧ ∫ ω, (Y j ω - T ω) ^ 2 ∂μ ≤ w j := by
  obtain ⟨U,hU,hu,_,hbound⟩ := h.has_terminal hy
  have he : U =ᵐ[μ] T := by
    filter_upwards [ht, hu] with ω h₁ h₂
    exact tendsto_nhds_unique h₂ h₁
  refine ⟨hU.ae_eq he, le_trans (le_of_eq (integral_congr_ae ?_)) (hbound j)⟩
  filter_upwards [he] with ω hω
  rw [hω]

theorem tail_abs (h : Clock μ ℱ S v b w g G) (hy : Controlled μ ℱ Y b g)
    {T : Ω → ℝ} (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω))) (j : ℕ) :
    ∫ ω, |Y j ω - T ω| ∂μ ≤ √(w j) := by
  obtain ⟨hT,hb⟩ := h.tail_sq hy ht j
  exact integral_abs_le_sqrt ((hy.process.memLp j 2).sub hT) hb

theorem terminal_clip_le (h : Clock μ ℱ S v b w g G) (hc : 0 ≤ c)
    (hy₀ : ∀ᵐ ω ∂μ, Y 0 ω = 0) (hY : ∀ i, StronglyMeasurable[ℱ i] (Y i))
    (hy : ∀ i, ∀ᵐ ω ∂μ, Y (i+1) ω - Y i ω = slope c (w i) (S i ω) * (S (i+1) ω - S i ω))
    {L T : Ω → ℝ} (hl : ∀ᵐ ω ∂μ, Tendsto (fun i => S i ω) atTop (𝓝 (L ω)))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun i => Y i ω) atTop (𝓝 (T ω)))
    {ε : ℝ} (he : 0 < ε) (j : ℕ) (hj : ε ≤ w j) :
    ∫ ω, |T ω - clip c (L ω)| ∂μ ≤
      2 * b * (1 / √ε) + stepRate ε b G + 3 * √(w j) +
        (∫ ω, (∑ i ∈ range j, g i) - (∑ i ∈ range j, v i ω) ∂μ) * (1 / √ε) := by
  have hm := h.feedback_controlled hc hy₀ hY hy
  have hT := (h.tail_sq hm ht j).1
  have hL := (h.tail_sq h.controlled hl j).1
  have hSj := h.controlled.process.memLp j 2
  have hYj := hm.process.memLp j 2
  have hclip : Integrable (fun ω => clip c (S j ω)) μ := by
    refine Integrable.of_bound ((lipschitz_clip c).continuous.comp_aestronglyMeasurable
      hSj.aestronglyMeasurable) c (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (clip_mem hc (S j ω))
  have h₁ := ((hYj.sub hT).integrable one_le_two).abs
  have h₂ := ((hYj.integrable one_le_two).sub hclip).abs
  have h₃ := ((hSj.sub hL).integrable one_le_two).abs
  have hu := h₁.add h₂
  have hp (ω : Ω) : |T ω - clip c (L ω)| ≤
      |Y j ω - T ω| + |Y j ω - clip c (S j ω)| + |S j ω - L ω| := by
    have hx := (lipschitz_clip c).dist_le_mul (S j ω) (L ω)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hx
    have ha := abs_le.mp hx
    have hf := abs_le.mp (le_refl |Y j ω - T ω|)
    have hg := abs_le.mp (le_refl |Y j ω - clip c (S j ω)|)
    exact abs_le.mpr ⟨by linarith only [ha.1, hf.2, hg.1], by linarith only [ha.2, hf.1, hg.2]⟩
  refine (integral_mono_of_nonneg (ae_of_all μ fun _ => abs_nonneg _) (hu.add h₃)
    (ae_of_all μ hp)).trans ?_
  simp only [Pi.add_def, Pi.sub_def] at h₁ h₂ h₃ hu ⊢
  rw [integral_add hu h₃, integral_add h₁ h₂]
  linarith only [h.integral_clip_le hy₀ hy hc he j hj, h.tail_abs hm ht j, h.tail_abs h.controlled hl j]

end Clock

end CovarianceLoss.GaussianInterval.Clipped
