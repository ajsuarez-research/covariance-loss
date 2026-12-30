import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]



theorem ae_tendsto_condExp_of_antitone (ℱ : Filtration ℕ m₀) {Z : ℕ → Ω → ℝ} {C : ℝ}
    (hZm : ∀ n, Measurable (Z n)) (h0 : ∀ n ω, 0 ≤ Z n ω) (hC : ∀ n ω, Z n ω ≤ C)
    (ha : ∀ m n, m ≤ n → ∀ ω, Z n ω ≤ Z m ω)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Z n | ℱ n]) ω) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (Z n) μ :=
    Integrable.of_bound (hZm n).aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (h0 n ω)]
      exact hC n ω)
  have h1 : ∀ᵐ ω ∂μ, ∀ m, Tendsto (fun n => (μ[Z m | ℱ n]) ω) atTop
      (𝓝 ((μ[Z m | ⨆ n, ℱ n]) ω)) :=
    ae_all_iff.2 fun m => tendsto_ae_condExp (Z m)
  have h2 : ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → (μ[Z n | ℱ n]) ω ≤ (μ[Z m | ℱ n]) ω := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases h : m ≤ n
    · filter_upwards [condExp_mono (m := ℱ n) (hi n) (hi m) (ae_of_all _ (ha m n h))] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ h' => (h h').elim
  have h3 : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ (μ[Z n | ℱ n]) ω :=
    ae_all_iff.2 fun n => condExp_nonneg (ae_of_all _ (h0 n))
  have h4 : Tendsto (fun m => ∫ ω, Z m ω ∂μ) atTop (𝓝 0) := by
    have h5 := tendsto_integral_of_dominated_convergence (F := Z) (f := fun _ => 0)
      (fun _ => C) (fun n => (hZm n).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h0 n ω)]
        exact hC n ω) hZ
    rwa [integral_zero] at h5
  have h6 (j : ℕ) : ∀ᵐ ω ∂μ, ∃ m, (μ[Z m | ⨆ n, ℱ n]) ω < ((j : ℝ) + 1)⁻¹ := by
    have hj : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨S, hS⟩ : ∃ S : Set Ω, S = {ω | ∀ m, ((j : ℝ) + 1)⁻¹ ≤ (μ[Z m | ⨆ n, ℱ n]) ω} :=
      ⟨_, rfl⟩
    have h7 (m : ℕ) : ((j : ℝ) + 1)⁻¹ * μ.real S ≤ ∫ ω, Z m ω ∂μ := by
      have h8 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := μ[Z m | ⨆ n, ℱ n])
        (condExp_nonneg (ae_of_all _ (h0 m))) integrable_condExp ((j : ℝ) + 1)⁻¹
      rw [integral_condExp (iSup_le ℱ.le)] at h8
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hj.le) h8
      rw [hS]
      exact fun ω hω => hω m
    have h8 : μ.real S = 0 := by
      have h9 := ge_of_tendsto' h4 h7
      have h10 : 0 ≤ μ.real S := measureReal_nonneg
      by_contra h11
      have h12 : 0 < ((j : ℝ) + 1)⁻¹ * μ.real S := mul_pos hj (lt_of_le_of_ne h10 (Ne.symm h11))
      linarith
    have h9 : μ S = 0 := (measureReal_eq_zero_iff).1 h8
    refine measure_mono_null ?_ h9
    intro ω hω
    rw [hS]
    intro m
    by_contra h10
    exact hω ⟨m, not_le.1 h10⟩
  filter_upwards [h1, h2, h3, ae_all_iff.2 h6] with ω h1 h2 h3 h6
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h6 j
  rw [one_div] at hj
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 m).eventually (gt_mem_nhds (hm.trans hj)))
  refine ⟨max m N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h3 n)]
  exact (h2 m n (le_of_max_le_left hn)).trans_lt (hN n (le_of_max_le_right hn))



theorem ae_tendsto_condExp_of_tendsto (ℱ : Filtration ℕ m₀) {U : ℕ → Ω → ℝ} {V : Ω → ℝ} {C : ℝ}
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V) (hUC : ∀ n ω, |U n ω| ≤ C)
    (hVC : ∀ ω, |V ω| ≤ C) (h : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[U n | ℱ n]) ω) atTop (𝓝 ((μ[V | ⨆ n, ℱ n]) ω)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → Ω → ℝ, Z = fun n ω => ⨆ k, |U (n + k) ω - V ω| := ⟨_, rfl⟩
  have h2 (n : ℕ) (ω : Ω) : |U n ω - V ω| ≤ 2 * C := by
    have h3 := abs_sub (U n ω) (V ω)
    linarith [hUC n ω, hVC ω]
  have hbdd (n : ℕ) (ω : Ω) : BddAbove (Set.range fun k => |U (n + k) ω - V ω|) :=
    ⟨2 * C, by
      rintro _ ⟨k, rfl⟩
      exact h2 _ ω⟩
  have hle (n k : ℕ) (ω : Ω) : |U (n + k) ω - V ω| ≤ Z n ω := by
    rw [hZ]
    exact le_ciSup (hbdd n ω) k
  have hZm (n : ℕ) : Measurable (Z n) := by
    rw [hZ]
    exact Measurable.iSup fun k => ((hU _).sub hV).norm
  have hZ0 (n : ℕ) (ω : Ω) : 0 ≤ Z n ω := (abs_nonneg _).trans (hle n 0 ω)
  have hZC (n : ℕ) (ω : Ω) : Z n ω ≤ 2 * C := by
    rw [hZ]
    exact ciSup_le fun k => h2 _ ω
  have hZa (m n : ℕ) (hmn : m ≤ n) (ω : Ω) : Z n ω ≤ Z m ω := by
    rw [show Z n ω = ⨆ k, |U (n + k) ω - V ω| by rw [hZ]]
    refine ciSup_le fun k => ?_
    rw [show n + k = m + (n - m + k) by omega]
    exact hle m _ ω
  have hZt : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
    filter_upwards [h] with ω hω
    rw [Metric.tendsto_atTop] at hω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hω (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ0 n ω)]
    refine lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)
    rw [hZ]
    refine ciSup_le fun k => ?_
    have h3 := hN (n + k) (by omega)
    rw [Real.dist_eq] at h3
    exact h3.le
  have hib {W : Ω → ℝ} {D : ℝ} (hW : Measurable W) (hD : ∀ ω, |W ω| ≤ D) : Integrable W μ :=
    Integrable.of_bound hW.aestronglyMeasurable D (ae_of_all _ hD)
  have hUi (n : ℕ) : Integrable (U n) μ := hib (hU n) (hUC n)
  have hVi : Integrable V μ := hib hV hVC
  have hZi (n : ℕ) : Integrable (Z n) μ := hib (hZm n) fun ω => by
    rw [abs_of_nonneg (hZ0 n ω)]
    exact hZC n ω
  have h3 : ∀ᵐ ω ∂μ, ∀ n, |(μ[U n | ℱ n]) ω - (μ[V | ℱ n]) ω| ≤ (μ[Z n | ℱ n]) ω := by
    refine ae_all_iff.2 fun n => ?_
    have h4 : (fun ω => U n ω - V ω) ≤ᵐ[μ] Z n := ae_of_all _ fun ω =>
      (le_abs_self _).trans (hle n 0 ω)
    have h5 : (fun ω => V ω - U n ω) ≤ᵐ[μ] Z n := ae_of_all _ fun ω => by
      have h6 := hle n 0 ω
      rw [abs_sub_comm] at h6
      exact (le_abs_self _).trans h6
    filter_upwards [condExp_mono (m := ℱ n) ((hUi n).sub hVi) (hZi n) h4,
      condExp_mono (m := ℱ n) (hVi.sub (hUi n)) (hZi n) h5, condExp_sub (hUi n) hVi (ℱ n),
      condExp_sub hVi (hUi n) (ℱ n)] with ω h6 h7 h8 h9
    rw [Pi.sub_apply] at h8 h9
    rw [abs_le]
    constructor
    · have h10 := h9.symm.le.trans h7
      linarith
    · exact h8.symm.le.trans h6
  filter_upwards [h3, tendsto_ae_condExp (μ := μ) (ℱ := ℱ) V,
    ae_tendsto_condExp_of_antitone ℱ hZm hZ0 hZC hZa hZt] with ω h3 h4 h5
  have h6 : Tendsto (fun n => (μ[U n | ℱ n]) ω - (μ[V | ℱ n]) ω) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => h3 n) h5
  have h7 := h6.add h4
  rw [zero_add] at h7
  exact h7.congr fun n => by ring

end CovarianceLoss.Intervention
