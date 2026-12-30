import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} {𝒰 m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω}



def AsymptoticField {m₀ : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (𝒰 : MeasurableSpace Ω) : Prop :=
  ∀ Y : Ω → ℝ, Integrable Y μ →
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y | 𝒢 n]) ω) atTop (𝓝 ((μ[Y | 𝒰]) ω))

variable [IsFiniteMeasure μ]

 
theorem asymptoticField_iSup (ℱ : Filtration ℕ m₀) :
    AsymptoticField μ (fun n => ℱ n) (⨆ n, ℱ n) := fun Y _ => tendsto_ae_condExp Y



theorem tendsto_condExp_zero_of_antitone (h𝒰 : 𝒰 ≤ m₀) {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hW : Integrable W μ) (hZ : ∀ n, AEStronglyMeasurable (Z n) μ)
    (h0 : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Z n ω) (hb : ∀ᵐ ω ∂μ, ∀ n, Z n ω ≤ W ω)
    (ha : ∀ᵐ ω ∂μ, Antitone fun n => Z n ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Z n | 𝒰]) ω) atTop (𝓝 0) := by
  have hn (n : ℕ) : ∀ᵐ ω ∂μ, ‖Z n ω‖ ≤ W ω := by
    filter_upwards [h0, hb] with ω h1 h2
    rw [Real.norm_of_nonneg (h1 n)]
    exact h2 n
  have hi (n : ℕ) : Integrable (Z n) μ := hW.mono' (hZ n) (hn n)
  refine tendsto_of_integral_tendsto_of_antitone (F := fun _ => 0)
    (fun n => integrable_condExp) (integrable_const 0) ?_ ?_ ?_
  · simp only [integral_condExp h𝒰]
    exact tendsto_integral_of_dominated_convergence W hZ hW hn hlim
  · have h : ∀ᵐ ω ∂μ, ∀ n, (μ[Z (n + 1) | 𝒰]) ω ≤ (μ[Z n | 𝒰]) ω :=
      ae_all_iff.2 fun n => condExp_mono (hi _) (hi _) (by
        filter_upwards [ha] with ω h using h (Nat.le_succ n))
    filter_upwards [h] with ω h using antitone_nat_of_succ_le h
  · exact ae_all_iff.2 fun n => condExp_nonneg (by filter_upwards [h0] with ω h using h n)

namespace AsymptoticField



theorem tendsto_condExp_abs (h : AsymptoticField μ 𝒢 𝒰) (h𝒰 : 𝒰 ≤ m₀) {Y : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hW : Integrable W μ) (hY : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hb : ∀ᵐ ω ∂μ, ∀ n, |Y n ω| ≤ W ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω' => |Y n ω'| | 𝒢 n]) ω) atTop (𝓝 0) := by
  set Z : ℕ → Ω → ℝ := fun m ω => ⨆ k, |Y (m + k) ω| with hZ
  have hbdd {ω : Ω} (hω : ∀ n, |Y n ω| ≤ W ω) (m : ℕ) :
      BddAbove (Set.range fun k => |Y (m + k) ω|) :=
    ⟨W ω, by rintro _ ⟨k, rfl⟩; exact hω _⟩
  have hZm (m : ℕ) : AEStronglyMeasurable (Z m) μ :=
    (AEMeasurable.iSup fun k => (hY (m + k)).norm.aemeasurable).aestronglyMeasurable
  have hZW : ∀ᵐ ω ∂μ, ∀ m, Z m ω ≤ W ω := by
    filter_upwards [hb] with ω hω m using ciSup_le fun k => hω _
  have hYZ : ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → |Y n ω| ≤ Z m ω := by
    filter_upwards [hb] with ω hω m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact le_ciSup (hbdd hω m) k
  have hZ0 : ∀ᵐ ω ∂μ, ∀ m, 0 ≤ Z m ω := by
    filter_upwards [hYZ] with ω hω m using (abs_nonneg _).trans (hω m m le_rfl)
  have hZa : ∀ᵐ ω ∂μ, Antitone fun m => Z m ω := by
    filter_upwards [hYZ] with ω hω m n hmn
    exact ciSup_le fun k => hω m _ (hmn.trans (Nat.le_add_right n k))
  have hZl : ∀ᵐ ω ∂μ, Tendsto (fun m => Z m ω) atTop (𝓝 0) := by
    filter_upwards [hlim, hZ0] with ω hω h0
    rw [Metric.tendsto_atTop] at hω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hω (ε / 2) (by positivity)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
    refine lt_of_le_of_lt (ciSup_le fun k => ?_) (half_lt_self hε)
    have h1 := hN (m + k) (hm.trans (Nat.le_add_right m k))
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le
  have hZi (m : ℕ) : Integrable (Z m) μ := hW.mono' (hZm m) (by
    filter_upwards [hZ0, hZW] with ω h1 h2
    rw [Real.norm_of_nonneg (h1 m)]
    exact h2 m)
  have hYi (n : ℕ) : Integrable (fun ω => |Y n ω|) μ := hW.mono' (hY n).norm (by
    filter_upwards [hb] with ω h1
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact h1 n)
  have h1 : ∀ᵐ ω ∂μ, ∀ m, Tendsto (fun n => (μ[Z m | 𝒢 n]) ω) atTop (𝓝 ((μ[Z m | 𝒰]) ω)) :=
    ae_all_iff.2 fun m => h (Z m) (hZi m)
  have h2 : ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → (μ[fun ω' => |Y n ω'| | 𝒢 n]) ω ≤ (μ[Z m | 𝒢 n]) ω := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hmn : m ≤ n
    · filter_upwards [condExp_mono (m := 𝒢 n) (hYi n) (hZi m) (by
        filter_upwards [hYZ] with ω hω using hω m n hmn)] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ h' => (hmn h').elim
  have h3 : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ (μ[fun ω' => |Y n ω'| | 𝒢 n]) ω :=
    ae_all_iff.2 fun n => condExp_nonneg (ae_of_all _ fun ω => abs_nonneg _)
  filter_upwards [h1, h2, h3, tendsto_condExp_zero_of_antitone h𝒰 hW hZm hZ0 hZW hZa hZl]
    with ω h1 h2 h3 h4
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (h4.eventually (gt_mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 m).eventually (gt_mem_nhds hm))
  refine ⟨max m N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h3 n)]
  exact (h2 m n (le_of_max_le_left hn)).trans_lt (hN n (le_of_max_le_right hn))



theorem tendsto_condExp_norm_on (h : AsymptoticField μ 𝒢 𝒰) (h𝒰 : 𝒰 ≤ m₀) {E : Type*}
    [NormedAddCommGroup E] {Y : ℕ → Ω → E} {W : Ω → ℝ} (hW : Integrable W μ)
    (hY : ∀ n, AEStronglyMeasurable (Y n) μ) (hb : ∀ᵐ ω ∂μ, ∀ n, ‖Y n ω‖ ≤ W ω) {A : Set Ω}
    (hA : MeasurableSet[𝒰] A)
    (hlim : ∀ᵐ ω ∂μ, ω ∈ A → Tendsto (fun n => Y n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ω ∈ A → Tendsto (fun n => (μ[fun ω' => ‖Y n ω'‖ | 𝒢 n]) ω) atTop (𝓝 0) := by
  have hA₀ : MeasurableSet A := h𝒰 _ hA
  set Y₁ : ℕ → Ω → ℝ := fun n => A.indicator fun ω => ‖Y n ω‖ with hY₁
  set W₁ : Ω → ℝ := Aᶜ.indicator W with hW₁
  have hY₁A {ω : Ω} (hω : ω ∈ A) (n : ℕ) : Y₁ n ω = ‖Y n ω‖ := Set.indicator_of_mem hω _
  have hY₁N {ω : Ω} (hω : ω ∉ A) (n : ℕ) : Y₁ n ω = 0 := Set.indicator_of_notMem hω _
  have hW₁A {ω : Ω} (hω : ω ∈ A) : W₁ ω = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω) _
  have hW₁N {ω : Ω} (hω : ω ∉ A) : W₁ ω = W ω := Set.indicator_of_mem (Set.mem_compl hω) _
  have hWi : Integrable W₁ μ := hW.indicator hA₀.compl
  have hYm (n : ℕ) : AEStronglyMeasurable (Y₁ n) μ := (hY n).norm.indicator hA₀
  have hY0 (n : ℕ) (ω : Ω) : 0 ≤ Y₁ n ω := Set.indicator_nonneg (fun _ _ => norm_nonneg _) ω
  have hYb : ∀ᵐ ω ∂μ, ∀ n, |Y₁ n ω| ≤ W ω := by
    filter_upwards [hb] with ω hω n
    rw [abs_of_nonneg (hY0 n ω)]
    exact (Set.indicator_le_self' (fun _ _ => norm_nonneg _) ω).trans (hω n)
  have hYl : ∀ᵐ ω ∂μ, Tendsto (fun n => Y₁ n ω) atTop (𝓝 0) := by
    filter_upwards [hlim] with ω hω
    by_cases hωA : ω ∈ A
    · simpa only [hY₁A hωA, norm_zero] using (hω hωA).norm
    · simp only [hY₁N hωA, tendsto_const_nhds]
  have hY₁i (n : ℕ) : Integrable (Y₁ n) μ := hW.mono' (hYm n) (by
    filter_upwards [hYb] with ω hω using hω n)
  have hYi (n : ℕ) : Integrable (fun ω => ‖Y n ω‖) μ := hW.mono' (hY n).norm (by
    filter_upwards [hb] with ω h1
    rw [norm_norm]
    exact h1 n)
  have h1 := h.tendsto_condExp_abs h𝒰 hW hYm hYb hYl
  have h2 := h W₁ hWi
  have h3 : ∀ᵐ ω ∂μ, ω ∈ A → (μ[W₁ | 𝒰]) ω = 0 := by
    filter_upwards [condExp_indicator (m := 𝒰) hW hA.compl] with ω hω hωA
    rw [hω, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hωA)]
  have h4 : ∀ᵐ ω ∂μ, ∀ n, (μ[fun ω' => ‖Y n ω'‖ | 𝒢 n]) ω ≤
      (μ[fun ω' => |Y₁ n ω'| | 𝒢 n]) ω + (μ[W₁ | 𝒢 n]) ω := by
    refine ae_all_iff.2 fun n => ?_
    have h5 : (fun ω => ‖Y n ω‖) ≤ᵐ[μ] (fun ω => |Y₁ n ω|) + W₁ := by
      filter_upwards [hb] with ω hω
      rw [Pi.add_apply, abs_of_nonneg (hY0 n ω)]
      by_cases hωA : ω ∈ A
      · rw [hY₁A hωA, hW₁A hωA, add_zero]
      · rw [hY₁N hωA, hW₁N hωA, zero_add]
        exact hω n
    filter_upwards [condExp_mono (m := 𝒢 n) (hYi n) ((hY₁i n).abs.add hWi) h5,
      condExp_add (hY₁i n).abs hWi (𝒢 n)] with ω h6 h7
    rw [h7] at h6
    exact h6
  have h5 : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ (μ[fun ω' => ‖Y n ω'‖ | 𝒢 n]) ω :=
    ae_all_iff.2 fun n => condExp_nonneg (ae_of_all _ fun ω => norm_nonneg _)
  filter_upwards [h1, h2, h3, h4, h5] with ω h1 h2 h3 h4 h5 hωA
  have h6 := h1.add h2
  rw [h3 hωA, add_zero] at h6
  exact squeeze_zero h5 h4 h6

 
theorem tendsto_condExp_zero_on (h : AsymptoticField μ 𝒢 𝒰) (h𝒰 : 𝒰 ≤ m₀) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ℕ → Ω → E} {W : Ω → ℝ}
    (hW : Integrable W μ) (hY : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hb : ∀ᵐ ω ∂μ, ∀ n, ‖Y n ω‖ ≤ W ω) {A : Set Ω} (hA : MeasurableSet[𝒰] A)
    (hlim : ∀ᵐ ω ∂μ, ω ∈ A → Tendsto (fun n => Y n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ω ∈ A → Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 0) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ n, ‖(μ[Y n | 𝒢 n]) ω‖ ≤ (μ[fun ω' => ‖Y n ω'‖ | 𝒢 n]) ω :=
    ae_all_iff.2 fun n => norm_condExp_le (Y n)
  filter_upwards [h1, h.tendsto_condExp_norm_on h𝒰 hW hY hb hA hlim] with ω h1 h2 hωA
  exact squeeze_zero_norm h1 (h2 hωA)



theorem tendsto_condExp (h : AsymptoticField μ 𝒢 𝒰) (h𝒰 : 𝒰 ≤ m₀) {Y : ℕ → Ω → ℝ} {Y' W : Ω → ℝ}
    (hW : Integrable W μ) (hY : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hb : ∀ᵐ ω ∂μ, ∀ n, |Y n ω| ≤ W ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 ((μ[Y' | 𝒰]) ω)) := by
  have hY'm : AEStronglyMeasurable Y' μ := aestronglyMeasurable_of_tendsto_ae atTop hY hlim
  have hY'b : ∀ᵐ ω ∂μ, |Y' ω| ≤ W ω := by
    filter_upwards [hb, hlim] with ω h1 h2 using le_of_tendsto' h2.abs h1
  have hY'i : Integrable Y' μ := hW.mono' hY'm hY'b
  have hYi (n : ℕ) : Integrable (Y n) μ := hW.mono' (hY n) (by
    filter_upwards [hb] with ω hω using hω n)
  have h1 := h.tendsto_condExp_zero_on h𝒰 (Y := fun n => Y n - Y') (hW.add hW)
    (fun n => (hY n).sub hY'm) (by
      filter_upwards [hb, hY'b] with ω h2 h3 n
      exact (norm_sub_le _ _).trans (add_le_add (h2 n) h3)) (A := Set.univ) MeasurableSet.univ (by
      filter_upwards [hlim] with ω hω _
      simpa using hω.sub_const (Y' ω))
  have h2 : ∀ᵐ ω ∂μ, ∀ n, (μ[Y n - Y' | 𝒢 n]) ω = (μ[Y n | 𝒢 n]) ω - (μ[Y' | 𝒢 n]) ω :=
    ae_all_iff.2 fun n => condExp_sub (hYi n) hY'i (𝒢 n)
  filter_upwards [h1, h2, h Y' hY'i] with ω h1 h2 h3
  have h4 := (h1 (Set.mem_univ ω)).add h3
  rw [zero_add] at h4
  exact h4.congr fun n => by rw [h2 n]; ring

end AsymptoticField

end CovarianceLoss.GaussianInterval
