import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Martingale.Convergence












namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section Density

variable {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {P Q : Measure Ω}

 
noncomputable def density (P Q : Measure Ω) (ω : Ω) : ℝ := (P.rnDeriv Q ω).toReal

theorem density_nonneg (ω : Ω) : 0 ≤ density P Q ω := ENNReal.toReal_nonneg

theorem measurable_density : Measurable (density P Q) :=
  (Measure.measurable_rnDeriv P Q).ennreal_toReal

theorem integrable_density [IsFiniteMeasure P] : Integrable (density P Q) Q :=
  Measure.integrable_toReal_rnDeriv

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem integral_density_mul (hPQ : P ≪ Q) (g : Ω → ℝ) :
    ∫ ω, density P Q ω * g ω ∂Q = ∫ ω, g ω ∂P :=
  integral_rnDeriv_smul hPQ

theorem integrable_density_mul_iff (hPQ : P ≪ Q) {g : Ω → ℝ} :
    Integrable (fun ω => density P Q ω * g ω) Q ↔ Integrable g P :=
  integrable_rnDeriv_smul_iff hPQ

 
theorem condExp_density_mul (hm : m ≤ m₀) (hPQ : P ≪ Q) {X : Ω → ℝ} (hX : Integrable X P) :
    (fun ω => (Q[density P Q | m]) ω * (P[X | m]) ω) =ᵐ[Q]
      Q[fun ω => density P Q ω * X ω | m] := by
  have h1 : Integrable (fun ω => density P Q ω * (P[X | m]) ω) Q :=
    (integrable_density_mul_iff hPQ).2 integrable_condExp
  have h2 : Q[fun ω => density P Q ω * (P[X | m]) ω | m] =ᵐ[Q]
      fun ω => (Q[density P Q | m]) ω * (P[X | m]) ω :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp h1 integrable_density
  refine h2.symm.trans (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_density_mul_iff hPQ).2 hX) (fun s _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable)
  rw [setIntegral_condExp hm h1 hs]
  exact (setIntegral_rnDeriv_smul hPQ (hm s hs)).trans ((setIntegral_condExp hm hX hs).trans
    (setIntegral_rnDeriv_smul hPQ (hm s hs)).symm)

theorem stronglyMeasurable_iSup_abs_sub [Countable ι] {g h : ι → Ω → ℝ}
    (hg : ∀ i, StronglyMeasurable (g i)) (hh : ∀ i, StronglyMeasurable (h i)) :
    StronglyMeasurable fun ω => ⨆ i, |g i ω - h i ω| :=
  (Measurable.iSup fun i =>
    measurable_abs.comp ((hg i).sub (hh i)).measurable).stronglyMeasurable

variable [Countable ι] {W : ι → Ω → ℝ} {V : Ω → ℝ} {b : ℝ}

omit [IsFiniteMeasure Q] in


theorem ae_abs_condExp_le_all (hb : ∀ i ω, |W i ω| ≤ b) : ∀ᵐ ω ∂Q, ∀ i, |(Q[W i | m]) ω| ≤ b :=
  ae_all_iff.2 fun i => ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all Q (hb i))

omit [IsFiniteMeasure P] [IsFiniteMeasure Q] in
theorem ae_iSup_abs_sub_le (hPQ : P ≪ Q) (hb : ∀ i ω, |W i ω| ≤ b) :
    ∀ᵐ ω ∂P, ∀ i, |(P[W i | m]) ω - (Q[W i | m]) ω| ≤ 2 * b := by
  filter_upwards [ae_abs_condExp_le_all (Q := P) (m := m) hb,
    hPQ.ae_le (ae_abs_condExp_le_all (Q := Q) (m := m) hb)] with ω h1 h2 i
  exact (abs_sub _ _).trans (by linarith [h1 i, h2 i])

variable [Nonempty ι]



theorem integral_iSup_condExp_sub_le (hm : m ≤ m₀) (hPQ : P ≪ Q) (hW : ∀ i, Measurable (W i))
    (hV : Measurable V) (hWV : ∀ i ω, |W i ω| ≤ V ω) (hVb : ∀ ω, V ω ≤ b) :
    ∫ ω, ⨆ i, |(P[W i | m]) ω - (Q[W i | m]) ω| ∂P ≤
      ∫ ω, |density P Q ω - (Q[density P Q | m]) ω| * V ω ∂Q := by
  set f := density P Q
  set fn := Q[f | m] with hfn
  set h : Ω → ℝ := fun ω => ⨆ i, |(P[W i | m]) ω - (Q[W i | m]) ω| with hh
  have hb (i : ι) (ω : Ω) : |W i ω| ≤ b := (hWV i ω).trans (hVb ω)
  have hV0 (ω : Ω) : 0 ≤ V ω := (abs_nonneg _).trans (hWV (Classical.arbitrary ι) ω)
  have hf : Integrable f Q := integrable_density
  have hfni : Integrable fn Q := integrable_condExp
  have hWi (i : ι) : AEStronglyMeasurable (W i) Q := (hW i).aestronglyMeasurable
  have hWQ (i : ι) : Integrable (W i) Q :=
    Integrable.of_bound (hWi i) b (ae_of_all _ (hb i))
  have hWP (i : ι) : Integrable (W i) P :=
    Integrable.of_bound (hW i).aestronglyMeasurable b (ae_of_all _ (hb i))
  have hfW (i : ι) : Integrable (fun ω => f ω * W i ω) Q :=
    hf.mul_bdd (hWi i) (c := b) (ae_of_all _ (hb i))
  have hfnW (i : ι) : Integrable (fun ω => fn ω * W i ω) Q :=
    hfni.mul_bdd (hWi i) (c := b) (ae_of_all _ (hb i))
  have hDV : Integrable (fun ω => |f ω - fn ω| * V ω) Q :=
    (hf.sub hfni).abs.mul_bdd hV.aestronglyMeasurable (c := b) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV0 ω)]
      exact hVb ω)
  have hfn0 : 0 ≤ᵐ[Q] fn := condExp_nonneg (ae_of_all _ density_nonneg)
  have key : ∀ᵐ ω ∂Q, ∀ i, fn ω * |(P[W i | m]) ω - (Q[W i | m]) ω| ≤
      (Q[fun ω => |f ω - fn ω| * V ω | m]) ω := by
    refine ae_all_iff.2 fun i => ?_
    have e2 : Q[fun ω => fn ω * W i ω | m] =ᵐ[Q] fun ω => fn ω * (Q[W i | m]) ω :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp (hfnW i) (hWQ i)
    have e3 := condExp_sub (hfW i) (hfnW i) m
    have e4 := abs_condExp_ae_le_condExp_abs (μ := Q) (m := m)
      ((fun ω => f ω * W i ω) - fun ω => fn ω * W i ω)
    have e5 : Q[(|(fun ω => f ω * W i ω) - fun ω => fn ω * W i ω|) | m] ≤ᵐ[Q]
        Q[fun ω => |f ω - fn ω| * V ω | m] := by
      refine condExp_mono ((hfW i).sub (hfnW i)).abs hDV (ae_of_all _ fun ω => ?_)
      rw [Pi.abs_apply, Pi.sub_apply, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hWV i ω) (abs_nonneg _)
    have e1 : (fun ω => fn ω * (P[W i | m]) ω) =ᵐ[Q] Q[fun ω => f ω * W i ω | m] :=
      condExp_density_mul hm hPQ (hWP i)
    filter_upwards [e1, e2, e3, e4, e5, hfn0] with ω h1 h2 h3 h4 h5 h6
    refine le_trans (le_of_eq ?_) (h4.trans h5)
    rw [Pi.abs_apply, h3, Pi.sub_apply, ← h1, h2, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ fn ω from h6)]
  have hhm : StronglyMeasurable[m] h :=
    stronglyMeasurable_iSup_abs_sub (fun _ => stronglyMeasurable_condExp)
      fun _ => stronglyMeasurable_condExp
  have hhP : Integrable h P := by
    refine Integrable.of_bound (hhm.mono hm).aestronglyMeasurable (2 * b) ?_
    filter_upwards [ae_iSup_abs_sub_le (m := m) hPQ hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun i => abs_nonneg _)]
    exact ciSup_le hω
  have hfh : Integrable (fun ω => f ω * h ω) Q := (integrable_density_mul_iff hPQ).2 hhP
  have h7 : Q[fun ω => f ω * h ω | m] =ᵐ[Q] fun ω => fn ω * h ω :=
    condExp_mul_of_stronglyMeasurable_right hhm hfh hf
  calc ∫ ω, h ω ∂P = ∫ ω, f ω * h ω ∂Q := (integral_density_mul hPQ h).symm
    _ = ∫ ω, (Q[fun ω => f ω * h ω | m]) ω ∂Q := (integral_condExp hm).symm
    _ = ∫ ω, fn ω * h ω ∂Q := integral_congr_ae h7
    _ ≤ ∫ ω, (Q[fun ω => |f ω - fn ω| * V ω | m]) ω ∂Q := by
      refine integral_mono_ae (integrable_condExp.congr h7) integrable_condExp ?_
      filter_upwards [key, hfn0] with ω h8 h9
      rw [hh, Real.mul_iSup_of_nonneg (by exact h9)]
      exact ciSup_le h8
    _ = ∫ ω, |f ω - fn ω| * V ω ∂Q := integral_condExp hm

end Density

section Limits

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {P Q : Measure Ω}



theorem tendsto_integral_abs_mul [IsFiniteMeasure Q] {U V : ℕ → Ω → ℝ} {c : ℝ}
    (hU : ∀ n, Integrable (U n) Q) (hc : ∀ n, ∀ᵐ ω ∂Q, |U n ω| ≤ c)
    (h0 : Tendsto (fun n => ∫ ω, |U n ω| ∂Q) atTop (𝓝 0)) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hV : UniformIntegrable V 1 Q) :
    Tendsto (fun n => ∫ ω, |U n ω| * V n ω ∂Q) atTop (𝓝 0) := by
  have hVi (n : ℕ) : Integrable (V n) Q := memLp_one_iff_integrable.1 (hV.memLp one_ne_zero n)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hc1 : 0 < |c| + 1 := by positivity
  obtain ⟨C, hC⟩ := hV.spec one_ne_zero ENNReal.one_ne_top
    (ε := ENNReal.ofReal (ε / (2 * (|c| + 1)))) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (h0.const_mul (C : ℝ)) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  set A : Set Ω := {ω | C ≤ ‖V n ω‖₊}
  have hA : NullMeasurableSet A Q :=
    nullMeasurableSet_le aemeasurable_const (hVi n).1.nnNorm.aemeasurable
  have hAi : Integrable (A.indicator (V n)) Q := (hVi n).indicator₀ hA
  have hA0 (ω : Ω) : 0 ≤ A.indicator (V n) ω := Set.indicator_nonneg (fun ω _ => hV0 n ω) ω
  have h1 : ∫ ω, A.indicator (V n) ω ∂Q ≤ ε / (2 * (|c| + 1)) := by
    have h2 := hC n
    rw [eLpNorm_one_eq_lintegral_eNorm hAi.1, ← ofReal_integral_norm_eq_lintegral_eNorm hAi,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) h2
    exact (abs_of_nonneg (hA0 ω)).symm
  have h3 : ∫ ω, |U n ω| * V n ω ∂Q ≤
      ∫ ω, (C * |U n ω| + (|c| + 1) * A.indicator (V n) ω) ∂Q := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (abs_nonneg _) (hV0 n ω))
      (((hU n).abs.const_mul _).add (hAi.const_mul _)) ?_
    filter_upwards [hc n] with ω hω
    have h4 : |U n ω| ≤ |c| + 1 := hω.trans ((le_abs_self c).trans (by linarith))
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      have h5 := mul_le_mul_of_nonneg_right h4 (hV0 n ω)
      have h6 : 0 ≤ (C : ℝ) * |U n ω| := mul_nonneg C.2 (abs_nonneg _)
      linarith
    · rw [Set.indicator_of_notMem hωA, mul_zero, add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h7 : ‖V n ω‖₊ < C := not_le.1 hωA
      have h8 : ‖V n ω‖ < C := by exact_mod_cast h7
      exact (le_abs_self _).trans h8.le
  rw [integral_add ((hU n).abs.const_mul _) (hAi.const_mul _), integral_const_mul,
    integral_const_mul] at h3
  have h9 := hn₀ n hn
  rw [mul_zero, Real.dist_eq, sub_zero] at h9
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (hV0 n ω))]
  have h10 : (|c| + 1) * ∫ ω, A.indicator (V n) ω ∂Q ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h1 hc1.le).trans (le_of_eq ?_)
    field_simp
  linarith [le_abs_self ((C : ℝ) * ∫ ω, |U n ω| ∂Q)]

variable [Countable ι] [Nonempty ι] {𝒢 : Filtration ℕ m₀} {W : ℕ → ι → Ω → ℝ} {V : ℕ → Ω → ℝ}
  {b : ℕ → ℝ}



theorem tendsto_integral_iSup_condExp_sub [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h𝒢 : ⨆ n, 𝒢 n = m₀) (hPQ : P ≪ Q) {c : ℝ} (hc : ∀ᵐ ω ∂Q, density P Q ω ≤ c)
    (hW : ∀ n i, Measurable (W n i)) (hV : ∀ n, Measurable (V n))
    (hWV : ∀ n i ω, |W n i ω| ≤ V n ω) (hVb : ∀ n ω, V n ω ≤ b n)
    (hQ : UniformIntegrable V 1 Q) :
    Tendsto (fun n => ∫ ω, ⨆ i, |(P[W n i | 𝒢 n]) ω - (Q[W n i | 𝒢 n]) ω| ∂P) atTop (𝓝 0) := by
  have hV0 (n : ℕ) (ω : Ω) : 0 ≤ V n ω := (abs_nonneg _).trans (hWV n (Classical.arbitrary ι) ω)
  have hf : Integrable (density P Q) Q := integrable_density
  refine squeeze_zero (fun n => integral_nonneg fun ω => Real.iSup_nonneg fun i => abs_nonneg _)
    (fun n => integral_iSup_condExp_sub_le (𝒢.le n) hPQ (hW n) (hV n) (hWV n) (hVb n)) ?_
  refine tendsto_integral_abs_mul (c := c) (fun n => hf.sub integrable_condExp) (fun n => ?_) ?_
    hV0 hQ
  · have h1 : ∀ᵐ ω ∂Q, |density P Q ω| ≤ c := hc.mono fun ω hω => by
      rwa [abs_of_nonneg (density_nonneg ω)]
    filter_upwards [h1, ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢 n) h1,
      condExp_nonneg (μ := Q) (m := 𝒢 n) (ae_of_all _ (density_nonneg (P := P) (Q := Q)))]
      with ω h2 h3 h4
    rw [abs_le] at h2 h3 ⊢
    have h5 := density_nonneg (P := P) (Q := Q) ω
    have h6 : 0 ≤ (Q[density P Q | 𝒢 n]) ω := h4
    constructor <;> linarith [h2.2, h3.2]
  · have hs : StronglyMeasurable[⨆ n, 𝒢 n] (density P Q) := by
      rw [h𝒢]
      exact measurable_density.stronglyMeasurable
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hf.tendsto_eLpNorm_condExp (ℱ := 𝒢) hs)
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun n => ?_
    have hi : Integrable (Q[density P Q | 𝒢 n] - density P Q) Q := integrable_condExp.sub hf
    rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hi.1,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      beta_reduce
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm])



theorem tendstoInMeasure_iSup_condExp_sub [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h𝒢 : ⨆ n, 𝒢 n = m₀) (hPQ : P ≪ Q) (hW : ∀ n i, Measurable (W n i))
    (hV : ∀ n, Measurable (V n)) (hWV : ∀ n i ω, |W n i ω| ≤ V n ω) (hVb : ∀ n ω, V n ω ≤ b n)
    (hP : UniformIntegrable V 1 P) (hQ : UniformIntegrable V 1 Q) :
    TendstoInMeasure P (fun n ω => ⨆ i, |(P[W n i | 𝒢 n]) ω - (Q[W n i | 𝒢 n]) ω|) atTop
      fun _ => 0 := by
  have hb (n : ℕ) (i : ι) (ω : Ω) : |W n i ω| ≤ b n := (hWV n i ω).trans (hVb n ω)
  let K : ℕ → Set Ω := fun k => {ω | density P Q ω ≤ k}
  have hK (k : ℕ) : MeasurableSet (K k) := measurableSet_le measurable_density measurable_const
  have hRP (k : ℕ) : P.restrict (K k) ≪ P := Measure.absolutelyContinuous_restrict
  have hRQ (k : ℕ) : P.restrict (K k) ≪ Q := (hRP k).trans hPQ
  set D : ℕ → Ω → ℝ := fun n ω => ⨆ i, |(P[W n i | 𝒢 n]) ω - (Q[W n i | 𝒢 n]) ω| with hD
  have hD0 (n : ℕ) (ω : Ω) : 0 ≤ D n ω := Real.iSup_nonneg fun i => abs_nonneg _
  have hDm (n : ℕ) : Measurable (D n) :=
    (stronglyMeasurable_iSup_abs_sub (fun i => stronglyMeasurable_condExp.mono (𝒢.le n))
      fun i => stronglyMeasurable_condExp.mono (𝒢.le n)).measurable
  have hDb (n : ℕ) : ∀ᵐ ω ∂P, ‖D n ω‖ ≤ 2 * b n := by
    filter_upwards [ae_iSup_abs_sub_le (m := 𝒢 n) hPQ (hb n)] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hD0 n ω)]
    exact ciSup_le hω
  have hDi (n : ℕ) : Integrable (D n) P :=
    Integrable.of_bound (hDm n).aestronglyMeasurable _ (hDb n)
  have step (k : ℕ) : Tendsto (fun n => ∫ ω in K k, D n ω ∂P) atTop (𝓝 0) := by
    set R := P.restrict (K k)
    have h1 := tendsto_integral_iSup_condExp_sub (P := R) (c := k) h𝒢 (hRQ k) (by
      filter_upwards [Measure.rnDeriv_restrict P Q (hK k)] with ω hω
      rw [density, hω]
      by_cases h : ω ∈ K k
      · rw [Set.indicator_of_mem h]
        exact h
      · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero]
        exact Nat.cast_nonneg k) hW hV hWV hVb hQ
    have h2 := tendsto_integral_iSup_condExp_sub (P := R) (c := 1) h𝒢 (hRP k) (by
      filter_upwards [Measure.rnDeriv_restrict_self P (hK k)] with ω hω
      rw [density, hω]
      by_cases h : ω ∈ K k
      · rw [Set.indicator_of_mem h]
        simp
      · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero]
        exact zero_le_one) hW hV hWV hVb hP
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun n => integral_nonneg (hD0 n)) (fun n => ?_) h3
    have hi (L : Measure Ω) [IsFiniteMeasure L] (hL : R ≪ L) : Integrable
        (fun ω => ⨆ i, |(R[W n i | 𝒢 n]) ω - (L[W n i | 𝒢 n]) ω|) R := by
      refine Integrable.of_bound (stronglyMeasurable_iSup_abs_sub
        (fun i => stronglyMeasurable_condExp.mono (𝒢.le n))
        fun i => stronglyMeasurable_condExp.mono (𝒢.le n)).aestronglyMeasurable (2 * b n) ?_
      filter_upwards [ae_iSup_abs_sub_le (m := 𝒢 n) hL (hb n)] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun i => abs_nonneg _)]
      exact ciSup_le hω
    rw [← integral_add (hi Q (hRQ k)) (hi P (hRP k))]
    refine integral_mono_ae ((hDi n).restrict) ((hi Q (hRQ k)).add (hi P (hRP k))) ?_
    filter_upwards [ae_iSup_abs_sub_le (m := 𝒢 n) (hRQ k) (hb n),
      ae_iSup_abs_sub_le (m := 𝒢 n) (hRP k) (hb n)] with ω h4 h5
    refine ciSup_le fun i => ?_
    have h6 := le_ciSup (f := fun i => |(R[W n i | 𝒢 n]) ω - (Q[W n i | 𝒢 n]) ω|)
      ⟨2 * b n, Set.forall_mem_range.2 h4⟩ i
    have h7 := le_ciSup (f := fun i => |(R[W n i | 𝒢 n]) ω - (P[W n i | 𝒢 n]) ω|)
      ⟨2 * b n, Set.forall_mem_range.2 h5⟩ i
    have h8 := abs_sub_le ((P[W n i | 𝒢 n]) ω) ((R[W n i | 𝒢 n]) ω) ((Q[W n i | 𝒢 n]) ω)
    rw [abs_sub_comm ((P[W n i | 𝒢 n]) ω) ((R[W n i | 𝒢 n]) ω)] at h8
    beta_reduce at h6 h7
    linarith
  have hKt : Tendsto (fun k : ℕ => P.real (K k)ᶜ) atTop (𝓝 0) := by
    have h1 : Antitone fun k : ℕ => (K k)ᶜ := fun j k hjk ω hω h =>
      hω (le_trans (show density P Q ω ≤ j from h) (by exact_mod_cast hjk))
    have h2 := tendsto_measure_iInter_atTop (μ := P) (fun k => (hK k).compl.nullMeasurableSet) h1
      ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ k, (K k)ᶜ = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (density P Q ω)
      exact Set.mem_iInter.1 hω k hk
    rw [h3, measure_empty] at h2
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  refine tendstoInMeasure_iff_measureReal_norm.2 fun ε hε => ?_
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hKt (η / 2) (by positivity)).imp fun k hk => hk k le_rfl
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 ((step k).const_mul ε⁻¹) (η / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  rw [Real.dist_eq, mul_zero, sub_zero] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk ⊢
  have h2 : P.real {ω | ε ≤ ‖D n ω - 0‖} ≤
      P.real (K k)ᶜ + (P.restrict (K k)).real {ω | ε ≤ D n ω} := by
    rw [measureReal_restrict_apply (measurableSet_le measurable_const (hDm n))]
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rw [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hD0 n ω)] at hω
    by_cases h : ω ∈ K k
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl h
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P.restrict (K k))
    (ae_of_all _ (hD0 n)) (hDi n).restrict ε
  have h4 : (P.restrict (K k)).real {ω | ε ≤ D n ω} ≤ ε⁻¹ * ∫ ω in K k, D n ω ∂P := by
    rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
    exact h3
  linarith [le_abs_self (ε⁻¹ * ∫ ω in K k, D n ω ∂P)]

end Limits

end CovarianceLoss.SequenceTransfer
