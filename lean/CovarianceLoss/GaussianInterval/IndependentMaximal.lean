import CovarianceLoss.Intervention.FourthCumulant
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.OptionalStopping















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Dirichlet CovarianceLoss.Intervention

open scoped Topology ENNReal NNReal

section Independent

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

 
theorem submartingale_sum_pow_four (hm : ∀ i, StronglyMeasurable (X i))
    (h4 : ∀ i, MemLp (X i) 4 μ) (hX : iIndepFun X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    Submartingale (fun k ω => (∑ i ∈ range (k + 1), X i ω) ^ 4) (Filtration.natural X hm) μ := by
  have ha (k : ℕ) : StronglyMeasurable[Filtration.natural X hm k]
      fun ω => ∑ i ∈ range (k + 1), X i ω :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      (Filtration.stronglyAdapted_natural hm i).mono
        ((Filtration.natural X hm).mono (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  have hL (k : ℕ) : MemLp (fun ω => ∑ i ∈ range (k + 1), X i ω) 4 μ :=
    memLp_finsetSum _ fun i _ => h4 i
  have hi4 (k : ℕ) : Integrable (fun ω => (∑ i ∈ range (k + 1), X i ω) ^ 4) μ :=
    integrable_pow_of_memLp_four (hL k) le_rfl
  refine submartingale_nat (fun k => (ha k).pow 4) hi4 fun k => ?_
  have h1 := (Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).map_condExp_le_univ (μ := μ)
    ((Filtration.natural X hm).le k) (continuous_pow 4).lowerSemicontinuous
      ((hL (k + 1)).integrable (by norm_num)) (hi4 (k + 1))
  have h2 : μ[fun ω => ∑ i ∈ range (k + 1 + 1), X i ω | Filtration.natural X hm k] =ᵐ[μ]
      fun ω => ∑ i ∈ range (k + 1), X i ω := by
    have h3 : (fun ω => ∑ i ∈ range (k + 1 + 1), X i ω) =
        (fun ω => ∑ i ∈ range (k + 1), X i ω) + X (k + 1) := by
      funext ω
      rw [sum_range_succ, Pi.add_apply]
    rw [h3]
    have h5 := condExp_add ((hL k).integrable (by norm_num))
      ((h4 (k + 1)).integrable (by norm_num)) (Filtration.natural X hm k)
    have h6 := hX.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self k)
    have h7 := condExp_of_stronglyMeasurable ((Filtration.natural X hm).le k) (ha k)
      ((hL k).integrable (by norm_num))
    filter_upwards [h5, h6] with ω h8 h9
    rw [h8, Pi.add_apply, h7, h9, h0, add_zero]
  filter_upwards [h1, h2] with ω h3 h5
  rw [Function.comp_apply, h5] at h3
  exact h3

 
theorem measure_exists_le_abs_sum_le (hm : ∀ i, StronglyMeasurable (X i))
    (h4 : ∀ i, MemLp (X i) 4 μ) (hX : iIndepFun X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (L : ℕ) {c : ℝ}
    (hc : 0 < c) :
    μ {ω | ∃ r ≤ L, c ≤ |∑ i ∈ range r, X i ω|} ≤
      ENNReal.ofReal ((∫ ω, (∑ i ∈ range L, X i ω) ^ 4 ∂μ) / c ^ 4) := by
  have hc4 : 0 < c ^ 4 := by positivity
  cases L with
  | zero =>
    have h1 : {ω | ∃ r ≤ 0, c ≤ |∑ i ∈ range r, X i ω|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨r, hr, h2⟩ => ?_
      rw [Nat.le_zero.1 hr, range_zero, sum_empty, abs_zero] at h2
      exact absurd h2 (not_le.2 hc)
    rw [h1, measure_empty]
    exact zero_le
  | succ n =>
    have h1 := maximal_ineq (submartingale_sum_pow_four hm h4 hX h0)
      (fun k ω => Even.pow_nonneg (by decide) _) (ε := (c ^ 4).toNNReal) n
    have h2 : {ω | ((c ^ 4).toNNReal : ℝ) ≤
        (range (n + 1)).sup' nonempty_range_add_one fun k => (∑ i ∈ range (k + 1), X i ω) ^ 4} =
          {ω | ∃ r ≤ n + 1, c ≤ |∑ i ∈ range r, X i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range, Real.coe_toNNReal _ hc4.le]
      have h3 (r : ℕ) : c ^ 4 ≤ (∑ i ∈ range r, X i ω) ^ 4 ↔ c ≤ |∑ i ∈ range r, X i ω| := by
        rw [← Even.pow_abs (by decide : Even 4) (∑ i ∈ range r, X i ω)]
        exact pow_le_pow_iff_left₀ hc.le (abs_nonneg _) (by decide)
      constructor
      · rintro ⟨k, hk, h5⟩
        exact ⟨k + 1, hk, (h3 _).1 h5⟩
      · rintro ⟨r, hr, h5⟩
        cases r with
        | zero =>
          rw [range_zero, sum_empty, abs_zero] at h5
          exact absurd h5 (not_le.2 hc)
        | succ k => exact ⟨k, hr, (h3 _).2 h5⟩
    rw [h2] at h1
    have h3 : Integrable (fun ω => (∑ i ∈ range (n + 1), X i ω) ^ 4) μ :=
      integrable_pow_of_memLp_four (memLp_finsetSum _ fun i _ => h4 i) le_rfl
    have h5 := h1.trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral h3
      (ae_of_all _ fun ω => Even.pow_nonneg (by decide) _)))
    rw [ENNReal.ofReal_div_of_pos hc4, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hc4).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h5

end Independent

section Gamma

variable {κ : ℝ}

 
noncomputable def gammaSequence (κ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gammaMeasure0 κ 1

theorem isProbabilityMeasure_gammaSequence (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (gammaSequence κ) := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => gammaMeasure0 κ 1))

theorem measurePreserving_eval_gammaSequence (hκ : 0 ≤ κ) (i : ℕ) :
    MeasurePreserving (fun y : ℕ → ℝ => y i) (gammaSequence κ) (gammaMeasure0 κ 1) := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  exact measurePreserving_eval_infinitePi (fun _ : ℕ => gammaMeasure0 κ 1) i

theorem memLp_four_gammaSequence (hκ : 0 ≤ κ) (i : ℕ) :
    MemLp (fun y : ℕ → ℝ => y i - κ) 4 (gammaSequence κ) := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  exact ((memLp_four_gammaMeasure0 hκ).sub (memLp_const κ)).comp_measurePreserving
    (measurePreserving_eval_gammaSequence hκ i)

 
theorem integral_eval_gammaSequence (hκ : 0 ≤ κ) (i : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g (y i) ∂(gammaSequence κ) = ∫ x, g x ∂(gammaMeasure0 κ 1) := by
  have h := measurePreserving_eval_gammaSequence hκ i
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

theorem integral_gammaSequence (hκ : 0 ≤ κ) (i : ℕ) :
    ∫ y, (y i - κ) ∂(gammaSequence κ) = 0 := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  rw [integral_eval_gammaSequence hκ i (g := fun x => x - κ) (by fun_prop),
    integral_sub ((memLp_two_gammaMeasure0 hκ).integrable one_le_two) (integrable_const κ),
    integral_gammaMeasure0 hκ, integral_const, probReal_univ, one_smul, sub_self]

theorem variance_gammaSequence (hκ : 0 ≤ κ) (i : ℕ) :
    Var[fun y : ℕ → ℝ => y i - κ; gammaSequence κ] = κ := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  have h := measurePreserving_eval_gammaSequence hκ i
  have h1 := variance_map (μ := gammaSequence κ) (X := fun x : ℝ => x - κ)
    (Y := fun y : ℕ → ℝ => y i) (by fun_prop) h.measurable.aemeasurable
  rw [h.map_eq, variance_sub_const (by fun_prop), variance_gammaMeasure0 hκ] at h1
  exact h1.symm

theorem fourthCumulant_gammaSequence (hκ : 0 ≤ κ) (i : ℕ) :
    fourthCumulant (fun y : ℕ → ℝ => y i - κ) (gammaSequence κ) = 6 * κ := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  have h1 : Integrable (fun x : ℝ => x) (gammaMeasure0 κ 1) :=
    (memLp_two_gammaMeasure0 hκ).integrable one_le_two
  have h2 : ∫ y, (y i - κ - 0) ^ 4 ∂(gammaSequence κ) =
      ∫ x, (x - κ) ^ 4 ∂(gammaMeasure0 κ 1) := by
    simp only [sub_zero]
    exact integral_eval_gammaSequence hκ i (g := fun x => (x - κ) ^ 4) (by fun_prop)
  rw [fourthCumulant, integral_gammaSequence hκ, variance_gammaSequence hκ, h2,
    ← fourthCumulant_gammaMeasure0 hκ, fourthCumulant, integral_gammaMeasure0 hκ,
    variance_gammaMeasure0 hκ]

theorem iIndepFun_gammaSequence (hκ : 0 ≤ κ) (a : ℕ) :
    iIndepFun (fun (l : ℕ) (y : ℕ → ℝ) => y (a + l) - κ) (gammaSequence κ) := by
  have := isProbabilityMeasure_gammaMeasure0 hκ one_pos
  exact (iIndepFun_infinitePi (P := fun _ : ℕ => gammaMeasure0 κ 1)
    (X := fun _ x => x - κ) fun _ => by fun_prop).precomp (add_right_injective a)

 
theorem integral_gammaBlock_pow_four (hκ : 0 ≤ κ) (a L : ℕ) :
    ∫ y, (∑ l ∈ range L, (y (a + l) - κ)) ^ 4 ∂(gammaSequence κ) =
      3 * (L * κ) ^ 2 + 6 * (L * κ) := by
  have := isProbabilityMeasure_gammaSequence hκ
  have h4 (l : ℕ) := memLp_four_gammaSequence hκ (a + l)
  have hX := iIndepFun_gammaSequence hκ a
  have h0 : ∫ y, ∑ l ∈ range L, (y (a + l) - κ) ∂(gammaSequence κ) = 0 := by
    rw [integral_finsetSum _ fun l _ => (h4 l).integrable (by norm_num)]
    exact sum_eq_zero fun l _ => integral_gammaSequence hκ (a + l)
  have h1 := integral_sub_mean_pow_four
    (fun y : ℕ → ℝ => ∑ l ∈ range L, (y (a + l) - κ)) (gammaSequence κ)
  have h2 : Var[fun y : ℕ → ℝ => ∑ l ∈ range L, (y (a + l) - κ); gammaSequence κ] = L * κ := by
    have h3 : (fun y : ℕ → ℝ => ∑ l ∈ range L, (y (a + l) - κ)) =
        ∑ l ∈ range L, fun y : ℕ → ℝ => y (a + l) - κ := by
      funext y
      rw [Finset.sum_apply]
    rw [h3, IndepFun.variance_sum (fun l _ => (h4 l).mono_exponent (by norm_num))
      fun i _ j _ hij => hX.indepFun hij]
    simp only [variance_gammaSequence hκ, sum_const, card_range, nsmul_eq_mul]
  rw [h0, fourthCumulant_sum h4 hX, h2] at h1
  simp only [sub_zero, fourthCumulant_gammaSequence hκ, sum_const, card_range, nsmul_eq_mul] at h1
  rw [h1]
  ring

 
theorem measure_gammaBlock_le (hκ : 0 ≤ κ) (a L : ℕ) {c : ℝ} (hc : 0 < c) :
    gammaSequence κ {y | ∃ r ≤ L, c ≤ |∑ l ∈ range r, (y (a + l) - κ)|} ≤
      ENNReal.ofReal ((3 * (L * κ) ^ 2 + 6 * (L * κ)) / c ^ 4) := by
  have := isProbabilityMeasure_gammaSequence hκ
  rw [← integral_gammaBlock_pow_four hκ a L]
  exact measure_exists_le_abs_sum_le (X := fun l (y : ℕ → ℝ) => y (a + l) - κ)
    (fun l => (by fun_prop : Measurable fun y : ℕ → ℝ => y (a + l) - κ).stronglyMeasurable)
    (fun l => memLp_four_gammaSequence hκ (a + l)) (iIndepFun_gammaSequence hκ a)
    (fun l => integral_gammaSequence hκ (a + l)) L hc

end Gamma

end CovarianceLoss.GaussianInterval
