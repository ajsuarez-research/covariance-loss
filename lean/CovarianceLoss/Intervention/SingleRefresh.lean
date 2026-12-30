import CovarianceLoss.GaussianInterval.HarmonicRule
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Intervention.PolicyRule
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Basic













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

section Draws

 
theorem lintegral_continuation_draw (R : HarmonicRule E a) (n k : ℕ) (x : Fin n → E)
    {g : (Fin k → E) × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g (samplePrefix k y, y k) ∂(continuation (R.future n) x) =
      ∫⁻ y, ∫⁻ z, g (samplePrefix k y, z)
        ∂(R.opinion (n + k) (Fin.append x (samplePrefix k y))) ∂(continuation (R.future n) x) := by
  have h2 : Measurable fun q : History (Fin n → E) E k × E => g (q.1.2, q.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact test_conditional (continuation_draw (R.future n) x k) h2

omit [MeasurableSpace E] in
theorem append_samplePrefix_one {n : ℕ} (x : Fin n → E) (y : ℕ → E) :
    Fin.append x (samplePrefix 1 y) = Fin.snoc (α := fun _ => E) x (y 0) :=
  Fin.append_right_eq_snoc _ _

omit [MeasurableSpace E] in
theorem append_samplePrefix_two {n : ℕ} (x : Fin n → E) (y : ℕ → E) :
    Fin.append x (samplePrefix 2 y) =
      Fin.snoc (α := fun _ => E) (Fin.snoc (α := fun _ => E) x (y 0)) (y 1) := by
  rw [← append_samplePrefix_one, samplePrefix_succ 1 y, Fin.append_snoc]

end Draws

variable {R : HarmonicRule E a} {n : ℕ} {x : Fin n → E}

section Laws

 
theorem opinion_of_refresh (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x) (y : E) :
    R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) = R.opinion n x := by
  obtain ⟨h1, h2⟩ := Policy.gain_mem ha n
  rw [R.update, hr, ← add_smul, ofReal_one_sub_add h1 h2, one_smul]



theorem opinion_of_refresh_keep (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x)
    (hk : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') = Measure.dirac y')
    (y y' : E) :
    R.opinion (n + 2) (Fin.snoc (α := fun _ => E) (Fin.snoc (α := fun _ => E) x y) y') =
      ENNReal.ofReal (1 - (a + n + 2)⁻¹) • R.opinion n x +
        ENNReal.ofReal (a + n + 2)⁻¹ • Measure.dirac y' := by
  have h1 := R.update (n + 1) (Fin.snoc (α := fun _ => E) x y) y'
  rw [hk, opinion_of_refresh ha hr] at h1
  rw [h1]
  push_cast
  rw [show a + (n + 1) + 1 = a + n + 2 by ring]

 
theorem map_first_two_draws (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x) :
    (continuation (R.future n) x).map (fun y => (y 0, y 1)) =
      (R.opinion n x).prod (R.opinion n x) := by
  have h0 : (continuation (R.future n) x).map (fun y => y 0) = R.opinion n x := by
    rw [continuation, initial_marginal, R.future_zero]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hm : Measurable fun y : ℕ → E => (y 0, y 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h1 := lintegral_continuation_draw R n 1 x (g := fun q => g (q.1 0, q.2))
    (hg.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  simp only [append_samplePrefix_one, opinion_of_refresh ha hr] at h1
  have h2 : Measurable fun z => ∫⁻ w, g (z, w) ∂(R.opinion n x) := hg.lintegral_prod_right'
  rw [lintegral_map hg hm, lintegral_prod _ hg.aemeasurable]
  refine h1.trans ?_
  conv_rhs => rw [← h0]
  rw [lintegral_map (by rwa [h0]) (measurable_pi_apply 0), h0]
  rfl

theorem map_second_draw (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x) :
    (continuation (R.future n) x).map (fun y => y 1) = R.opinion n x := by
  have hm : Measurable fun y : ℕ → E => (y 0, y 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h1 := congrArg (Measure.map Prod.snd) (map_first_two_draws ha hr)
  rw [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at h1
  exact h1



theorem map_second_third_draw (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x)
    (hk : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') = Measure.dirac y') :
    (continuation (R.future n) x).map (fun y => (y 1, y 2)) =
      ENNReal.ofReal (1 - (a + n + 2)⁻¹) • (R.opinion n x).prod (R.opinion n x) +
        ENNReal.ofReal (a + n + 2)⁻¹ • (R.opinion n x).map (fun z => (z, z)) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hm : Measurable fun y : ℕ → E => (y 1, y 2) :=
    (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
  have h1 := lintegral_continuation_draw R n 2 x (g := fun q => g (q.1 1, q.2))
    (hg.comp (((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun z => ∫⁻ w, g (z, w) ∂(R.opinion n x) := hg.lintegral_prod_right'
  have hd : Measurable fun z : E => (z, z) := measurable_id.prodMk measurable_id
  have h3 : Measurable fun z : E => g (z, z) := hg.comp hd
  have h4 (z z' : E) : ∫⁻ w, g (z', w) ∂(Measure.dirac z) = g (z', z) :=
    lintegral_dirac' z (hg.comp measurable_prodMk_left)
  simp only [append_samplePrefix_two, opinion_of_refresh_keep ha hr hk, lintegral_add_measure,
    lintegral_smul_measure, h4, smul_eq_mul] at h1
  have h5 : Measurable fun z => ENNReal.ofReal (1 - (a + n + 2)⁻¹) *
      ∫⁻ w, g (z, w) ∂(R.opinion n x) + ENNReal.ofReal (a + n + 2)⁻¹ * g (z, z) :=
    (h2.const_mul _).add (h3.const_mul _)
  have h6 := lintegral_map h5 (measurable_pi_apply (X := fun _ : ℕ => E) 1)
    (μ := continuation (R.future n) x)
  rw [map_second_draw ha hr] at h6
  rw [lintegral_map hg hm, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_prod _ hg.aemeasurable, lintegral_map hg hd,
    smul_eq_mul, smul_eq_mul, ← lintegral_const_mul _ h2, ← lintegral_const_mul _ h3,
    ← lintegral_add_left (h2.const_mul _)]
  exact h1.trans h6.symm

 
theorem map_third_draw (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x)
    (hk : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') = Measure.dirac y') :
    (continuation (R.future n) x).map (fun y => y 2) = R.opinion n x := by
  have hm : Measurable fun y : ℕ → E => (y 1, y 2) :=
    (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
  have hd : Measurable fun z : E => (z, z) := measurable_id.prodMk measurable_id
  have hw : 0 ≤ (a + n + 2)⁻¹ := by positivity
  have hw1 : (a + n + 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have h1 := congrArg (Measure.map Prod.snd) (map_second_third_draw ha hr hk)
  rw [Measure.map_map measurable_snd hm, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_map measurable_snd hd, show Prod.snd ∘ (fun z : E => (z, z)) = id from rfl,
    Measure.map_id, ← add_smul, ofReal_one_sub_add hw hw1, one_smul] at h1
  exact h1

end Laws

section Dependence

 
theorem indepFun_first_two_draws (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x) :
    IndepFun (fun y : ℕ → E => y 0) (fun y => y 1) (continuation (R.future n) x) := by
  have h0 : (continuation (R.future n) x).map (fun y => y 0) = R.opinion n x := by
    rw [continuation, initial_marginal, R.future_zero]
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable, map_first_two_draws ha hr, h0, map_second_draw ha hr]



theorem second_third_draw_ne (ha : 0 ≤ a) {A : Set E} (hA : MeasurableSet A)
    (h0 : R.opinion n x A ≠ 0) (h1 : R.opinion n x A ≠ 1) :
    ENNReal.ofReal (1 - (a + n + 2)⁻¹) • (R.opinion n x).prod (R.opinion n x) +
        ENNReal.ofReal (a + n + 2)⁻¹ • (R.opinion n x).map (fun z => (z, z)) ≠
      (R.opinion n x).prod (R.opinion n x) := by
  intro h
  have hd : Measurable fun z : E => (z, z) := measurable_id.prodMk measurable_id
  obtain ⟨p, hp⟩ : ∃ p, p = (R.opinion n x).real A := ⟨_, rfl⟩
  have h2 := congrArg (fun μ : Measure (E × E) => (μ (A ×ˢ A)).toReal) h
  have h3 : (fun z : E => (z, z)) ⁻¹' (A ×ˢ A) = A := by
    ext z
    simp
  have hw : 0 < (a + n + 2)⁻¹ := by positivity
  have hw1 : (a + n + 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod, Measure.map_apply hd
    (hA.prod hA), h3] at h2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hw.le] at h2
  change (1 - (a + n + 2)⁻¹) * ((R.opinion n x).real A * (R.opinion n x).real A) +
    (a + n + 2)⁻¹ * (R.opinion n x).real A = (R.opinion n x).real A * (R.opinion n x).real A at h2
  rw [← hp] at h2
  have h4 : (a + n + 2)⁻¹ * (p * (1 - p)) = 0 := by linarith
  have h5 : p ≠ 0 := by
    rw [hp]
    exact (measureReal_ne_zero_iff).2 h0
  have h6 : p ≠ 1 := by
    rw [hp]
    intro h7
    refine h1 ?_
    rw [← ENNReal.toReal_eq_one_iff]
    exact h7
  rcases mul_eq_zero.1 h4 with h7 | h7
  · exact hw.ne' h7
  · rcases mul_eq_zero.1 h7 with h8 | h8
    · exact h5 h8
    · exact h6 (by linarith)



theorem not_indepFun_second_third_draw (ha : 0 ≤ a)
    (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x)
    (hk : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') = Measure.dirac y')
    {A : Set E} (hA : MeasurableSet A) (h0 : R.opinion n x A ≠ 0) (h1 : R.opinion n x A ≠ 1) :
    ¬ IndepFun (fun y : ℕ → E => y 1) (fun y => y 2) (continuation (R.future n) x) := by
  intro h
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 1).aemeasurable
    (measurable_pi_apply 2).aemeasurable, map_second_third_draw ha hr hk, map_second_draw ha hr,
    map_third_draw ha hr hk] at h
  exact second_third_draw_ne ha hA h0 h1 h



theorem exists_perm_map_ne (ha : 0 ≤ a) (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x)
    (hk : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') = Measure.dirac y')
    {A : Set E} (hA : MeasurableSet A) (h0 : R.opinion n x A ≠ 0) (h1 : R.opinion n x A ≠ 1) :
    ∃ σ : Equiv.Perm ℕ, (∀ i, 3 ≤ i → σ i = i) ∧
      (continuation (R.future n) x).map (fun y i => y (σ i)) ≠ continuation (R.future n) x := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ℕ, σ = Equiv.swap 0 1 * Equiv.swap 1 2 := ⟨_, rfl⟩
  have h2 : σ 0 = 1 := by
    rw [hσ]
    decide
  have h3 : σ 1 = 2 := by
    rw [hσ]
    decide
  refine ⟨σ, fun i hi => ?_, fun h => ?_⟩
  · have h4 : i ≠ 0 := by omega
    have h5 : i ≠ 1 := by omega
    have h6 : i ≠ 2 := by omega
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h5 h6,
      Equiv.swap_apply_of_ne_of_ne h4 h5]
  · have hm : Measurable fun y : ℕ → E => (y 0, y 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hs : Measurable fun (y : ℕ → E) i => y (σ i) :=
      Measurable.of_eval fun i => measurable_pi_apply (σ i)
    have h4 := congrArg (Measure.map fun y : ℕ → E => (y 0, y 1)) h
    rw [Measure.map_map hm hs, map_first_two_draws ha hr] at h4
    refine second_third_draw_ne ha hA h0 h1 ((map_second_third_draw ha hr hk).symm.trans ?_)
    rw [← h4]
    refine congrArg (fun g => (continuation (R.future n) x).map g) (funext fun y => ?_)
    change (y 1, y 2) = (y (σ 0), y (σ 1))
    rw [h2, h3]



theorem exists_measurableSet_ne [StandardBorelSpace E] {q : Measure E} [IsProbabilityMeasure q]
    (h : ∀ z, q ≠ Measure.dirac z) : ∃ A, MeasurableSet A ∧ q A ≠ 0 ∧ q A ≠ 1 := by
  by_contra hc
  have h1 : IsZeroOneMeasure q :=
    ⟨fun s hs => or_iff_not_imp_left.2 fun h0 => by_contra fun h1 => hc ⟨s, hs, h0, h1⟩⟩
  obtain ⟨z, hz⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := q)
  exact h z hz




theorem single_refresh [StandardBorelSpace E] (ha : 0 ≤ a)
    (hr : ∀ y, R.smoothing n (x, y) = R.opinion n x)
    (hk : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') = Measure.dirac y')
    (hQ : ∀ z, R.opinion n x ≠ Measure.dirac z) :
    IndepFun (fun y : ℕ → E => y 0) (fun y => y 1) (continuation (R.future n) x) ∧
      ¬ IndepFun (fun y : ℕ → E => y 1) (fun y => y 2) (continuation (R.future n) x) ∧
      ∃ σ : Equiv.Perm ℕ, (∀ i, 3 ≤ i → σ i = i) ∧
        (continuation (R.future n) x).map (fun y i => y (σ i)) ≠ continuation (R.future n) x := by
  obtain ⟨A, hA, h0, h1⟩ := exists_measurableSet_ne hQ
  exact ⟨indepFun_first_two_draws ha hr, not_indepFun_second_third_draw ha hr hk hA h0 h1,
    exists_perm_map_ne ha hr hk hA h0 h1⟩

end Dependence

section Example

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀]

 
noncomputable def refreshOnce (ha : 0 ≤ a) (n : ℕ) : HarmonicRule E a :=
  (Policy.mix (Weights.const (fun i => if i = n then 1 else 0)
    (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num))
      Policy.refresh).rule Q₀ ha

theorem refreshOnce_opinion_zero (ha : 0 ≤ a) (n : ℕ) (x : Fin 0 → E) :
    (refreshOnce Q₀ ha n).opinion 0 x = Q₀ :=
  rfl

theorem refreshOnce_smoothing_self (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) :
    (refreshOnce Q₀ ha n).smoothing n (x, y) = (refreshOnce Q₀ ha n).opinion n x := by
  refine (Policy.mixKernel_apply _ _ n _ x y).trans ?_
  simp only [Weights.const, ite_eq_left, sub_self, ENNReal.ofReal_zero, zero_smul, zero_add,
    ENNReal.ofReal_one, one_smul]
  rfl

theorem refreshOnce_smoothing_of_ne (ha : 0 ≤ a) {n m : ℕ} (h : m ≠ n) (x : Fin m → E) (y : E) :
    (refreshOnce Q₀ ha n).smoothing m (x, y) = Measure.dirac y := by
  refine (Policy.mixKernel_apply _ _ m _ x y).trans ?_
  simp only [Weights.const, ite_eq_right h, sub_zero, ENNReal.ofReal_zero, zero_smul, add_zero,
    ENNReal.ofReal_one, one_smul]





theorem refreshOnce_not_exchangeable [StandardBorelSpace E] (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E)
    (hQ : ∀ z, (refreshOnce Q₀ ha n).opinion n x ≠ Measure.dirac z) :
    IndepFun (fun y : ℕ → E => y 0) (fun y => y 1)
        (continuation ((refreshOnce Q₀ ha n).future n) x) ∧
      ¬ IndepFun (fun y : ℕ → E => y 1) (fun y => y 2)
        (continuation ((refreshOnce Q₀ ha n).future n) x) ∧
      ∃ σ : Equiv.Perm ℕ, (∀ i, 3 ≤ i → σ i = i) ∧
        (continuation ((refreshOnce Q₀ ha n).future n) x).map (fun y i => y (σ i)) ≠
          continuation ((refreshOnce Q₀ ha n).future n) x :=
  single_refresh ha (refreshOnce_smoothing_self Q₀ ha n x)
    (fun _ _ => refreshOnce_smoothing_of_ne Q₀ ha n.succ_ne_self _ _) hQ

end Example

end CovarianceLoss.Intervention
