import CovarianceLoss.GaussianInterval.LateRules
import CovarianceLoss.GaussianInterval.PooledCriterion
import CovarianceLoss.TraceClass.ExactLoss



















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.PrintedSteps
open scoped ENNReal

universe u v

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

section Restart

variable [StandardBorelSpace E] [Nonempty E] (T : HarmonicRule E a) {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] {Φ : E → H}



theorem integral_terminal_restart (hΦ : StronglyMeasurable Φ) (n k : ℕ) (x : Fin n → E) {g : H → ℝ}
    (hg : StronglyMeasurable g)
    (hi : Integrable (fun y => g (T.terminalFeature Φ n x y)) (continuation (T.future n) x)) :
    ∫ y, g (T.terminalFeature Φ n x y) ∂(continuation (T.future n) x) =
      ∫ z, ∫ y, g (T.terminalFeature Φ (n + k) z y) ∂(continuation (T.future (n + k)) z)
        ∂(historyLaw T n k x) := by
  have hτ (m : ℕ) (z : Fin m → E) := (T.stronglyMeasurable_terminalFeature hΦ m z).measurable
  have hk : IsMarkovKernel ((T.specifiedContinuation (n + k)).map (T.pathFeature Φ)) :=
    Kernel.IsMarkovKernel.map _ (T.stronglyMeasurable_pathFeature hΦ).measurable
  have h1 := T.terminalFeature_restart hΦ n k x
  have h2 : Integrable g ((T.specifiedContinuation (n + k)).map (T.pathFeature Φ) ∘ₘ
      historyLaw T n k x) := by
    rw [h1]
    exact (integrable_map_measure hg.aestronglyMeasurable (hτ n x).aemeasurable).2 hi
  rw [← integral_map (hτ n x).aemeasurable hg.aestronglyMeasurable, ← h1]
  rw [Measure.comp_eq_comp_const_apply] at h2 ⊢
  rw [Kernel.integral_comp h2, Kernel.const_apply]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← T.map_terminalFeature_eq_map_pathFeature hΦ,
    integral_map (hτ (n + k) z).aemeasurable hg.aestronglyMeasurable]

end Restart

section Histories

 
theorem historyLaw_succ_singleton [MeasurableSingletonClass E] [Countable E] (R : HarmonicRule E a)
    (n k : ℕ) (x : Fin n → E) (z : Fin (n + k) → E) (e : E) :
    historyLaw R n (k + 1) x {Fin.snoc (α := fun _ => E) z e} =
      historyLaw R n k x {z} * R.opinion (n + k) z {e} := by
  have h1 : HasCondDistrib (fun y : ℕ → E => y k) (joinedHistory x k) (R.opinion (n + k))
      (continuation (R.future n) x) :=
    HasCondDistrib.comp_right (hf := measurable_fin_append n k)
      (continuation_draw (R.future n) x k)
  have h2 : (joinedHistory x (k + 1) : (ℕ → E) → Fin (n + k + 1) → E) ⁻¹'
      {Fin.snoc (α := fun _ => E) z e} =
        (fun y : ℕ → E => (joinedHistory x k y, y k)) ⁻¹' ({z} ×ˢ {e}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, joinedHistory_succ]
    exact Fin.snoc_inj
  have h3 : MeasurableSet ({z} ×ˢ {e} : Set ((Fin (n + k) → E) × E)) :=
    (measurableSet_singleton z).prod (measurableSet_singleton e)
  have h4 := measurable_joinedHistory x (k + 1)
  rw [historyLaw, Measure.map_apply h4 (measurableSet_singleton _)]
  refine (congrArg _ h2).trans ?_
  rw [← Measure.map_apply ((measurable_joinedHistory x k).prodMk (measurable_pi_apply k)) h3,
    h1.map_eq, Measure.compProd_apply_prod (measurableSet_singleton z) (measurableSet_singleton e),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, historyLaw]

 
theorem exists_pos_le_of_ne_zero {α : Type*} [Finite α] (g : α → ℝ≥0∞) :
    ∃ c, 0 < c ∧ c ≠ ∞ ∧ ∀ e, g e ≠ 0 → c ≤ g e := by
  classical
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨1, one_pos, ENNReal.one_ne_top, fun e => h.elim e⟩
  · obtain ⟨e₀, he₀⟩ := Finite.exists_min fun e => if g e = 0 then 1 else min 1 (g e)
    refine ⟨if g e₀ = 0 then 1 else min 1 (g e₀), ?_, ?_, fun e he => ?_⟩
    · split_ifs with h1
      · exact one_pos
      · exact lt_min one_pos (pos_iff_ne_zero.2 h1)
    · split_ifs
      · exact ENNReal.one_ne_top
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    · refine (he₀ e).trans ?_
      rw [ite_eq_right he]
      exact min_le_right _ _

variable [Finite E] [StandardBorelSpace E] [Nonempty E]




theorem exists_pos_le_historyLaw (ha : 0 < a) {n : ℕ} (x : Fin n → E) (q : Measure E)
    [IsProbabilityMeasure q] (k : ℕ) :
    ∃ p, 0 < p ∧ p ≠ ∞ ∧ ∀ R : HarmonicRule E a, R.opinion n x = q → ∀ z : Fin (n + k) → E,
      historyLaw R n k x {z} ≠ 0 → p ≤ historyLaw R n k x {z} := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_pos_le_of_ne_zero fun e : E => q {e}
  induction k with
  | zero =>
    refine ⟨1, one_pos, ENNReal.one_ne_top, fun R _ z hz => ?_⟩
    have h1 : historyLaw R n 0 x = Measure.dirac x := by
      have h2 : (joinedHistory x 0 : (ℕ → E) → Fin (n + 0) → E) = fun _ => x :=
        funext fun p => joinedHistory_zero x p
      rw [historyLaw, h2, Measure.map_const, measure_univ, one_smul]
    rw [h1] at hz ⊢
    rw [Measure.dirac_apply' _ (measurableSet_singleton z)] at hz ⊢
    by_cases h3 : x ∈ ({z} : Set (Fin n → E))
    · exact (Set.indicator_of_mem h3 (1 : (Fin n → E) → ℝ≥0∞)).ge
    · exact absurd (Set.indicator_of_notMem h3 _) hz
  | succ k ih =>
    obtain ⟨p, hp0, hp1, hp⟩ := ih
    have h0 : 0 < (a + n) / (a + n + k) := by positivity
    refine ⟨p * (ENNReal.ofReal ((a + n) / (a + n + k)) * c),
      ENNReal.mul_pos hp0.ne' (ENNReal.mul_pos (ENNReal.ofReal_pos.2 h0).ne' hc0.ne').ne',
      ENNReal.mul_ne_top hp1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc1), fun R hR z hz => ?_⟩
    have h1 : z = Fin.snoc (α := fun _ => E) (Fin.init z) (z (Fin.last (n + k))) :=
      (Fin.snoc_init_self z).symm
    set w : Fin (n + k) → E := Fin.init z with hw
    set e : E := z (Fin.last (n + k)) with he
    have h2 := historyLaw_succ_singleton R n k x w e
    rw [h1, h2] at hz ⊢
    have h3 : historyLaw R n k x {w} ≠ 0 := left_ne_zero_of_mul hz
    have h4 : R.opinion (n + k) w {e} ≠ 0 := right_ne_zero_of_mul hz
    have h5 : q {e} ≠ 0 := by
      intro h6
      have h7 : ∀ᵐ y ∂(R.opinion (n + k) ∘ₘ historyLaw R n k x), y ∉ ({e} : Set E) := by
        rw [opinion_comp_historyLaw R x ha, hR]
        exact measure_eq_zero_iff_ae_notMem.1 h6
      exact h4 (measure_eq_zero_iff_ae_notMem.2
        (ae_iff_of_countable.1 (Measure.ae_ae_of_ae_comp h7) w h3))
    obtain ⟨y, hy⟩ := ae_iff_of_countable.1 (R.ae_exists_joinedHistory k x) w h3
    refine mul_le_mul' (hp R hR w h3) ?_
    have h8 := R.smul_opinion_le ha k x y {e}
    rw [hy, hR, smul_apply, smul_eq_mul] at h8
    exact (mul_le_mul' le_rfl (hc e h5)).trans h8

end Histories

section Moments

variable [Finite E] [StandardBorelSpace E] [Nonempty E] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]




theorem exists_second_moment_le (ha : 0 < a) (Φ : E → H) {n : ℕ} (x : Fin n → E) (q : Measure E)
    [IsProbabilityMeasure q] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ T : HarmonicRule E a, T.opinion n x = q →
      ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂q‖ ∂(continuation (T.future n) x) ≤ δ →
      ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂q‖ ^ 2 ∂(continuation (T.future n) x) ≤
        ε * ∫ y, ‖T.terminalFeature Φ n x y - ∫ e, Φ e ∂q‖ ∂(continuation (T.future n) x) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  obtain ⟨B, hB⟩ : ∃ B, ∀ e, ‖Φ e‖ ≤ B := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun e => ‖Φ e‖).bddAbove
    exact ⟨C, fun e => hC ⟨e, rfl⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (88 * B ^ 2 / (ε / 16) ^ 2 + 1)
  have hk0 : 0 < k := by
    have h : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast h
  have hk1 : 88 * B ^ 2 ≤ (ε / 16) ^ 2 * ((n + k : ℕ) : ℝ) := by
    have h1 : 88 * B ^ 2 / (ε / 16) ^ 2 ≤ ((n + k : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rwa [div_le_iff₀' (by positivity)] at h1
  obtain ⟨p, hp0, hp1, hp⟩ := exists_pos_le_historyLaw ha x q k
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp1
  refine ⟨p.toReal * (ε / 4), by positivity, fun T hT hδ => ?_⟩
  set m := ∫ e, Φ e ∂q with hm
  have hbd (N : ℕ) (z : Fin N → E) (c : H) (r : ℕ) : Integrable
      (fun y => ‖T.terminalFeature Φ N z y - c‖ ^ r) (continuation (T.future N) z) := by
    have h1 := (T.stronglyMeasurable_terminalFeature hΦ N z).sub (stronglyMeasurable_const (b := c))
    refine Integrable.of_bound (h1.norm.pow r).aestronglyMeasurable ((B + ‖c‖) ^ r) ?_
    filter_upwards [T.ae_norm_terminalFeature_le ha hΦ hB N z] with y hy
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left hy _)) r
  have hbd1 (N : ℕ) (z : Fin N → E) (c : H) : Integrable
      (fun y => ‖T.terminalFeature Φ N z y - c‖) (continuation (T.future N) z) := by
    simpa only [pow_one] using hbd N z c 1
  let A (z : Fin (n + k) → E) : ℝ :=
    ∫ y, ‖T.terminalFeature Φ (n + k) z y - m‖ ∂(continuation (T.future (n + k)) z)
  have hA0 (z : Fin (n + k) → E) : 0 ≤ A z := integral_nonneg fun _ => norm_nonneg _
  have hc1 : Continuous fun u : H => ‖u - m‖ := by fun_prop
  have hc2 : Continuous fun u : H => ‖u - m‖ ^ 2 := by fun_prop
  have hr1 := T.integral_terminal_restart hΦ n k x (g := fun u => ‖u - m‖) hc1.stronglyMeasurable
    (hbd1 n x m)
  have hr2 := T.integral_terminal_restart hΦ n k x (g := fun u => ‖u - m‖ ^ 2)
    hc2.stronglyMeasurable (hbd n x m 2)
  have key : ∀ᵐ z ∂(historyLaw T n k x),
      ∫ y, ‖T.terminalFeature Φ (n + k) z y - m‖ ^ 2 ∂(continuation (T.future (n + k)) z) ≤
        ε * A z := by
    refine ae_iff_of_countable.2 fun z hz => ?_
    set P := continuation (T.future (n + k)) z with hP
    set c := ∫ e, Φ e ∂(T.opinion (n + k) z) with hc
    have h1 : ‖c - m‖ ≤ A z := by
      have h2 := CovarianceLoss.TraceClass.integral_terminalFeature T ha (n + k) z hΦ
        MemLp.of_discrete
      have h3 : Integrable (T.terminalFeature Φ (n + k) z) P :=
        (CovarianceLoss.TraceClass.memLp_terminalFeature T ha (n + k) z hΦ
          MemLp.of_discrete).integrable (by norm_num)
      have h4 : c - m = ∫ y, (T.terminalFeature Φ (n + k) z y - m) ∂P := by
        rw [integral_sub h3 (integrable_const _), h2, integral_const, probReal_univ, one_smul]
      rw [h4]
      exact norm_integral_le_integral_norm _
    have h5 : A z ≤ ε / 4 := by
      have h6 : (historyLaw T n k x).real {z} * A z ≤ p.toReal * (ε / 4) := by
        refine le_trans ?_ (hr1.symm.trans_le hδ)
        rw [← smul_eq_mul, ← integral_singleton]
        exact setIntegral_le_integral Integrable.of_finite (ae_of_all _ hA0)
      have h7 : p.toReal ≤ (historyLaw T n k x).real {z} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (hp T hT z hz)
      have h8 : p.toReal * A z ≤ p.toReal * (ε / 4) :=
        (mul_le_mul_of_nonneg_right h7 (hA0 z)).trans h6
      exact le_of_mul_le_mul_left h8 hp'
    have h9 := T.terminal_second_le_first ha hΦ hB (Nat.add_pos_right n hk0) z
      (by positivity : 0 < ε / 16) hk1
    have h10 : ∫ y, ‖T.terminalFeature Φ (n + k) z y - c‖ ∂P ≤ A z + ‖c - m‖ := by
      have h11 : ∫ y, ‖T.terminalFeature Φ (n + k) z y - c‖ ∂P ≤
          ∫ y, (‖T.terminalFeature Φ (n + k) z y - m‖ + ‖c - m‖) ∂P := by
        refine integral_mono (hbd1 _ z c) ((hbd1 _ z m).add (integrable_const _)) fun y => ?_
        have h12 := norm_sub_le (T.terminalFeature Φ (n + k) z y - m) (c - m)
        rwa [sub_sub_sub_cancel_right] at h12
      rwa [integral_add (hbd1 _ z m) (integrable_const _), integral_const, probReal_univ,
        one_smul] at h11
    have h13 : ∫ y, ‖T.terminalFeature Φ (n + k) z y - m‖ ^ 2 ∂P ≤
        2 * ∫ y, ‖T.terminalFeature Φ (n + k) z y - c‖ ^ 2 ∂P + 2 * ‖c - m‖ ^ 2 := by
      have h14 : ∫ y, ‖T.terminalFeature Φ (n + k) z y - m‖ ^ 2 ∂P ≤
          ∫ y, (2 * ‖T.terminalFeature Φ (n + k) z y - c‖ ^ 2 + 2 * ‖c - m‖ ^ 2) ∂P := by
        refine integral_mono (hbd _ z m 2) (((hbd _ z c 2).const_mul 2).add (integrable_const _))
          fun y => ?_
        have h15 := norm_add_le (T.terminalFeature Φ (n + k) z y - c) (c - m)
        rw [sub_add_sub_cancel] at h15
        have h16 := pow_le_pow_left₀ (norm_nonneg _) h15 2
        have h17 := sq_nonneg (‖T.terminalFeature Φ (n + k) z y - c‖ - ‖c - m‖)
        simp only
        linarith
      rwa [integral_add ((hbd _ z c 2).const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at h14
    have h18 : ‖c - m‖ ^ 2 ≤ ε / 4 * A z := by
      rw [sq]
      exact mul_le_mul (h1.trans h5) h1 (norm_nonneg _) (by positivity)
    have h19 := mul_le_mul_of_nonneg_left (h10.trans (add_le_add_right h1 (A z)))
      (by positivity : 0 ≤ 2 * (ε / 16))
    linarith
  rw [hr1, hr2, ← integral_const_mul]
  exact integral_mono_ae Integrable.of_finite Integrable.of_finite key

end Moments

end CovarianceLoss.GaussianInterval.HarmonicRule
