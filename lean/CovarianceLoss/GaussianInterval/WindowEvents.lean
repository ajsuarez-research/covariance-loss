import CovarianceLoss.GaussianInterval.TriggerContiguity
import CovarianceLoss.GaussianInterval.WindowPearson
import CovarianceLoss.Interior.VanishingDisplacement












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.Interior
open HarmonicRule (polyaRule)
open StatLean.MultipleTesting (chiSquared isProbabilityMeasure_chiSquared variance_chiSquared)
open scoped ENNReal NNReal Topology

universe u

section Diagonal



theorem exists_diagonal {X : Type*} [PseudoMetricSpace X] {u : ℕ → ℕ → X} {v : ℕ → X} {l : X}
    (h : ∀ J, Tendsto (u J) atTop (𝓝 (v J))) (hv : Tendsto v atTop (𝓝 l)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun n => u (k n) n) atTop (𝓝 l) := by
  classical
  have h1 (J : ℕ) : ∃ N : ℕ, ∀ n ≥ N, dist (u J n) (v J) < 1 / ((J : ℝ) + 1) :=
    Metric.tendsto_atTop.1 (h J) _ Nat.one_div_pos_of_nat
  choose N hN using h1
  set k : ℕ → ℕ := fun n => Nat.findGreatest (fun J => N J ≤ n) n with hk
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (max K (N K))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hkN : ∀ᶠ n in atTop, N (k n) ≤ n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact Nat.findGreatest_spec (P := fun J => N J ≤ n) (Nat.zero_le n) hn
  refine ⟨k, hkt, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h2 : Tendsto (fun n => 1 / (((k n : ℕ) : ℝ) + 1) + dist (v (k n)) l) atTop (𝓝 0) := by
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hkt
    have h4 := (tendsto_iff_dist_tendsto_zero.1 hv).comp hkt
    simpa using h3.add h4
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h2
  filter_upwards [hkN] with n hn
  exact (dist_triangle _ (v (k n)) _).trans (add_le_add (hN (k n) n hn).le le_rfl)

end Diagonal

section ChiSquared

variable (J : ℕ) [NeZero J]

theorem chiSquared_deviation_le {δ : ℝ} (hδ : 0 < δ) :
    (chiSquared J).real {t | δ ≤ |t - J|} ≤ 2 * J / δ ^ 2 := by
  have hJ : 0 < J := Nat.pos_of_neZero J
  have hv := variance_chiSquared hJ
  have hi : Integrable (fun t : ℝ => (t - J) ^ 2) (chiSquared J) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hv]
    positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := chiSquared J)
    (ae_of_all _ fun t : ℝ => sq_nonneg (t - J)) hi (δ ^ 2)
  rw [hv] at h1
  have h2 : {t : ℝ | δ ≤ |t - J|} = {t : ℝ | δ ^ 2 ≤ (t - J) ^ 2} := by
    ext t
    simp only [mem_ofPred_eq]
    rw [← sq_abs (t - J)]
    exact (pow_le_pow_iff_left₀ hδ.le (abs_nonneg _) two_ne_zero).symm
  rw [h2, le_div_iff₀ (by positivity), mul_comm]
  exact h1

 
theorem chiSquared_gt_le : (chiSquared J).real (Ioi (2 * J)) ≤ 2 / J := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_neZero J
  have h1 : Ioi (2 * (J : ℝ)) ⊆ {t : ℝ | (J : ℝ) ≤ |t - J|} := fun t ht => by
    rw [mem_Ioi] at ht
    rw [mem_ofPred_eq]
    refine le_trans ?_ (le_abs_self _)
    linarith
  refine (measureReal_mono h1 (measure_ne_top _ _)).trans
    ((chiSquared_deviation_le J hJ).trans (le_of_eq ?_))
  field_simp

 
theorem le_chiSquared_gt : 1 - 18 / J ≤ (chiSquared J).real (Ioi (2 * J / 3)) := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_neZero J
  have h0 : (Ioi (2 * (J : ℝ) / 3))ᶜ ⊆ {t : ℝ | (J : ℝ) / 3 ≤ |t - J|} := fun t ht => by
    rw [mem_compl_iff, mem_Ioi, not_lt] at ht
    rw [mem_ofPred_eq, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have h1 : (chiSquared J).real (Ioi (2 * J / 3))ᶜ ≤ 18 / J := by
    refine (measureReal_mono h0 (measure_ne_top _ _)).trans
      ((chiSquared_deviation_le J (by positivity : (0 : ℝ) < J / 3)).trans (le_of_eq ?_))
    field_simp
    norm_num
  rw [measureReal_compl measurableSet_Ioi, probReal_univ] at h1
  linarith

end ChiSquared

section Events

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

theorem measurable_pearson (P : Measure E) [IsProbabilityMeasure P] {J : ℕ} {c : E → Fin (J + 1)}
    (hc : Measurable c) (n : ℕ) : Measurable (pearson P c (n := n)) := by
  have h1 : pearson P c (n := n) = fun x => ‖normalizedCells P c x‖ ^ 2 :=
    funext fun x => (norm_sq_normalizedCells P x).symm
  rw [h1]
  exact (measurable_normalizedCells P hc n).norm.pow_const 2



theorem tendstoInDistribution_pearson_block {J : ℕ} [NeZero J] {c : E → Fin (J + 1)}
    (hp : PositiveCells P c) : TendstoInDistribution
      (fun n (ω : ℕ → E) => pearson P c (nextBlock n ω)) atTop (fun t => t)
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (chiSquared J) := by
  have h := tendstoInDistribution_pearson (σ := 1) measurable_nextBlock hp
    (μ := fun _ => Measure.infinitePi fun _ : ℕ => P) fun f B hf hB => by
      rw [one_pow]
      exact tendsto_block_charFun hf hB
  simpa only [one_pow, one_mul] using h

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a)



theorem tendstoInDistribution_pearson_hybrid {J : ℕ} [NeZero J] {c : E → Fin (J + 1)}
    (hp : PositiveCells P c) : TendstoInDistribution
      (fun n (ω : ℕ → E) => pearson P c (nextBlock n ω)) atTop (fun t => 3 * t)
        (fun n => hybridLaw (polyaRule Q₀ ha) P n) (chiSquared J) := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := tendstoInDistribution_pearson (σ := √3) measurable_nextBlock hp
    (μ := fun n => hybridLaw (polyaRule Q₀ ha) P n) fun f B hf hB => by
      rw [h3]
      exact HarmonicRule.tendsto_hybrid_block_charFun Q₀ ha hf hB
  simpa only [h3] using h




theorem exists_separating_events (hP : ∀ J : ℕ, ∃ c : E → Fin (J + 1), PositiveCells P c) :
    ∃ A : ℕ → Set (ℕ → E), (∀ n, MeasurableSet[prefixFiltration E (2 * n)] (A n)) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) (A n)) atTop (𝓝 0) ∧
      Tendsto (fun n => hybridLaw (polyaRule Q₀ ha) P n (A n)) atTop (𝓝 1) := by
  choose c hc using fun J : ℕ => hP (J + 1)
  set S : ℕ → ℕ → Set (ℕ → E) := fun J n =>
    {ω | 2 * ((J + 1 : ℕ) : ℝ) < pearson P (c J) (nextBlock n ω)} with hS
  have hSm (J n : ℕ) : MeasurableSet[prefixFiltration E (2 * n)] (S J n) :=
    ((measurable_pearson P (hc J).measurable n).comp (measurable_nextBlock_prefix n))
      (measurableSet_Ioi (a := 2 * ((J + 1 : ℕ) : ℝ)))
  set u : ℕ → ℕ → ℝ × ℝ := fun J n => ((Measure.infinitePi fun _ : ℕ => P).real (S J n),
    (hybridLaw (polyaRule Q₀ ha) P n).real (S J n)) with hu
  set v : ℕ → ℝ × ℝ := fun J =>
    ((chiSquared (J + 1)).real (Ioi (2 * ((J + 1 : ℕ) : ℝ))),
      (chiSquared (J + 1)).real (Ioi (2 * ((J + 1 : ℕ) : ℝ) / 3))) with hv
  have h1 (J : ℕ) : Tendsto (u J) atTop (𝓝 (v J)) := by
    have h3 := tendsto_measure_pearson_gt (κ := 1) one_pos
      (by simpa only [one_mul] using tendstoInDistribution_pearson_block (hc J))
        (2 * ((J + 1 : ℕ) : ℝ))
    rw [div_one] at h3
    have h4 := tendsto_measure_pearson_gt three_pos
      (tendstoInDistribution_pearson_hybrid Q₀ ha (hc J)) (2 * ((J + 1 : ℕ) : ℝ))
    exact Tendsto.prodMk_nhds ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3)
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h4)
  have hlim (C : ℝ) : Tendsto (fun J : ℕ => C / ((J + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto v atTop (𝓝 ((0 : ℝ), (1 : ℝ))) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact squeeze_zero (fun J => measureReal_nonneg) (fun J => chiSquared_gt_le (J + 1)) (hlim 2)
    · have h3 : Tendsto (fun J : ℕ => 1 - 18 / ((J + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        simpa using (hlim 18).const_sub 1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds
        (fun J => le_chiSquared_gt (J + 1)) fun J => measureReal_le_one
  obtain ⟨k, -, hk⟩ := exists_diagonal h1 h2
  refine ⟨fun n => S (k n) n, fun n => hSm _ _, ?_, ?_⟩
  · have h3 := ENNReal.tendsto_ofReal ((continuous_fst.tendsto _).comp hk)
    simpa [hu, Function.comp_def] using h3
  · have h3 := ENNReal.tendsto_ofReal ((continuous_snd.tendsto _).comp hk)
    simpa [hu, Function.comp_def] using h3

 
theorem not_windowContiguity_polyaRule
    (hP : ∀ J : ℕ, ∃ c : E → Fin (J + 1), PositiveCells P c) :
    ¬ WindowContiguity (polyaRule Q₀ ha) P 2 := by
  intro h
  obtain ⟨A, hA, h0, h1⟩ := exists_separating_events Q₀ ha hP
  have h2 := h A (fun n => by
    have h3 : ⌊(2 : ℝ) * n⌋₊ = 2 * n := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * n)
    rw [h3]
    exact hA n) h0
  exact zero_ne_one (tendsto_nhds_unique h2 h1)

end Events

end CovarianceLoss.GaussianInterval
