import CovarianceLoss.GaussianInterval.PastOccupation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.SubGaussian
















namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Schedule



def testStart (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => testStart m k ^ 3

 
noncomputable def testLength (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊

 
noncomputable def testStop (n : ℕ) : ℕ := n + testLength n

 
noncomputable def refreshStop (n : ℕ) : ℕ := testStop n + n ^ 2

theorem testLength_le (n : ℕ) : testLength n ≤ n := by
  refine Nat.ceil_le.2 ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
  · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)).trans_eq
      (Real.rpow_one _)

theorem rpow_le_testLength (n : ℕ) : (n : ℝ) ^ (3 / 4 : ℝ) ≤ testLength n :=
  Nat.le_ceil _

theorem testLength_pos {n : ℕ} (hn : 0 < n) : 0 < testLength n :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem le_testStop (n : ℕ) : n ≤ testStop n :=
  Nat.le_add_right _ _

theorem testStop_le_refreshStop (n : ℕ) : testStop n ≤ refreshStop n :=
  Nat.le_add_right _ _

 
theorem refreshStop_lt {n : ℕ} (hn : 3 ≤ n) : refreshStop n < n ^ 3 := by
  have h1 := testLength_le n
  rw [refreshStop, testStop]
  nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul hn (le_refl n),
    Nat.mul_le_mul hn (le_refl (n * n))]

variable {m : ℕ} (hm : 3 ≤ m)
include hm

theorem three_le_testStart : ∀ k, 3 ≤ testStart m k
  | 0 => hm
  | k + 1 => (three_le_testStart k).trans (Nat.le_self_pow (by norm_num) _)

theorem refreshStop_lt_testStart_succ (k : ℕ) :
    refreshStop (testStart m k) < testStart m (k + 1) :=
  refreshStop_lt (three_le_testStart hm k)

theorem testStart_strictMono : StrictMono (testStart m) :=
  strictMono_nat_of_lt_succ fun k => ((le_testStop _).trans (testStop_le_refreshStop _)).trans_lt
    (refreshStop_lt_testStart_succ hm k)

theorem two_pow_le_testStart : ∀ k, 2 ^ k ≤ testStart m k
  | 0 => by
    rw [pow_zero]
    exact le_trans (by norm_num) hm
  | k + 1 => by
    have h1 := two_pow_le_testStart k
    have h2 := three_le_testStart hm k
    calc 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
      _ ≤ testStart m k * testStart m k ^ 2 := Nat.mul_le_mul h1 (by nlinarith)
      _ = testStart m (k + 1) := by rw [testStart]; ring

theorem lt_testStart (k : ℕ) : k < testStart m k :=
  Nat.lt_two_pow_self.trans_le (two_pow_le_testStart hm k)

theorem tendsto_testStart : Tendsto (testStart m) atTop atTop :=
  (testStart_strictMono hm).tendsto_atTop

theorem refreshStop_le_testStart {k k' : ℕ} (h : k < k') :
    refreshStop (testStart m k) ≤ testStart m k' :=
  (refreshStop_lt_testStart_succ hm k).le.trans ((testStart_strictMono hm).monotone h)

end Schedule

section Events

 
def blockCount (s : Finset ℕ) (ω : ℕ → Fin 3) : ℕ := #{i ∈ s | ω i ≠ 0}

 
def twoCount (s : Finset ℕ) (ω : ℕ → Fin 3) : ℕ := #{i ∈ s | ω i = 1}



def TestPasses (π : ℝ) (n : ℕ) (ω : ℕ → Fin 3) : Prop :=
  0 < blockCount (Ico n (testStop n)) ω ∧
    |(twoCount (Ico n (testStop n)) ω : ℝ) / blockCount (Ico n (testStop n)) ω - π| ≤
      (n : ℝ) ^ (-(1 / 4) : ℝ)

 
def TestRefreshes (π : ℝ) (m i : ℕ) (ω : ℕ → Fin 3) : Prop :=
  ∃ k, testStop (testStart m k) ≤ i ∧ i < refreshStop (testStart m k) ∧
    TestPasses π (testStart m k) ω

variable {π : ℝ} {m : ℕ}

theorem dependsOn_testPasses (π : ℝ) (n : ℕ) :
    DependsOn (TestPasses π n) (Ico n (testStop n) : Set ℕ) := fun ω ω' h => by
  have h1 : blockCount (Ico n (testStop n)) ω = blockCount (Ico n (testStop n)) ω' := by
    rw [blockCount, blockCount, filter_congr fun i hi => by rw [h i (mem_coe.2 hi)]]
  have h2 : twoCount (Ico n (testStop n)) ω = twoCount (Ico n (testStop n)) ω' := by
    rw [twoCount, twoCount, filter_congr fun i hi => by rw [h i (mem_coe.2 hi)]]
  rw [TestPasses, TestPasses, h1, h2]



theorem dependsOn_testRefreshes (π : ℝ) (m i : ℕ) :
    DependsOn (TestRefreshes π m i) (range i : Set ℕ) := fun ω ω' h => by
  refine propext (exists_congr fun k => and_congr_right fun h1 => and_congr_right fun _ => ?_)
  refine (dependsOn_testPasses π (testStart m k) fun j hj => h j ?_).to_iff
  exact mem_coe.2 (mem_range.2 ((mem_Ico.1 (mem_coe.1 hj)).2.trans_le h1))

 
theorem testRefreshes_iff (hm : 3 ≤ m) {k i : ℕ} {ω : ℕ → Fin 3}
    (h1 : testStop (testStart m k) ≤ i) (h2 : i < refreshStop (testStart m k)) :
    TestRefreshes π m i ω ↔ TestPasses π (testStart m k) ω := by
  refine ⟨fun ⟨k', h3, h4, h5⟩ => ?_, fun h => ⟨k, h1, h2, h⟩⟩
  rcases lt_trichotomy k k' with h | rfl | h
  · have h6 := (refreshStop_le_testStart hm h).trans (le_testStop _)
    omega
  · exact h5
  · have h6 := (refreshStop_le_testStart hm h).trans (le_testStop _)
    omega

 
theorem measurableSet_of_dependsOn {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {D : (ℕ → E) → Prop} {s : Finset ℕ}
    (h : DependsOn D (s : Set ℕ)) : MeasurableSet {ω | D ω} := by
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 h
  have h1 : Measurable ((s : Set ℕ).domRestrict (π := fun _ => E)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact h1 (Set.to_countable {z | g z}).measurableSet

theorem measurableSet_testPasses (π : ℝ) (n : ℕ) : MeasurableSet {ω | TestPasses π n ω} :=
  measurableSet_of_dependsOn (dependsOn_testPasses π n)

 
noncomputable def refreshCount (π : ℝ) (m : ℕ) (ω : ℕ → Fin 3) : ℝ≥0∞ :=
  ∑' k, {ω | TestPasses π (testStart m k) ω}.indicator (fun _ => (testStart m k : ℝ≥0∞) ^ 2) ω

theorem measurable_refreshCount (π : ℝ) (m : ℕ) : Measurable (refreshCount π m) :=
  Measurable.tsum fun _ => measurable_const.indicator (measurableSet_testPasses π _)

open Classical in
 
theorem card_testRefreshes_le (hm : 3 ≤ m) (n : ℕ) (ω : ℕ → Fin 3) :
    (#{i ∈ range n | TestRefreshes π m i ω} : ℝ≥0∞) ≤ refreshCount π m ω := by
  set t : Finset ℕ := {k ∈ range n | TestPasses π (testStart m k) ω} with ht
  have h1 : ({i ∈ range n | TestRefreshes π m i ω} : Finset ℕ) ⊆
      t.biUnion fun k => Ico (testStop (testStart m k)) (refreshStop (testStart m k)) := by
    intro i hi
    obtain ⟨hin, k, h2, h3, h4⟩ := mem_filter.1 hi
    have h5 : k < n :=
      ((lt_testStart hm k).trans_le ((le_testStop _).trans h2)).trans (mem_range.1 hin)
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_range.2 h5, h4⟩, mem_Ico.2 ⟨h2, h3⟩⟩
  have h2 : #{i ∈ range n | TestRefreshes π m i ω} ≤ ∑ k ∈ t, testStart m k ^ 2 := by
    refine (card_le_card h1).trans (card_biUnion_le.trans_eq (sum_congr rfl fun k _ => ?_))
    rw [Nat.card_Ico, refreshStop, Nat.add_sub_cancel_left]
  calc (#{i ∈ range n | TestRefreshes π m i ω} : ℝ≥0∞)
      ≤ ((∑ k ∈ t, testStart m k ^ 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
    _ = ∑ k ∈ t, {ω | TestPasses π (testStart m k) ω}.indicator
          (fun _ => (testStart m k : ℝ≥0∞) ^ 2) ω := by
        push_cast
        refine sum_congr rfl fun k hk => ?_
        rw [Set.indicator_of_mem (show ω ∈ {ω | TestPasses π (testStart m k) ω} from
          (mem_filter.1 hk).2)]
    _ ≤ refreshCount π m ω := sum_le_tsum t

 
theorem refreshCount_sq_le (hm : 3 ≤ m) (ω : ℕ → Fin 3) :
    refreshCount π m ω ^ 2 ≤ ∑' k, {ω | TestPasses π (testStart m k) ω}.indicator
      (fun _ => (testStart m k : ℝ≥0∞) ^ 6) ω := by
  classical
  have h1 (K : ℕ) : (∑ k ∈ range K, if TestPasses π (testStart m k) ω then testStart m k ^ 2
        else 0) ≤ testStart m K ∧
      (∑ k ∈ range K, if TestPasses π (testStart m k) ω then testStart m k ^ 2 else 0) ^ 2 ≤
        ∑ k ∈ range K, if TestPasses π (testStart m k) ω then testStart m k ^ 6 else 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      obtain ⟨h2, h3⟩ := ih
      have h4 : testStart m K + testStart m K ^ 2 ≤ testStart m (K + 1) :=
        (Nat.add_le_add_right (le_testStop _) _).trans
          (refreshStop_lt_testStart_succ hm K).le
      rw [sum_range_succ, sum_range_succ]
      by_cases h : TestPasses π (testStart m K) ω
      · simp only [h, ite_true]
        have h5 := (Nat.add_le_add_right h2 (testStart m K ^ 2)).trans h4
        refine ⟨h5, ((Nat.pow_le_pow_left h5 2).trans_eq ?_).trans (Nat.le_add_left _ _)⟩
        rw [testStart]
        ring
      · simp only [h, ite_false, add_zero]
        exact ⟨h2.trans ((Nat.le_add_right _ _).trans h4), h3⟩
  have h2 (r k : ℕ) : {ω | TestPasses π (testStart m k) ω}.indicator
      (fun _ => (testStart m k : ℝ≥0∞) ^ r) ω =
        ((if TestPasses π (testStart m k) ω then testStart m k ^ r else 0 : ℕ) : ℝ≥0∞) := by
    by_cases h : TestPasses π (testStart m k) ω
    · rw [Set.indicator_of_mem (by exact h), ite_eq_left h]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem (by exact h), ite_eq_right h]
      rfl
  refine le_of_tendsto' (ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_nat_tsum _)) fun K => ?_
  refine le_trans ?_ (sum_le_tsum (range K))
  simp only [h2]
  exact_mod_cast (h1 K).2

end Events

section Score



def splitScore (π : ℝ) (y : Fin 3) : ℝ :=
  (if y = 1 then 1 else 0) - π * if y = 0 then 0 else 1

variable {π : ℝ}

theorem splitScore_mem (hπ : π ∈ Set.Icc (0 : ℝ) 1) (y : Fin 3) :
    splitScore π y ∈ Set.Icc (-π) (-π + 1) := by
  have h : splitScore π y = 0 ∨ splitScore π y = 1 - π ∨ splitScore π y = -π := by
    fin_cases y <;> simp [splitScore]
  rcases h with h | h | h <;> rw [h] <;> constructor <;> linarith [hπ.1, hπ.2]

theorem abs_splitScore_le (hπ : π ∈ Set.Icc (0 : ℝ) 1) (y : Fin 3) : |splitScore π y| ≤ 1 := by
  obtain ⟨h1, h2⟩ := splitScore_mem hπ y
  exact abs_le.2 ⟨by linarith [hπ.2], by linarith [hπ.1]⟩

theorem integral_splitScore (π : ℝ) (P : Measure (Fin 3)) [IsProbabilityMeasure P] :
    ∫ y, splitScore π y ∂P = P.real {1} - π * (P.real {1} + P.real {2}) := by
  rw [integral_fintype .of_finite, Fin.sum_univ_three]
  simp [splitScore]
  ring

theorem sum_splitScore (π : ℝ) (s : Finset ℕ) (ω : ℕ → Fin 3) :
    ∑ i ∈ s, splitScore π (ω i) = twoCount s ω - π * blockCount s ω := by
  simp only [splitScore, sum_sub_distrib, ← mul_sum, twoCount, blockCount, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_not]

 
theorem TestPasses.abs_sum_splitScore_le {n : ℕ} {ω : ℕ → Fin 3} (h : TestPasses π n ω) :
    |∑ i ∈ Ico n (testStop n), splitScore π (ω i)| ≤
      (n : ℝ) ^ (-(1 / 4) : ℝ) * testLength n := by
  obtain ⟨h1, h2⟩ := h
  set N := blockCount (Ico n (testStop n)) ω with hN
  have h3 : (0 : ℝ) < N := by exact_mod_cast h1
  have h4 : (N : ℝ) ≤ testLength n := by
    have h5 : N ≤ #(Ico n (testStop n)) := card_filter_le _ _
    rw [Nat.card_Ico, testStop, Nat.add_sub_cancel_left] at h5
    exact_mod_cast h5
  have h5 : (twoCount (Ico n (testStop n)) ω : ℝ) - π * N =
      (twoCount (Ico n (testStop n)) ω / N - π) * N := by
    field_simp
  rw [sum_splitScore, h5, abs_mul, abs_of_pos h3]
  exact mul_le_mul h2 h4 h3.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

 
theorem testPasses_of_score {n : ℕ} {ω : ℕ → Fin 3} {b : ℝ} (hb : 0 < b)
    (h1 : b ≤ blockCount (Ico n (testStop n)) ω)
    (h2 : |∑ i ∈ Ico n (testStop n), splitScore π (ω i)| ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) * b) :
    TestPasses π n ω := by
  set N := blockCount (Ico n (testStop n)) ω with hN
  have h3 : (0 : ℝ) < N := hb.trans_le h1
  refine ⟨by exact_mod_cast h3, ?_⟩
  have h5 : (twoCount (Ico n (testStop n)) ω : ℝ) / N - π =
      (∑ i ∈ Ico n (testStop n), splitScore π (ω i)) / N := by
    rw [sum_splitScore, ← hN]
    field_simp
  rw [h5, abs_div, abs_of_pos h3, div_le_iff₀ h3]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _))

end Score

section External



theorem measureReal_sum_le_half {E : Type*} [MeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {g : E → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ y, g y ∈ Set.Icc c (c + 1)) (h0 : 0 ≤ ∫ y, g y ∂P) (s : Finset ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ∑ i ∈ s, g (ω i) ≤ (∫ y, g y ∂P) * #s / 2} ≤
        Real.exp (-((∫ y, g y ∂P) ^ 2 * #s / 2)) := by
  set δ := ∫ y, g y ∂P with hδ
  have hm : Measurable fun y => δ - g y := measurable_const.sub hg
  have hi : Integrable g P := by
    refine Integrable.of_bound hg.aestronglyMeasurable (|c| + 1) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hc y).1, neg_abs_le c], by linarith [(hc y).2, le_abs_self c]⟩
  have h1 (i : ℕ) : HasSubgaussianMGF (fun ω : ℕ → E => δ - g (ω i)) (1 / 4)
      (Measure.infinitePi fun _ : ℕ => P) := by
    have h2 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := Measure.infinitePi fun _ : ℕ => P) (X := fun ω : ℕ → E => δ - g (ω i))
      (a := δ - c - 1) (b := δ - c) (hm.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun ω => ⟨by linarith [(hc (ω i)).2], by linarith [(hc (ω i)).1]⟩)
      ((identDistrib_eval (P := P) hm i).integral_eq.trans (by
        rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
          sub_self]))
    have h3 : (‖δ - c - (δ - c - 1)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      rw [show δ - c - (δ - c - 1) = 1 by ring, nnNorm_one]
      norm_num
    rwa [h3] at h2
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ y => δ - g y) fun _ => hm)
    (c := fun _ => 1 / 4) (s := s) (fun i _ => h1 i) (ε := δ * #s / 2) (by positivity)
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (h2.trans_eq ?_)
  · rw [Set.mem_ofPred_eq] at hω ⊢
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  · congr 1
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have h3 : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      rw [sum_const, nsmul_eq_mul]
      push_cast
      field_simp
      ring

variable {π : ℝ} {m : ℕ} (P : Measure (Fin 3)) [IsProbabilityMeasure P]



theorem measureReal_testPasses_le (hπ : π ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    (h : (n : ℝ) ^ (-(1 / 4) : ℝ) ≤ |∫ y, splitScore π y ∂P| / 2) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | TestPasses π n ω} ≤
      Real.exp (-((∫ y, splitScore π y ∂P) ^ 2 * testLength n / 2)) := by
  set δ := ∫ y, splitScore π y ∂P with hδ
  have hm : Measurable (splitScore π) := measurable_of_countable _
  have hcard : #(Ico n (testStop n)) = testLength n := by
    rw [Nat.card_Ico, testStop, Nat.add_sub_cancel_left]
  have h1 {ω : ℕ → Fin 3} (hω : TestPasses π n ω) :
      |∑ i ∈ Ico n (testStop n), splitScore π (ω i)| ≤ |δ| * testLength n / 2 := by
    refine hω.abs_sum_splitScore_le.trans ?_
    calc (n : ℝ) ^ (-(1 / 4) : ℝ) * testLength n ≤ |δ| / 2 * testLength n :=
          mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
      _ = |δ| * testLength n / 2 := by ring
  rcases le_total 0 δ with h0 | h0
  · have h2 := measureReal_sum_le_half (P := P) hm (splitScore_mem hπ) h0 (Ico n (testStop n))
    rw [hcard, ← hδ] at h2
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans h2
    have h3 := (le_abs_self _).trans (h1 hω)
    rwa [abs_of_nonneg h0] at h3
  · have h4 : ∫ y, -splitScore π y ∂P = -δ := by rw [integral_neg]
    have h2 := measureReal_sum_le_half (P := P) hm.neg (c := π - 1)
      (fun y => ⟨by simp only [Pi.neg_apply]; linarith [(splitScore_mem hπ y).2],
        by simp only [Pi.neg_apply]; linarith [(splitScore_mem hπ y).1]⟩)
      (by simp only [Pi.neg_apply]; rw [h4]; linarith) (Ico n (testStop n))
    simp only [Pi.neg_apply, sum_neg_distrib] at h2
    rw [h4, hcard, neg_sq] at h2
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans h2
    have h3 := (neg_le_abs _).trans (h1 hω)
    rwa [abs_of_nonpos h0] at h3

theorem tendsto_rpow_testStart (hm : 3 ≤ m) :
    Tendsto (fun k => (testStart m k : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_testStart hm))

 
theorem summable_testStart_pow_mul_exp (hm : 3 ≤ m) (r : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k => (testStart m k : ℝ) ^ r *
      Real.exp (-(c * testLength (testStart m k))) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (r + 1) * Real.exp (-(c * testLength n))) atTop
      (𝓝 0) := by
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((r + 1 : ℕ) / (3 / 4)) c hc).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ (by norm_num), Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (rpow_le_testLength n) hc.le
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [(h1.comp (tendsto_testStart hm)).eventually_le_const one_pos] with k hk
  have h2 : (0 : ℝ) < testStart m k := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (three_le_testStart hm k)
  have h3 : (2 : ℝ) ^ k ≤ testStart m k := by exact_mod_cast two_pow_le_testStart hm k
  rw [Function.comp_apply, pow_succ, mul_right_comm] at hk
  rw [Real.norm_of_nonneg (by positivity), one_div, inv_pow]
  calc _ ≤ (testStart m k : ℝ)⁻¹ := by rwa [← one_div, le_div_iff₀ h2]
    _ ≤ (2 ^ k)⁻¹ := inv_anti₀ (by positivity) h3

 
theorem lintegral_refreshCount_sq_lt_top (hm : 3 ≤ m) (hπ : π ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∫ y, splitScore π y ∂P ≠ 0) :
    ∫⁻ ω, refreshCount π m ω ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) < ∞ := by
  set δ := ∫ y, splitScore π y ∂P with hδdef
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have h1 : Summable fun k => (testStart m k : ℝ) ^ 6 *
      μ.real {ω | TestPasses π (testStart m k) ω} := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_testStart_pow_mul_exp hm 6 (c := δ ^ 2 / 2) (by positivity)) ?_
    filter_upwards [(tendsto_rpow_testStart hm).eventually_le_const
      (show 0 < |δ| / 2 by positivity)] with k hk
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left
      ((measureReal_testPasses_le P hπ hk).trans_eq ?_) (by positivity)
    congr 1
    ring
  calc ∫⁻ ω, refreshCount π m ω ^ 2 ∂μ
      ≤ ∫⁻ ω, ∑' k, {ω | TestPasses π (testStart m k) ω}.indicator
          (fun _ => (testStart m k : ℝ≥0∞) ^ 6) ω ∂μ := lintegral_mono fun ω =>
        refreshCount_sq_le hm ω
    _ = ∑' k, (testStart m k : ℝ≥0∞) ^ 6 * μ {ω | TestPasses π (testStart m k) ω} := by
        rw [lintegral_tsum fun k => (measurable_const.indicator
          (measurableSet_testPasses π _)).aemeasurable]
        exact tsum_congr fun k => lintegral_indicator_const (measurableSet_testPasses π _) _
    _ = ∑' k, ENNReal.ofReal ((testStart m k : ℝ) ^ 6 *
          μ.real {ω | TestPasses π (testStart m k) ω}) := by
        refine tsum_congr fun k => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ < ∞ := h1.tsum_ofReal_lt_top

 
theorem ae_refreshCount_lt_top (hm : 3 ≤ m) (hπ : π ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∫ y, splitScore π y ∂P ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), refreshCount π m ω < ∞ := by
  filter_upwards [ae_lt_top ((measurable_refreshCount π m).pow_const 2)
    (lintegral_refreshCount_sq_lt_top P hm hπ hδ).ne] with ω hω
  exact (ENNReal.pow_lt_top_iff.1 hω).resolve_right two_ne_zero

end External

end CovarianceLoss.Interior
