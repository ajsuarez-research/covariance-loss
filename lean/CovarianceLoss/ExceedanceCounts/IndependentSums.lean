import CovarianceLoss.FourthMixture
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Intervention.Exceedance













namespace CovarianceLoss.ExceedanceCounts

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet CovarianceLoss.Intervention
open scoped Topology RealInnerProductSpace

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Φ : E → H} {B L : ℝ}

 
def featureSum (Φ : E → H) (n : ℕ) (ω : ℕ → E) : H := ∑ i ∈ range n, Φ (ω i)

omit [MeasurableSpace E] [InnerProductSpace ℝ H] in
theorem featureSum_succ (Φ : E → H) (n : ℕ) (ω : ℕ → E) :
    featureSum Φ (n + 1) ω = featureSum Φ n ω + Φ (ω n) := sum_range_succ _ _

omit [MeasurableSpace E] [InnerProductSpace ℝ H] in
theorem featureSum_eq (Φ : E → H) (n : ℕ) (ω : ℕ → E) :
    featureSum Φ n ω = ∑ i : Fin n, Φ (samplePrefix n ω i) :=
  (Fin.sum_univ_eq_sum_range (fun i => Φ (ω i)) n).symm

omit [InnerProductSpace ℝ H] in
theorem stronglyMeasurable_featureSum (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable (featureSum Φ n) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ => hΦ.comp_measurable (measurable_pi_apply i)

omit [MeasurableSpace E] [InnerProductSpace ℝ H] in
theorem norm_featureSum_le (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    ‖featureSum Φ n ω‖ ≤ n * B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hB (ω i)).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

variable [IsProbabilityMeasure P]

section Moments

omit [InnerProductSpace ℝ H] in
theorem integrable_norm_featureSum_pow (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (n k : ℕ) : Integrable (fun ω => ‖featureSum Φ n ω‖ ^ k) (Measure.infinitePi fun _ : ℕ => P) :=
  Integrable.of_bound ((stronglyMeasurable_featureSum hΦ n).norm.pow k).aestronglyMeasurable
    ((n * B) ^ k) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_featureSum_le hB n ω) k)

omit [InnerProductSpace ℝ H] in
 
theorem integral_norm_featureSum_succ_pow (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (n k : ℕ) : ∫ ω, ‖featureSum Φ (n + 1) ω‖ ^ k ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ ω, ∫ y, ‖featureSum Φ n ω + Φ y‖ ^ k ∂P ∂(Measure.infinitePi fun _ : ℕ => P) := by
  have hm : StronglyMeasurable fun z : (Fin n → E) × E => ‖∑ i, Φ (z.1 i) + Φ z.2‖ ^ k :=
    ((Finset.stronglyMeasurable_fun_sum _ fun i _ => hΦ.comp_measurable
      ((measurable_pi_apply i).comp measurable_fst)).add (hΦ.comp_measurable
        measurable_snd)).norm.pow k
  have h1 := integral_prefix_next P (n := n) (g := fun x y => ‖∑ i, Φ (x i) + Φ y‖ ^ k) hm
    (C := (n * B + B) ^ k) fun x y => by
      rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ?_ (hB y))) k
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hB (x i)).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [← featureSum_eq, ← featureSum_succ] using h1

variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem integral_featureSum_eq_zero (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h0 : ∫ y, Φ y ∂P = 0) (n : ℕ) :
    ∫ ω, featureSum Φ n ω ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := by
  have hi : Integrable Φ P := Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hi' (i : ℕ) : Integrable (fun ω : ℕ → E => Φ (ω i)) (Measure.infinitePi fun _ : ℕ => P) :=
    (h i).integrable_comp_of_integrable hi
  simp only [featureSum]
  rw [integral_finsetSum _ fun i _ => hi' i]
  refine sum_eq_zero fun i _ => ?_
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P) (φ := fun ω : ℕ → E => ω i)
    (h i).measurable.aemeasurable (f := Φ) (by rw [(h i).map_eq]; exact hi.aestronglyMeasurable)
  rw [← h1, (h i).map_eq, h0]

 
theorem integral_norm_featureSum_sq (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h0 : ∫ y, Φ y ∂P = 0) (n : ℕ) :
    ∫ ω, ‖featureSum Φ n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      n * ∫ y, ‖Φ y‖ ^ 2 ∂P := by
  have hL : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hi := hL.integrable one_le_two
  induction n with
  | zero => simp [featureSum]
  | succ n ih =>
    have h1 (z : H) : ∫ y, ‖z + Φ y‖ ^ 2 ∂P = ‖z‖ ^ 2 + ∫ y, ‖Φ y‖ ^ 2 ∂P := by
      have i1 : Integrable (fun y => 2 * ⟪z, Φ y⟫) P := (hi.const_inner z).const_mul 2
      have i2 : Integrable (fun y => ‖Φ y‖ ^ 2) P := hL.norm.integrable_sq
      have i3 : Integrable (fun y => ‖z‖ ^ 2 + 2 * ⟪z, Φ y⟫) P := (integrable_const _).add i1
      calc ∫ y, ‖z + Φ y‖ ^ 2 ∂P = ∫ y, (‖z‖ ^ 2 + 2 * ⟪z, Φ y⟫ + ‖Φ y‖ ^ 2) ∂P :=
            integral_congr_ae (ae_of_all _ fun y => norm_add_sq_real z (Φ y))
        _ = ‖z‖ ^ 2 + 2 * ⟪z, ∫ y, Φ y ∂P⟫ + ∫ y, ‖Φ y‖ ^ 2 ∂P := by
            rw [integral_add i3 i2, integral_add (integrable_const _) i1, integral_const,
              probReal_univ, one_smul, integral_const_mul, integral_inner hi]
        _ = _ := by rw [h0, inner_zero_right, mul_zero, add_zero]
    rw [integral_norm_featureSum_succ_pow hΦ hB]
    simp only [h1]
    rw [integral_add (integrable_norm_featureSum_pow hΦ hB n 2) (integrable_const _), ih,
      integral_const, probReal_univ, one_smul]
    push_cast
    ring



theorem integral_norm_featureSum_pow_four_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h0 : ∫ y, Φ y ∂P = 0) (n : ℕ) :
    ∫ ω, ‖featureSum Φ n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      n * ∫ y, ‖Φ y‖ ^ 4 ∂P + 3 * n ^ 2 * (∫ y, ‖Φ y‖ ^ 2 ∂P) ^ 2 := by
  have hL : MemLp Φ 2 P := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  induction n with
  | zero => simp [featureSum]
  | succ n ih =>
    set S := Measure.infinitePi fun _ : ℕ => P
    set w := ∫ y, ‖Φ y‖ ^ 2 ∂P with hw
    have hw0 : 0 ≤ w := integral_nonneg fun y => sq_nonneg _
    have h1 := independent_fourth_integral (P := P) (Q := S) hΦ hB h0
      (stronglyMeasurable_featureSum hΦ n) (norm_featureSum_le hB n)
      (integral_featureSum_eq_zero hΦ hB h0 n) 1 1
    have h2 : ∫ ω, ∫ y, ⟪featureSum Φ n ω, Φ y⟫ ^ 2 ∂P ∂S ≤ n * w * w := by
      have h3 (z : H) : ∫ y, ⟪z, Φ y⟫ ^ 2 ∂P ≤ ‖z‖ ^ 2 * w := by
        rw [hw, ← integral_const_mul]
        refine integral_mono (hL.const_inner (𝕜 := ℝ) z).integrable_sq
          (hL.norm.integrable_sq.const_mul _) fun y => ?_
        simp only
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      rw [← integral_norm_featureSum_sq hΦ hB h0 n, ← integral_mul_const]
      exact integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun y => sq_nonneg _)
        ((integrable_norm_featureSum_pow hΦ hB n 2).mul_const w) (ae_of_all _ fun ω => h3 _)
    rw [integral_norm_featureSum_succ_pow hΦ hB]
    simp only [one_smul, one_pow, one_mul, ← hw] at h1
    simp only [add_comm (featureSum Φ n _)]
    rw [h1, integral_norm_featureSum_sq hΦ hB h0 n]
    push_cast
    nlinarith [mul_nonneg hw0 hw0]

end Moments

section Truncation

variable [CompleteSpace H]

 
noncomputable def truncated (Φ : E → H) (L : ℝ) : E → H := {y | ‖Φ y‖ ≤ L}.indicator Φ

omit [MeasurableSpace E] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem truncated_of_le {y : E} (h : ‖Φ y‖ ≤ L) : truncated Φ L y = Φ y :=
  Set.indicator_of_mem (show y ∈ {y | ‖Φ y‖ ≤ L} from h) Φ

omit [MeasurableSpace E] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem truncated_of_lt {y : E} (h : L < ‖Φ y‖) : truncated Φ L y = 0 :=
  Set.indicator_of_notMem (fun h' : ‖Φ y‖ ≤ L => not_lt.2 h' h) Φ

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem stronglyMeasurable_truncated (hΦ : StronglyMeasurable Φ) (L : ℝ) :
    StronglyMeasurable (truncated Φ L) :=
  hΦ.indicator (measurableSet_le hΦ.norm.measurable measurable_const)

omit [MeasurableSpace E] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem norm_truncated_le (hL : 0 ≤ L) (y : E) : ‖truncated Φ L y‖ ≤ L := by
  rcases le_or_gt ‖Φ y‖ L with h | h
  · rwa [truncated_of_le h]
  · rwa [truncated_of_lt h, norm_zero]

omit [MeasurableSpace E] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem norm_truncated_le_norm (y : E) : ‖truncated Φ L y‖ ≤ ‖Φ y‖ := by
  rcases le_or_gt ‖Φ y‖ L with h | h
  · rw [truncated_of_le h]
  · rw [truncated_of_lt h, norm_zero]
    exact norm_nonneg _

omit [CompleteSpace H] in
 
theorem mul_norm_integral_truncated_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (hL : 0 < L) :
    L * ‖∫ y, truncated Φ L y ∂P‖ ≤ ∫ y, ‖Φ y‖ ^ 2 ∂P := by
  have hT : Integrable (truncated Φ L) P :=
    Integrable.of_bound (stronglyMeasurable_truncated hΦ L).aestronglyMeasurable L
      (ae_of_all _ (norm_truncated_le hL.le))
  have h1 : ∫ y, truncated Φ L y ∂P = ∫ y, (truncated Φ L y - Φ y) ∂P := by
    rw [integral_sub hT (hi.integrable one_le_two), h0, sub_zero]
  rw [h1, ← le_div_iff₀' hL, div_eq_inv_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.integrable_sq.const_mul _) (ae_of_all _ fun y => ?_)
  rw [← div_eq_inv_mul, le_div_iff₀ hL]
  rcases le_or_gt ‖Φ y‖ L with h | h
  · rw [truncated_of_le h, sub_self, norm_zero, zero_mul]
    positivity
  · rw [truncated_of_lt h, zero_sub, norm_neg, sq]
    exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)




theorem measureReal_lt_norm_featureSum_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (h0 : ∫ y, Φ y ∂P = 0) (hL : 0 < L) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | L < ‖featureSum Φ n ω‖} ≤
      min 1 (80 * (n * ∫ y, ‖Φ y‖ ^ 2 ∂P) ^ 2 / L ^ 4) + n * P.real {y | L < ‖Φ y‖} +
        128 * n * (∫ y, ‖truncated Φ L y‖ ^ 4 ∂P) / L ^ 4 := by
  set S := Measure.infinitePi fun _ : ℕ => P
  set v := ∫ y, ‖Φ y‖ ^ 2 ∂P with hv
  set κ := ∫ y, ‖truncated Φ L y‖ ^ 4 ∂P with hκ
  have hv0 : 0 ≤ v := integral_nonneg fun y => sq_nonneg _
  have hκ0 : 0 ≤ κ := integral_nonneg fun y => by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : {ω : ℕ → E | L < ‖featureSum Φ 0 ω‖} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have h2 : L < ‖featureSum Φ 0 ω‖ := hω
      rw [featureSum, range_zero, sum_empty, norm_zero] at h2
      exact lt_asymm hL h2
    rw [h1, measureReal_empty]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : 0 ≤ n * P.real {y | L < ‖Φ y‖} := by positivity
  have hK : 0 ≤ 128 * n * κ / L ^ 4 := by positivity
  rcases lt_or_ge (L ^ 2) (2 * (n * v)) with hlarge | hsmall
  · have h1 : 1 ≤ 80 * (n * v) ^ 2 / L ^ 4 := by
      rw [one_le_div (by positivity)]
      nlinarith [sq_nonneg L]
    rw [min_eq_left h1]
    linarith [measureReal_le_one (μ := S) (s := {ω | L < ‖featureSum Φ n ω‖})]
  set T := truncated Φ L
  set q := ∫ y, T y ∂P with hq
  have hTm : StronglyMeasurable T := stronglyMeasurable_truncated hΦ L
  have hTL (y : E) : ‖T y‖ ≤ L := norm_truncated_le hL.le y
  have hTi : Integrable T P := Integrable.of_bound hTm.aestronglyMeasurable L (ae_of_all _ hTL)
  have hT2 : MemLp T 2 P := MemLp.of_bound hTm.aestronglyMeasurable L (ae_of_all _ hTL)
  have hT4 : Integrable (fun y => ‖T y‖ ^ 4) P :=
    Integrable.of_bound (hTm.norm.pow 4).aestronglyMeasurable (L ^ 4) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hTL y) 4)
  have hqL : L * ‖q‖ ≤ v := mul_norm_integral_truncated_le hΦ hi h0 hL
  have hnq : n * ‖q‖ ≤ L / 2 := by
    have h1 : L * (n * ‖q‖) ≤ L * (L / 2) := by nlinarith
    exact le_of_mul_le_mul_left h1 hL
  have hnq2 : n * ‖q‖ ^ 2 ≤ v / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hnq (norm_nonneg q)
    nlinarith
  set Ψ : E → H := fun y => T y - q with hΨ
  have hΨm : StronglyMeasurable Ψ := hTm.sub stronglyMeasurable_const
  have hΨB (y : E) : ‖Ψ y‖ ≤ L + ‖q‖ := (norm_sub_le _ _).trans (add_le_add (hTL y) le_rfl)
  have hΨ0 : ∫ y, Ψ y ∂P = 0 := by
    rw [hΨ, integral_sub hTi (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hΨ2 : ∫ y, ‖Ψ y‖ ^ 2 ∂P ≤ v := by
    have h1 (y : E) : ‖Ψ y‖ ^ 2 = ‖T y‖ ^ 2 - 2 * ⟪q, T y⟫ + ‖q‖ ^ 2 := by
      rw [hΨ, norm_sub_sq_real, real_inner_comm]
    have i1 : Integrable (fun y => ‖T y‖ ^ 2) P := hT2.norm.integrable_sq
    have i2 : Integrable (fun y => 2 * ⟪q, T y⟫) P := (hTi.const_inner q).const_mul 2
    have i3 : Integrable (fun y => ‖T y‖ ^ 2 - 2 * ⟪q, T y⟫) P := i1.sub i2
    have h2 : ∫ y, ‖T y‖ ^ 2 ∂P ≤ v := integral_mono i1 hi.norm.integrable_sq fun y =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_truncated_le_norm y) 2
    simp only [h1]
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_inner hTi, ← hq, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖q‖]
  have hΨ4 : ∫ y, ‖Ψ y‖ ^ 4 ∂P ≤ 8 * κ + 8 * ‖q‖ ^ 4 := by
    have h1 (y : E) : ‖Ψ y‖ ^ 4 ≤ 8 * ‖T y‖ ^ 4 + 8 * ‖q‖ ^ 4 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (T y) q) 4
      have h3 := add_pow_le (norm_nonneg (T y)) (norm_nonneg q) 4
      norm_num at h3
      linarith
    calc ∫ y, ‖Ψ y‖ ^ 4 ∂P ≤ ∫ y, (8 * ‖T y‖ ^ 4 + 8 * ‖q‖ ^ 4) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
            ((hT4.const_mul 8).add (integrable_const _)) (ae_of_all _ h1)
      _ = 8 * κ + 8 * ‖q‖ ^ 4 := by
          rw [integral_add (hT4.const_mul 8) (integrable_const _), integral_const, probReal_univ,
            one_smul, integral_const_mul]
  have hS4 : ∫ ω, ‖featureSum Ψ n ω‖ ^ 4 ∂S ≤ 8 * n * κ + 5 * (n * v) ^ 2 := by
    have h1 := integral_norm_featureSum_pow_four_le (P := P) hΨm hΨB hΨ0 n
    have h2 : (∫ y, ‖Ψ y‖ ^ 2 ∂P) ^ 2 ≤ v ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun y => sq_nonneg _) hΨ2 2
    have h3 : (n : ℝ) * ‖q‖ ^ 4 ≤ (n * v) ^ 2 / 4 := by
      have h4 := pow_le_pow_left₀ (by positivity) hnq2 2
      have h5 : (n : ℝ) * ‖q‖ ^ 4 ≤ n ^ 2 * ‖q‖ ^ 4 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have h6 : v ^ 2 ≤ (n * v) ^ 2 := by
        rw [mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg v) (one_le_pow₀ hn1)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left hΨ4 n.cast_nonneg
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2)
    nlinarith
  have hsub : {ω : ℕ → E | L < ‖featureSum Φ n ω‖} ⊆
      (⋃ i ∈ range n, {ω | L < ‖Φ (ω i)‖}) ∪ {ω | L / 2 < ‖featureSum Ψ n ω‖} := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    have h1 : featureSum Φ n ω = featureSum Ψ n ω + (n : ℝ) • q := by
      have h2 : featureSum Φ n ω = featureSum T n ω :=
        sum_congr rfl fun i hi => (truncated_of_le (hcon.1 i hi)).symm
      rw [h2, featureSum, featureSum, hΨ, sum_sub_distrib, sum_const, card_range,
        Nat.cast_smul_eq_nsmul, sub_add_cancel]
    have h3 : ‖featureSum Φ n ω‖ ≤ L := by
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg n.cast_nonneg]
      linarith [hcon.2]
    exact not_lt.2 h3 hω
  have hU : S.real (⋃ i ∈ range n, {ω : ℕ → E | L < ‖Φ (ω i)‖}) ≤ n * P.real {y | L < ‖Φ y‖} := by
    refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
    have h1 (i : ℕ) : S.real {ω : ℕ → E | L < ‖Φ (ω i)‖} = P.real {y | L < ‖Φ y‖} :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).measureReal_preimage
        (measurableSet_lt measurable_const hΦ.norm.measurable).nullMeasurableSet
    simp only [h1, sum_const, card_range, nsmul_eq_mul]
  have hM := measureReal_lt_le_min (μ := S) (f := fun ω => ‖featureSum Ψ n ω‖)
    (fun ω => norm_nonneg _) (integrable_norm_featureSum_pow hΨm hΨB n 4) hS4 (half_pos hL)
  have hE : (8 * n * κ + 5 * (n * v) ^ 2) / (L / 2) ^ 4 =
      80 * (n * v) ^ 2 / L ^ 4 + 128 * n * κ / L ^ 4 := by
    field_simp
    ring
  rw [hE] at hM
  have hmin : min 1 (80 * (n * v) ^ 2 / L ^ 4 + 128 * n * κ / L ^ 4) ≤
      min 1 (80 * (n * v) ^ 2 / L ^ 4) + 128 * n * κ / L ^ 4 := by
    rw [min_add]
    exact min_le_min (le_add_of_nonneg_right hK) le_rfl
  calc S.real {ω | L < ‖featureSum Φ n ω‖}
      ≤ S.real (⋃ i ∈ range n, {ω : ℕ → E | L < ‖Φ (ω i)‖}) +
          S.real {ω | L / 2 < ‖featureSum Ψ n ω‖} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ _ := by linarith

end Truncation

end CovarianceLoss.ExceedanceCounts
