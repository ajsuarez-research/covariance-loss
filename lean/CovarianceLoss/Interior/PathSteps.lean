import CovarianceLoss.Interior.VanishingDisplacement












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}



theorem smul_opinion_sub_of_keep (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (c : H) (ω : ℕ → E) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → ∫ y, Φ y ∂(R.smoothing i (samplePrefix i ω, ω i)) = Φ (ω i)) :
    (a + n) • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - c) =
      (a + m) • (∫ y, Φ y ∂(R.opinion m (samplePrefix m ω)) - c) +
        ∑ i ∈ Ico m n, (Φ (ω i) - c) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 := ih fun i hi hin => h i hi (hin.trans n.lt_succ_self)
    have h2 := R.smul_opinion_succ ha hΦ hB n ω
    rw [h n hmn n.lt_succ_self] at h2
    rw [smul_sub, h2, sum_Ico_succ_top hmn, ← add_assoc, ← h1, smul_sub, Nat.cast_succ, ← add_assoc,
      add_smul _ (1 : ℝ), one_smul]
    abel

 
theorem opinion_eq_of_refresh (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (ω : ℕ → E) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → ∫ y, Φ y ∂(R.smoothing i (samplePrefix i ω, ω i)) =
      ∫ y, Φ y ∂(R.opinion i (samplePrefix i ω))) :
    ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) = ∫ y, Φ y ∂(R.opinion m (samplePrefix m ω)) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have h1 := ih fun i hi hin => h i hi (hin.trans n.lt_succ_self)
    have h2 := R.smul_opinion_succ ha hΦ hB n ω
    have h4 (v : H) : (a + (n + 1 : ℕ)) • v = (a + n) • v + v := by
      rw [Nat.cast_succ, ← add_assoc, add_smul _ (1 : ℝ), one_smul]
    rw [h n hmn n.lt_succ_self, ← h4] at h2
    have h3 : a + (n + 1 : ℕ) ≠ 0 := by positivity
    exact (smul_right_injective H h3 h2).trans h1

 
theorem norm_centering_le_sum (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    (a + n) * ‖∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)‖ ≤
      a * (2 * B) + ∑ i ∈ range n, ‖R.displacement Φ i (samplePrefix i ω) (ω i)‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := R.telescoped_centering ha hΦ hB n ω
  have h2 : ‖∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω))‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have h3 : ‖empiricalMean Φ n (samplePrefix n ω)‖ ≤ B := by
    rw [empiricalMean, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hn0]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hB (samplePrefix n ω i)).trans_eq ?_)
    simp
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ a + n), ← norm_smul, h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
  rw [norm_smul, Real.norm_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ha
  linarith

variable [CompleteSpace H]

 
theorem deficit_eq_zero (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ) (x : Fin i → E)
    (h : ∀ y, R.displacement Φ i x y = 0) : deficit R Φ i x = 0 := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨y⟩⟩
  · have h1 := (R.markov_opinion i).isProbabilityMeasure x
    exact (IsProbabilityMeasure.ne_zero (R.opinion i x) (Measure.eq_zero_of_isEmpty _)).elim
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
    have h1 := deficit_le_sqrt R hΦ hB0 hB i x
    have h2 : displacementSq R Φ i x = 0 := by
      rw [displacementSq]
      simp [h]
    rw [h2, Real.sqrt_zero, mul_zero] at h1
    exact le_antisymm h1 (deficit_nonneg R hΦ hB i x)



theorem featureLoss_le_of_displacement_zero (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) (x : Fin n → E)
    (h : ∀ j, n ≤ j → j < N → ∀ (y : ℕ → E) (z : E),
      R.displacement Φ j (samplePrefix j (joinedPath x y)) z = 0) :
    R.featureLoss Φ n x ≤ B ^ 2 * (n / (a + N + 1)) := by
  rw [featureLoss_eq]
  have h1 := loss_series_le (c := fun k => meanDeficit R Φ n (n + k) x) (s := a + n)
    (fun k => meanDeficit_nonneg hΦ hB _ _ _) (fun k => meanDeficit_le hΦ hB _ _ _) hn
    (by linarith) (N - n)
  have h2 : ∑ k ∈ range (N - n), meanDeficit R Φ n (n + k) x = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have h3 : k < N - n := mem_range.1 hk
    rw [meanDeficit]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    exact deficit_eq_zero hΦ hB _ _ (h (n + k) (by omega) (by omega) y)
  have h4 : a + n + ((N - n : ℕ) : ℝ) + 1 = a + N + 1 := by
    rw [Nat.cast_sub hN]
    ring
  rw [h2, mul_zero, zero_add, h4] at h1
  exact h1

end CovarianceLoss.Interior
