import CovarianceLoss.Interior.Contrast
import CovarianceLoss.Interior.KernelGap
import CovarianceLoss.Interior.Occupation














namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

section InMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]



theorem tendstoInMeasure_of_forall_split {X : ℕ → Ω → ℝ}
    (h : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ (Y : ℕ → Ω → ℝ) (A : ℕ → Set Ω),
      TendstoInMeasure μ Y atTop 0 ∧ (∀ᶠ n in atTop, μ.real (A n) ≤ η) ∧
        ∀ᶠ n in atTop, ∀ ω, ω ∉ A n → |X n ω| ≤ |Y n ω| + ε) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [← ENNReal.tendsto_toReal_zero_iff fun n => measure_ne_top _ _]
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n =>
    hu.trans_le ENNReal.toReal_nonneg, fun u hu => ?_⟩
  obtain ⟨Y, A, hY, hA, hn⟩ := h (ε / 2) (u / 2) (half_pos hε) (half_pos hu)
  rw [tendstoInMeasure_iff_norm] at hY
  have h1 := hY (ε / 2) (half_pos hε)
  rw [← ENNReal.tendsto_toReal_zero_iff fun n => measure_ne_top _ _] at h1
  filter_upwards [hA, hn, h1.eventually_lt_const (half_pos hu)] with n h2 h3 h4
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h4 ⊢
  have h5 : {ω | ε ≤ |X n ω|} ⊆ A n ∪ {ω | ε / 2 ≤ |Y n ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_cases h6 : ω ∈ A n
    · exact Or.inl h6
    · right
      rw [Set.mem_ofPred_eq]
      linarith [h3 ω h6]
  have h7 : μ.real {ω | ε ≤ |X n ω|} ≤ μ.real (A n) + μ.real {ω | ε / 2 ≤ |Y n ω|} :=
    (measureReal_mono h5).trans (measureReal_union_le _ _)
  rw [← measureReal_def] at h4 ⊢
  linarith

end InMeasure

section Empirical

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem boundedInProbability_of_integral_sq_le {X : ∀ n, (Fin n → E) → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (fun ω => X n (samplePrefix n ω) ^ 2)
      (Measure.infinitePi fun _ : ℕ => P))
    (h : ∀ n, ∫ ω, X n (samplePrefix n ω) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C) :
    BoundedInProbability P X := by
  intro ε hε
  have hC : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg _).trans (h 0)
  set M := √(C / ε + 1) with hM
  have hM2 : M ^ 2 = C / ε + 1 := Real.sq_sqrt (by positivity)
  have hM0 : 0 < M ^ 2 := by
    rw [hM2]
    positivity
  refine ⟨M, Eventually.of_forall fun n => ?_⟩
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hi n) (M ^ 2)
  have h2 : (Measure.infinitePi fun _ : ℕ => P).real {ω | M < |X n (samplePrefix n ω)|} ≤
      (Measure.infinitePi fun _ : ℕ => P).real {ω | M ^ 2 ≤ X n (samplePrefix n ω) ^ 2} :=
    measureReal_mono fun ω hω => by
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [← sq_abs (X n _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hω.le 2
  refine h2.trans (le_of_mul_le_mul_left ((h1.trans (h n)).trans ?_) hM0)
  rw [hM2]
  field_simp
  linarith

variable [StandardBorelSpace E] [Nonempty E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {B : ℝ}

 
theorem boundedInProbability_empiricalMean (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    BoundedInProbability P fun n x => √n * ‖empiricalMean Φ n x - ∫ y, Φ y ∂P‖ := by
  set g : ∀ n, (Fin n → E) → E → H := fun _ _ y => Φ y with hg
  have hgm (n : ℕ) : StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2 :=
    hΦ.comp_measurable measurable_snd
  have hgB (n : ℕ) (x : Fin n → E) (y : E) : ‖g n x y‖ ≤ B := hB y
  have h1 (n : ℕ) (ω : ℕ → E) : (√n * ‖empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P‖) ^ 2 =
      (n : ℝ)⁻¹ * ‖centredSum P g n ω‖ ^ 2 := by
    have h2 : centredSum P g n ω =
        (n : ℝ) • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P) := by
      rw [smul_sub, smul_empiricalMean_samplePrefix, centredSum, sum_sub_distrib]
      congr 1
      simp only [hg, nextMean, sum_const, card_range]
      exact (Nat.cast_smul_eq_nsmul ℝ n _).symm
    rw [h2, norm_smul, Real.norm_natCast, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  have hS := boundedMartingale_centredSum (P := P) hgm hgB
  refine boundedInProbability_of_integral_sq_le (C := (2 * B) ^ 2) (fun n => ?_) fun n => ?_
  · simp only [h1]
    exact ((hS.memLp n 2).integrable_norm_pow (p := 2) (by norm_num)).const_mul _
  · simp only [h1]
    rw [integral_const_mul, integral_sq_centredSum hgm hgB]
    have h3 (i : ℕ) : ∫ ω, nextVariance P g i (samplePrefix i ω)
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ (2 * B) ^ 2 := by
      have h4 := norm_integral_le_of_norm_le_const (μ := Measure.infinitePi fun _ : ℕ => P)
        (f := fun ω => nextVariance P g i (samplePrefix i ω)) (C := (2 * B) ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (nextVariance_nonneg i _)]
          exact nextVariance_le hgB i _)
      rw [probReal_univ, mul_one] at h4
      exact (Real.le_norm_self _).trans h4
    have h5 := sum_le_card_nsmul (range n) _ _ fun i _ => h3 i
    rw [card_range, nsmul_eq_mul] at h5
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using sq_nonneg (2 * B)
    · rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
      exact h5

end Empirical

variable {E : Type u} [MeasurableSpace E] [Fintype E] [DecidableEq E] [MeasurableSingletonClass E]
  [Nonempty E] {a : ℝ} {R : HarmonicRule E a} {P : Measure E} [IsProbabilityMeasure P]

section Interior

omit [DecidableEq E] in
 
theorem window_tendsto_iff_path (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y}) {τ b : ℝ} (hτ : 1 ≤ τ)
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    {G : ℕ → (ℕ → E) → ℝ}
    (hG : ∀ (n : ℕ) (ω c : ℕ → E), G n (joinedPath (samplePrefix ⌊τ * n⌋₊ ω) c) = G n ω)
    (h0 : ∀ n ω, 0 ≤ G n ω) (hb : ∀ n ω, G n ω ≤ b) :
    Tendsto (fun n => ∫ ω, G n ω ∂(hybridLaw R P n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ∫ ω, G n ω ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have h := window_tendsto_iff
    (F := fun n z => G n (joinedPath z fun _ => Classical.arbitrary E)) ha hP hτ ht
    (fun n z => h0 n _) fun n z => hb n _
  simpa only [hG] using h

omit [Nonempty E] in
theorem measurable_kernelGap (i : ℕ) : Measurable (kernelGap R i) :=
  measurable_of_countable _

theorem integrable_kernelGap (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ] (i : ℕ) :
    Integrable (fun ω => kernelGap R i (samplePrefix i ω)) μ :=
  Integrable.of_bound ((measurable_kernelGap i).comp
    (measurable_samplePrefix i)).aestronglyMeasurable (2 * Fintype.card E) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (kernelGap_nonneg R i _)]
      exact kernelGap_le_card R i _)



theorem tendsto_average_kernelGap (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y})
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, coordinate E y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean (coordinate E) n (samplePrefix n ω))) atTop 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      ∫ ω, kernelGap R i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P))
      atTop (𝓝 0) := by
  have h13 : (1 : ℝ) ≤ 3 := by norm_num
  have h1 := tendsto_average_displacementSq (R := R) (P := P) (τ := 3) ha
    (StronglyMeasurable.of_discrete (f := coordinate E)) zero_le_one
    (fun y => (norm_coordinate y).le) h13 hc (windowContiguity_of_bounded ha hP ht h13)
  obtain ⟨p₀, hp₀, hP'⟩ := exists_mass_lower_bound P hP
  set d := (Fintype.card E : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set c := p₀ / (2 * (1 + 3)) with hcdef
  have hc0 : 0 < c := by positivity
  set G : ℕ → (ℕ → E) → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊(3 : ℝ) * n⌋₊, kernelGap R j (samplePrefix j ω) with hGdef
  have hG0 (n : ℕ) (ω : ℕ → E) : 0 ≤ G n ω :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => kernelGap_nonneg R j _)
  have hG1 (n : ℕ) (ω : ℕ → E) : G n ω ≤ 6 * d := by
    have h2 := sum_le_card_nsmul (Ico n ⌊(3 : ℝ) * n⌋₊)
      (fun j => kernelGap R j (samplePrefix j ω)) _ fun j _ => kernelGap_le_card R j _
    rw [Nat.card_Ico, nsmul_eq_mul, ← hd] at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [hGdef] using hd0
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      change (n : ℝ)⁻¹ * _ ≤ _
      rw [inv_mul_le_iff₀ hn']
      have h3 := mul_le_mul_of_nonneg_right (floor_sub_le h13 n) (show 0 ≤ 2 * d by positivity)
      linarith
  have hGi (n : ℕ) (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ] : Integrable (G n) μ :=
    (integrable_finsetSum _ fun j _ => integrable_kernelGap μ j).const_mul _
  have hD (n j : ℕ) : Integrable (fun ω => displacementSq R (coordinate E) j (samplePrefix j ω))
      (hybridLaw R P n) :=
    Integrable.of_bound ((measurable_of_countable (displacementSq R (coordinate E) j)).comp
      (measurable_samplePrefix j)).aestronglyMeasurable ((2 * 1) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (displacementSq_nonneg R j _)]
        exact displacementSq_le R (fun y => (norm_coordinate y).le) j _)
  have h4 (n : ℕ) (hn : 0 < n) (L : ℝ) (hL : L < n * (p₀ / 2) ^ 2) :
      ∫ ω, G n ω ∂(hybridLaw R P n) ≤ c⁻¹ * ((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊(3 : ℝ) * n⌋₊,
        ∫ ω, displacementSq R (coordinate E) j (samplePrefix j ω) ∂(hybridLaw R P n)) +
          6 * d * (Measure.infinitePi fun _ : ℕ => P).real
            {ω | L < n * stateError R P n (samplePrefix n ω)} := by
    have hS : MeasurableSet {ω : ℕ → E | L < n * stateError R P n (samplePrefix n ω)} :=
      measurableSet_lt measurable_const (((measurable_stateError R P n).comp
        (measurable_samplePrefix n)).const_mul _)
    have h5 (ω : ℕ → E) : G n ω ≤ c⁻¹ * ((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊(3 : ℝ) * n⌋₊,
        displacementSq R (coordinate E) j (samplePrefix j ω)) + 6 * d *
          {ω : ℕ → E | L < n * stateError R P n (samplePrefix n ω)}.indicator
            (fun _ => (1 : ℝ)) ω := by
      by_cases hω : L < n * stateError R P n (samplePrefix n ω)
      · rw [Set.indicator_of_mem (by exact hω), mul_one]
        have h6 : 0 ≤ c⁻¹ * ((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊(3 : ℝ) * n⌋₊,
            displacementSq R (coordinate E) j (samplePrefix j ω)) :=
          mul_nonneg (inv_nonneg.mpr hc0.le) (mul_nonneg (by positivity)
            (sum_nonneg fun j _ => displacementSq_nonneg R j _))
        linarith [hG1 n ω]
      · rw [Set.indicator_of_notMem (by exact hω), mul_zero, add_zero, mul_left_comm c⁻¹, mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.mp hj).1
        have h7 : i ≤ ⌊(3 : ℝ) * n⌋₊ - n := by
          have := (mem_Ico.mp hj).2
          omega
        have h8 := mul_kernelGap_le R (n + i) (samplePrefix (n + i) ω) fun y =>
          le_stateVec_of_stateError R P ha hp₀ hP' hn hL (floor_sub_le h13 n) (not_lt.mp hω) h7 y
        rw [← hcdef] at h8
        rwa [le_inv_mul_iff₀ hc0]
    have h9 := integral_mono (hGi n (hybridLaw R P n))
      ((((integrable_finsetSum _ fun j _ => hD n j).const_mul _).const_mul _).add
        (((integrable_const (1 : ℝ)).indicator hS).const_mul (6 * d))) h5
    have hI1 : ∫ ω, c⁻¹ * ((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊(3 : ℝ) * n⌋₊,
        displacementSq R (coordinate E) j (samplePrefix j ω)) ∂(hybridLaw R P n) =
          c⁻¹ * ((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊(3 : ℝ) * n⌋₊,
            ∫ ω, displacementSq R (coordinate E) j (samplePrefix j ω) ∂(hybridLaw R P n)) := by
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hD n j]
    have hI2 : ∫ ω, 6 * d * {ω : ℕ → E | L < n * stateError R P n (samplePrefix n ω)}.indicator
        (fun _ => (1 : ℝ)) ω ∂(hybridLaw R P n) =
          6 * d * (hybridLaw R P n).real {ω | L < n * stateError R P n (samplePrefix n ω)} := by
      rw [integral_const_mul, integral_indicator_const _ hS, smul_eq_mul, mul_one]
    simp only [Pi.add_apply] at h9
    rw [integral_add (((integrable_finsetSum _ fun j _ => hD n j).const_mul _).const_mul _)
      (((integrable_const (1 : ℝ)).indicator hS).const_mul _), hI1, hI2] at h9
    have h10 := hybridLaw_real_prefix R P (n := n) (S := {z | L < n * stateError R P n z})
      (Set.toFinite _).measurableSet
    simp only [Set.mem_ofPred_eq] at h10
    rwa [h10] at h9
  have h11 : Tendsto (fun n => ∫ ω, G n ω ∂(hybridLaw R P n)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n =>
      hu.trans_le (integral_nonneg fun ω => hG0 n ω), fun u hu => ?_⟩
    obtain ⟨L, hL0, hL⟩ := exists_stateError_bound R P ht
      (show 0 < u / (2 * (6 * d + 1)) by positivity)
    have h12 := h1.const_mul c⁻¹
    rw [mul_zero] at h12
    have hbig : ∀ᶠ n : ℕ in atTop, L < n * (p₀ / 2) ^ 2 :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_gt_atTop L
    filter_upwards [hL, hbig, eventually_gt_atTop 0, h12.eventually_lt_const (half_pos hu)]
      with n h13 h14 h15 h16
    have h17 := h4 n h15 L h14
    have h18 : 6 * d * (u / (2 * (6 * d + 1))) ≤ u / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h19 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ 6 * d by positivity)
    linarith
  have h20 := (window_tendsto_iff_path ha hP h13 ht (G := G) (fun n ω c' => by
    simp only [hGdef]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [samplePrefix_joinedPath_of_le (mem_Ico.mp hj).2.le]) hG0 hG1).1 h11
  refine tendsto_average_of_window
    (fun i => integral_nonneg fun ω => kernelGap_nonneg R i _) ?_
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (sum_nonneg fun i _ => integral_nonneg fun ω => kernelGap_nonneg R i _)) ?_ h20
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hGdef]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_kernelGap _ j]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
    fun i _ _ => integral_nonneg fun ω => kernelGap_nonneg R i _) (by positivity)
  have h21 : ⌊(3 : ℝ) * n⌋₊ = 3 * n := by
    rw [show (3 : ℝ) * n = ((3 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [mem_Icc] at hi
  rw [mem_Ico, h21]
  omega

end Interior

section Converse

omit [Nonempty E] in



theorem norm_displacementSum_split {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (ω : ℕ → E) :
    (√n)⁻¹ * ‖displacementSum R (coordinate E) n ω‖ ≤
      (√n)⁻¹ * ‖displacementSum R (coordinate E) k ω‖ +
        (‖(√n)⁻¹ • centredSum P (R.displacement (coordinate E)) n ω‖ +
          ‖(√k)⁻¹ • centredSum P (R.displacement (coordinate E)) k ω‖) +
        √(∑ j ∈ range (n - k), stateError R P (k + j) (samplePrefix (k + j) ω)) *
          √((n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) := by
  have hk' : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk.trans_le hkn)
  set S := fun m => displacementSum R (coordinate E) m ω with hS
  set C := fun m => centredSum P (R.displacement (coordinate E)) m ω with hC
  set D := fun i => nextMean P (R.displacement (coordinate E)) i (samplePrefix i ω) with hDdef
  have h1 (m : ℕ) : S m = C m + ∑ i ∈ range m, D i := by
    simp only [hS, hC, hDdef, displacementSum, centredSum, sum_sub_distrib, sub_add_cancel]
  have h2 : S n = S k + (C n - C k) + ∑ i ∈ Ico k n, D i := by
    rw [h1 n, h1 k, sum_Ico_eq_sub D hkn]
    abel
  have h3 : ‖∑ i ∈ Ico k n, D i‖ ≤
      √(∑ j ∈ range (n - k), stateError R P (k + j) (samplePrefix (k + j) ω)) *
        √(∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
      norm_nextMean_displacement_le R P i (samplePrefix i ω)).trans
        ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_))
    simp only [Real.sq_sqrt (stateError_nonneg R P _ _), Real.sq_sqrt (kernelGap_nonneg R _ _)]
    refine mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · rw [sum_Ico_eq_sum_range]
    · exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
        fun i _ _ => kernelGap_nonneg R i _
  have h4 : ‖S n‖ ≤ ‖S k‖ + (‖C n‖ + ‖C k‖) + ‖∑ i ∈ Ico k n, D i‖ := by
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sub_le _ _))) le_rfl)
  have h5 : (√(n : ℝ))⁻¹ * ‖C k‖ ≤ ‖(√(k : ℝ))⁻¹ • C k‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hk'.le]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hk' (Real.sqrt_le_sqrt (by exact_mod_cast hkn)))
      (norm_nonneg _)
  have h6 : √((n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) =
      (√(n : ℝ))⁻¹ * √(∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have h7 : ‖(√(n : ℝ))⁻¹ • C n‖ = (√(n : ℝ))⁻¹ * ‖C n‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hn'.le]
  rw [h6, h7]
  have h8 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add le_rfl h3)) (inv_nonneg.mpr hn'.le)
  refine h8.trans ?_
  rw [mul_add, mul_add, mul_add, mul_left_comm (√(n : ℝ))⁻¹]
  exact add_le_add (add_le_add le_rfl (add_le_add le_rfl h5)) le_rfl




theorem centering_of_average_kernelGap (ha : 0 ≤ a)
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    (hK : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, coordinate E y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean (coordinate E) n (samplePrefix n ω))) atTop 0 := by
  have hΦ : StronglyMeasurable (coordinate E) := .of_discrete
  have hB (y : E) : ‖coordinate E y‖ ≤ 1 := (norm_coordinate y).le
  have hT : BoundedInProbability P fun n x =>
      √n * ‖R.stateVec n x - empiricalVec n x‖ := by
    refine ht.of_le_add (boundedInProbability_empiricalMean (P := P) hΦ hB) (c := 0)
      (Eventually.of_forall fun n x => ?_)
    rw [integral_coordinate, add_zero, abs_mul, abs_mul, abs_mul, abs_norm, abs_norm, abs_norm,
      ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := norm_sub_le (R.stateVec n x - massVec P) (empiricalVec n x - massVec P)
    rwa [sub_sub_sub_cancel_right] at h1
  have hvar : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, nextVariance P (R.displacement (coordinate E)) i (samplePrefix i ω))
        atTop 0 := by
    refine tendstoInMeasure_of_norm_le_mul_add (c := fun _ => 0) (D := 1) tendsto_const_nhds hK
      (Eventually.of_forall fun n ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun i _ => nextVariance_nonneg i _)), Real.norm_of_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun i _ => kernelGap_nonneg R i _)), one_mul,
        add_zero]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => nextVariance_displacement_le R P i _)
      (by positivity)
  have hC := tendstoInMeasure_centredSum (R.stronglyMeasurable_displacement hΦ)
    (R.norm_displacement_le hB) hvar
  have hX : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ * ‖displacementSum R (coordinate E) n ω‖) atTop 0 := by
    refine tendstoInMeasure_of_forall_split fun ε η hε hη => ?_
    obtain ⟨M, hM0, hM⟩ := hT.exists_nonneg (half_pos hη)
    obtain ⟨L, hL0, hL⟩ := exists_stateError_bound R P ht (show 0 < η / 4 by positivity)
    set m := ⌈(2 * ((a + 1) * M) / ε) ^ 2⌉₊ + 1 with hm
    have hm0 : 0 < m := Nat.succ_pos _
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm'
    have hmM : (√(m : ℝ))⁻¹ * ((a + 1) * M) ≤ ε / 2 := by
      have h1 : 2 * ((a + 1) * M) / ε ≤ √(m : ℝ) := by
        refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
        rw [hm]
        push_cast
        linarith
      rw [div_le_iff₀ hε] at h1
      rw [inv_mul_le_iff₀ hsm]
      linarith
    set W := stateWindowConst E (2 * m) L with hW
    have hW0 : 0 ≤ W := stateWindowConst_nonneg (by positivity) hL0
    set A := 4 * W / η + 1 with hA
    have hA0 : 0 < A := by positivity
    have hWA : W / A ≤ η / 4 := by
      rw [div_le_iff₀ hA0, hA]
      field_simp
      linarith
    have hk : Tendsto (fun n : ℕ => n / m) atTop atTop := Nat.tendsto_div_const_atTop hm0.ne'
    refine ⟨fun n ω => ‖(√n)⁻¹ • centredSum P (R.displacement (coordinate E)) n ω‖ +
      ‖(√(n / m : ℕ))⁻¹ • centredSum P (R.displacement (coordinate E)) (n / m) ω‖ +
        (2 * A / ε * ((n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)) +
          (√(n / m : ℕ))⁻¹ * (a * (2 * 1))),
      fun n => {ω | M < |√(n / m : ℕ) * ‖R.stateVec (n / m) (samplePrefix (n / m) ω) -
        empiricalVec (n / m) (samplePrefix (n / m) ω)‖|} ∪
          {ω | A ≤ ∑ j ∈ range (n - n / m),
            stateError R P (n / m + j) (samplePrefix (n / m + j) ω)}, ?_, ?_, ?_⟩
    · have h1 := tendstoInMeasure_of_norm_le_add (X := fun (n : ℕ) (ω : ℕ → E) =>
        ‖(√n)⁻¹ • centredSum P (R.displacement (coordinate E)) n ω‖ +
          ‖(√(n / m : ℕ))⁻¹ • centredSum P (R.displacement (coordinate E)) (n / m) ω‖)
        (c := fun _ => 0) tendsto_const_nhds hC (tendstoInMeasure_comp hC hk)
        (Eventually.of_forall fun n ω => by
          rw [zero_add, Real.norm_of_nonneg (by positivity)])
      refine tendstoInMeasure_of_norm_le_add ((tendsto_inv_sqrt_mul (a * (2 * 1))).comp hk) h1
        (tendstoInMeasure_of_norm_le_mul_add (D := 2 * A / ε) (c := fun _ => 0)
          (X := fun (n : ℕ) ω => 2 * A / ε * ((n : ℝ)⁻¹ *
            ∑ i ∈ range n, kernelGap R i (samplePrefix i ω)))
          tendsto_const_nhds hK (Eventually.of_forall fun n ω => ?_))
        (Eventually.of_forall fun n ω => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * A / ε by positivity), add_zero]
      · refine (norm_add_le _ _).trans ?_
        have h2 := norm_add_le (2 * A / ε * ((n : ℝ)⁻¹ *
          ∑ i ∈ range n, kernelGap R i (samplePrefix i ω))) ((√(n / m : ℕ))⁻¹ * (a * (2 * 1)))
        rw [Real.norm_of_nonneg (show 0 ≤ (√(n / m : ℕ))⁻¹ * (a * (2 * 1)) by positivity)] at h2
        simp only [Function.comp_apply]
        linarith
    · filter_upwards [hk.eventually hM, hk.eventually hL, eventually_ge_atTop m] with n h1 h2 h3
      have hk0 : 0 < n / m := Nat.div_pos h3 hm0
      have h4 : ((n - n / m : ℕ) : ℝ) ≤ 2 * m * (n / m : ℕ) := by
        have h5 := Nat.lt_mul_div_succ n hm0
        have h6 : m ≤ m * (n / m) := Nat.le_mul_of_pos_right m hk0
        have h7 : n - n / m ≤ 2 * (m * (n / m)) := by
          rw [Nat.mul_add, Nat.mul_one] at h5
          omega
        calc ((n - n / m : ℕ) : ℝ) ≤ ((2 * (m * (n / m)) : ℕ) : ℝ) := by exact_mod_cast h7
          _ = _ := by push_cast; ring
      have h8 := stateError_tail_external R P ha hk0 hL0 h4 hA0
      refine (measureReal_union_le _ _).trans ?_
      linarith
    · filter_upwards [eventually_ge_atTop m] with n h3 ω hω
      have hk0 : 0 < n / m := Nat.div_pos h3 hm0
      have hk0' : (0 : ℝ) < (n / m : ℕ) := by exact_mod_cast hk0
      have hn0 : (0 : ℝ) < n := hm'.trans_le (by exact_mod_cast h3)
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hω
      obtain ⟨h4, h5⟩ := hω
      rw [abs_of_nonneg (by positivity)] at h4
      have h6 := norm_displacementSum_split (R := R) (P := P) hk0 (Nat.div_le_self n m) ω
      have h7 := norm_displacementSum_le (R := R) ha hΦ zero_le_one hB hk0 ω
      rw [integral_coordinate, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h7
      have h8 : (√(n : ℝ))⁻¹ ≤ (√(m : ℝ))⁻¹ * (√(n / m : ℕ))⁻¹ := by
        rw [← mul_inv, ← Real.sqrt_mul hm'.le]
        refine inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm' hk0')) (Real.sqrt_le_sqrt ?_)
        exact_mod_cast Nat.mul_div_le n m
      have h9 : (√(m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
        exact_mod_cast hm0))
      have h10 : (√(n : ℝ))⁻¹ * ‖displacementSum R (coordinate E) (n / m) ω‖ ≤
          ε / 2 + (√(n / m : ℕ))⁻¹ * (a * (2 * 1)) := by
        have h11 : (0 : ℝ) ≤ (√(n / m : ℕ))⁻¹ * (a * (2 * 1)) := by positivity
        have h12 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ a + 1 by linarith)
        have h13 := (h7.trans (add_le_add h12 le_rfl))
        calc (√(n : ℝ))⁻¹ * ‖displacementSum R (coordinate E) (n / m) ω‖
            ≤ (√(m : ℝ))⁻¹ * (√(n / m : ℕ))⁻¹ *
              ‖displacementSum R (coordinate E) (n / m) ω‖ :=
              mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
          _ = (√(m : ℝ))⁻¹ * ((√(n / m : ℕ))⁻¹ *
              ‖displacementSum R (coordinate E) (n / m) ω‖) := by ring
          _ ≤ (√(m : ℝ))⁻¹ * ((a + 1) * M + (√(n / m : ℕ))⁻¹ * (a * (2 * 1))) :=
              mul_le_mul_of_nonneg_left h13 (inv_nonneg.mpr hsm.le)
          _ = (√(m : ℝ))⁻¹ * ((a + 1) * M) +
              (√(m : ℝ))⁻¹ * ((√(n / m : ℕ))⁻¹ * (a * (2 * 1))) := by ring
          _ ≤ _ := add_le_add hmM (mul_le_of_le_one_left h11 h9)
      set V := (n : ℝ)⁻¹ * ∑ i ∈ range n, kernelGap R i (samplePrefix i ω) with hV
      have hV0 : 0 ≤ V := mul_nonneg (by positivity)
        (sum_nonneg fun i _ => kernelGap_nonneg R i _)
      have h14 : √(∑ j ∈ range (n - n / m),
          stateError R P (n / m + j) (samplePrefix (n / m + j) ω)) * √V ≤
            ε / 2 + 2 * A / ε * V := by
        have h15 : √(∑ j ∈ range (n - n / m),
            stateError R P (n / m + j) (samplePrefix (n / m + j) ω)) * √V ≤ √A * √V :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h5.le) (Real.sqrt_nonneg _)
        refine h15.trans ?_
        have h16 : ε / 2 + 2 * A / ε * V - √A * √V = (ε / 2 - √A * √V) ^ 2 / ε +
            (ε / 4 + A * V / ε) := by
          have h17 : (√A * √V) ^ 2 = A * V := by
            rw [mul_pow, Real.sq_sqrt hA0.le, Real.sq_sqrt hV0]
          have h18 : (ε / 2 - √A * √V) ^ 2 = ε ^ 2 / 4 - ε * (√A * √V) + A * V := by
            rw [sub_sq, h17]
            ring
          rw [h18]
          field_simp
          ring
        have h19 : 0 ≤ (ε / 2 - √A * √V) ^ 2 / ε + (ε / 4 + A * V / ε) := by positivity
        linarith
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      linarith
  refine tendstoInMeasure_of_norm_le_mul_add (D := 1) (tendsto_inv_sqrt_mul (a * (2 * 1))) hX ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  rw [one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (√n)⁻¹ * _)]
  exact norm_centering_le_displacementSum ha hΦ zero_le_one hB hn ω

end Converse

end CovarianceLoss.Interior
