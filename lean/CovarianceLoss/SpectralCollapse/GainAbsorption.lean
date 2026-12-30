import CovarianceLoss.Intervention.PolicyRule
import CovarianceLoss.SpectralCollapse.ScheduleCoverage
import CovarianceLoss.SpectralCollapse.StepCovariance
import Mathlib.MeasureTheory.Measure.Sub














namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

section Row

variable {E : Type*} [MeasurableSpace E] {Q κ η : Measure E} {g N : ℝ}

private theorem step_identity (hN : 1 ≤ N) (hgN : g ≤ N) {q k e : ℝ≥0∞} (hq : q ≠ ∞) :
    ENNReal.ofReal (1 - N⁻¹) * q + ENNReal.ofReal N⁻¹ * e =
      ENNReal.ofReal (1 - g / N) * q + ENNReal.ofReal (g / N) * k ↔
    e + ENNReal.ofReal (g - 1) * q = ENNReal.ofReal g * k + ENNReal.ofReal (1 - g) * q := by
  have hN0 : 0 < N := by linarith
  have hcancel {b c : ℝ≥0∞} : ENNReal.ofReal N * b = ENNReal.ofReal N * c ↔ b = c :=
    ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hN0).ne' ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal N * ENNReal.ofReal (1 - N⁻¹) = ENNReal.ofReal (N - 1) := by
    rw [← ENNReal.ofReal_mul hN0.le, mul_sub, mul_one, mul_inv_cancel₀ hN0.ne']
  have h2 : ENNReal.ofReal N * ENNReal.ofReal N⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hN0.le, mul_inv_cancel₀ hN0.ne', ENNReal.ofReal_one]
  have h3 : ENNReal.ofReal N * ENNReal.ofReal (1 - g / N) = ENNReal.ofReal (N - g) := by
    rw [← ENNReal.ofReal_mul hN0.le]
    congr 1
    field_simp
  have h4 : ENNReal.ofReal N * ENNReal.ofReal (g / N) = ENNReal.ofReal g := by
    rw [← ENNReal.ofReal_mul hN0.le]
    congr 1
    field_simp
  rw [← hcancel, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, h3,
    h4, one_mul]
  rcases le_total g 1 with h | h
  · have h5 : ENNReal.ofReal (N - g) = ENNReal.ofReal (N - 1) + ENNReal.ofReal (1 - g) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    rw [ENNReal.ofReal_of_nonpos (by linarith : g - 1 ≤ 0), zero_mul, add_zero, h5, add_mul,
      add_assoc, ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq),
      add_comm (ENNReal.ofReal (1 - g) * q)]
  · have h5 : ENNReal.ofReal (N - 1) = ENNReal.ofReal (N - g) + ENNReal.ofReal (g - 1) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    rw [ENNReal.ofReal_of_nonpos (by linarith : 1 - g ≤ 0), zero_mul, add_zero, h5, add_mul,
      add_assoc, ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq), add_comm e]



theorem gain_step_iff [IsFiniteMeasure Q] (hN : 1 ≤ N) (hgN : g ≤ N) :
    ENNReal.ofReal (1 - N⁻¹) • Q + ENNReal.ofReal N⁻¹ • η =
      ENNReal.ofReal (1 - g / N) • Q + ENNReal.ofReal (g / N) • κ ↔
    η + ENNReal.ofReal (g - 1) • Q = ENNReal.ofReal g • κ + ENNReal.ofReal (1 - g) • Q := by
  constructor
  · intro h
    ext s -
    have h1 := congrArg (fun μ : Measure E => μ s) h
    simp only [add_apply, smul_apply, smul_eq_mul] at h1 ⊢
    exact (step_identity hN hgN (measure_ne_top Q s)).1 h1
  · intro h
    ext s -
    have h1 := congrArg (fun μ : Measure E => μ s) h
    simp only [add_apply, smul_apply, smul_eq_mul] at h1 ⊢
    exact (step_identity hN hgN (measure_ne_top Q s)).2 h1

theorem gain_smul_le_iff (hg : 1 < g) :
    ENNReal.ofReal (g - 1) • Q ≤ ENNReal.ofReal g • κ ↔ ENNReal.ofReal (1 - g⁻¹) • Q ≤ κ := by
  have hg0 : 0 < g := by linarith
  have h1 : ENNReal.ofReal (g - 1) = ENNReal.ofReal g * ENNReal.ofReal (1 - g⁻¹) := by
    rw [← ENNReal.ofReal_mul hg0.le, mul_sub, mul_one, mul_inv_cancel₀ hg0.ne']
  have h2 (s : Set E) : ENNReal.ofReal (g - 1) * Q s ≤ ENNReal.ofReal g * κ s ↔
      ENNReal.ofReal (1 - g⁻¹) * Q s ≤ κ s := by
    rw [h1, mul_assoc]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hg0).ne' ENNReal.ofReal_ne_top
  simp only [Measure.le_iff', smul_apply, smul_eq_mul, h2]



theorem exists_absorbed_row_iff [IsFiniteMeasure Q] (hg : 1 < g) :
    (∃ η : Measure E, η + ENNReal.ofReal (g - 1) • Q = ENNReal.ofReal g • κ) ↔
      ENNReal.ofReal (1 - g⁻¹) • Q ≤ κ := by
  rw [← gain_smul_le_iff hg]
  constructor
  · rintro ⟨η, h⟩
    rw [← h]
    exact Measure.le_add_left le_rfl
  · intro h
    have : IsFiniteMeasure (ENNReal.ofReal (g - 1) • Q) :=
      Measure.smul_finite Q ENNReal.ofReal_ne_top
    exact ⟨ENNReal.ofReal g • κ - ENNReal.ofReal (g - 1) • Q, Measure.sub_add_cancel_of_le h⟩



theorem not_minorized_of_measure_eq_zero {A : Set E} (h0 : κ A = 0) (hQ : Q A ≠ 0) (hg : 1 < g) :
    ¬ENNReal.ofReal (1 - g⁻¹) • Q ≤ κ := by
  intro h
  have h1 := Measure.le_iff'.1 h A
  rw [smul_apply, smul_eq_mul, h0, nonpos_iff_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (ENNReal.ofReal_pos.2 (sub_pos.2 (inv_lt_one_of_one_lt₀ hg))).ne' h1
  · exact hQ h1

end Row

section Kernels

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] {g : X → ℝ} {κ η : Kernel X E}

private theorem absorb_le (h : ∀ x, 1 < g x → ENNReal.ofReal (1 - (g x)⁻¹) • η x ≤ κ x) (x : X) :
    ENNReal.ofReal (g x - 1) • η x ≤ ENNReal.ofReal (g x) • κ x + ENNReal.ofReal (1 - g x) • η x := by
  rcases le_or_gt (g x) 1 with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_smul]
    exact Measure.zero_le _
  · exact ((gain_smul_le_iff h1).2 (h x h1)).trans (Measure.le_add_right le_rfl)



noncomputable def absorb (hg : Measurable g) [IsFiniteKernel η]
    (h : ∀ x, 1 < g x → ENNReal.ofReal (1 - (g x)⁻¹) • η x ≤ κ x) : Kernel X E where
  toFun x := ENNReal.ofReal (g x) • κ x + ENNReal.ofReal (1 - g x) • η x -
    ENNReal.ofReal (g x - 1) • η x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 (x : X) : (ENNReal.ofReal (g x) • κ x + ENNReal.ofReal (1 - g x) • η x -
        ENNReal.ofReal (g x - 1) • η x) s = ENNReal.ofReal (g x) * κ x s +
          ENNReal.ofReal (1 - g x) * η x s - ENNReal.ofReal (g x - 1) * η x s := by
      have : IsFiniteMeasure (ENNReal.ofReal (g x - 1) • η x) :=
        Measure.smul_finite _ ENNReal.ofReal_ne_top
      rw [Measure.sub_apply hs (absorb_le h x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [h1]
    have h2 := κ.measurable_coe hs
    have h3 := η.measurable_coe hs
    fun_prop

variable (hg : Measurable g) (h : ∀ x, 1 < g x → ENNReal.ofReal (1 - (g x)⁻¹) • η x ≤ κ x)

 
theorem absorb_add [IsFiniteKernel η] (x : X) :
    absorb hg h x + ENNReal.ofReal (g x - 1) • η x =
      ENNReal.ofReal (g x) • κ x + ENNReal.ofReal (1 - g x) • η x := by
  have : IsFiniteMeasure (ENNReal.ofReal (g x - 1) • η x) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact Measure.sub_add_cancel_of_le (absorb_le h x)

 
private theorem absorb_cancel {c : ℝ} (hc : 0 ≤ c) {m q : ℝ≥0∞} (hq : q ≠ ∞)
    (hm : m + ENNReal.ofReal (c - 1) * q = ENNReal.ofReal c * q + ENNReal.ofReal (1 - c) * q) :
    m = q := by
  rcases le_total c 1 with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos (by linarith : c - 1 ≤ 0), zero_mul, add_zero, ← add_mul,
      ← ENNReal.ofReal_add hc (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul] at hm
    exact hm
  · have h2 : ENNReal.ofReal c = 1 + ENNReal.ofReal (c - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1
      ring
    rw [ENNReal.ofReal_of_nonpos (by linarith : 1 - c ≤ 0), zero_mul, add_zero, h2, add_mul,
      one_mul] at hm
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq)).1 hm

theorem isMarkovKernel_absorb [IsMarkovKernel κ] [IsMarkovKernel η] (h0 : ∀ x, 0 ≤ g x) :
    IsMarkovKernel (absorb hg h) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have h1 := congrArg (fun μ : Measure E => μ Set.univ) (absorb_add hg h x)
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ] at h1
  exact absorb_cancel (h0 x) ENNReal.one_ne_top h1

end Kernels

section Rule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (Q : ∀ n, Kernel (Fin n → E) E)
  [∀ n, IsMarkovKernel (Q n)] (K : ∀ n, Kernel ((Fin n → E) × E) E) [∀ n, IsMarkovKernel (K n)]
  (g : ∀ n, (Fin n → E) → ℝ)



def IsGainRecursion (a : ℝ) : Prop :=
  ∀ n (x : Fin n → E) (y : E), Q (n + 1) (Fin.snoc (α := fun _ => E) x y) =
    ENNReal.ofReal (1 - g n x / (a + n + 1)) • Q n x +
      ENNReal.ofReal (g n x / (a + n + 1)) • K n (x, y)



def IsMinorized : Prop :=
  ∀ n (x : Fin n → E) (y : E), 1 < g n x → ENNReal.ofReal (1 - (g n x)⁻¹) • Q n x ≤ K n (x, y)

variable {Q K g}

private theorem gain_one_le (ha : 0 ≤ a) (n : ℕ) : 1 ≤ a + n + 1 :=
  le_add_of_nonneg_left (by positivity)



noncomputable def gainRule (ha : 0 ≤ a) (hinv : ∀ n x, (K n).sectR x ∘ₘ Q n x = Q n x)
    (hg : ∀ n, Measurable (g n)) (h0 : ∀ n x, 0 ≤ g n x) (hN : ∀ n x, g n x ≤ a + n + 1)
    (hrec : IsGainRecursion Q K g a) (hmin : IsMinorized Q K g) : HarmonicRule E a where
  opinion := Q
  smoothing n := absorb (g := fun z : (Fin n → E) × E => g n z.1) (κ := K n)
    (η := (Q n).comap Prod.fst measurable_fst) ((hg n).comp measurable_fst)
    fun z hz => hmin n z.1 z.2 hz
  markov_opinion := inferInstance
  markov_smoothing n := isMarkovKernel_absorb _ _ fun z => h0 n z.1
  invariant n x := by
    ext s hs
    have h1 (y : E) := congrArg (fun μ : Measure E => μ s)
      (absorb_add (g := fun z : (Fin n → E) × E => g n z.1) (κ := K n)
        (η := (Q n).comap Prod.fst measurable_fst) ((hg n).comp measurable_fst)
        (fun z hz => hmin n z.1 z.2 hz) (x, y))
    simp only [add_apply, smul_apply, smul_eq_mul, Kernel.comap_apply] at h1
    have h2 : ∫⁻ y, ENNReal.ofReal (g n x) * K n (x, y) s ∂(Q n x) =
        ENNReal.ofReal (g n x) * Q n x s := by
      have h3 := congrArg (fun μ : Measure E => μ s) (hinv n x)
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)] at h3
      have h5 : Measurable fun y => K n (x, y) s :=
        ((K n).measurable_coe hs).comp measurable_prodMk_left
      rw [lintegral_const_mul _ h5]
      exact congrArg (ENNReal.ofReal (g n x) * ·) h3
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp only [Kernel.sectR_apply]
    refine absorb_cancel (h0 n x) (measure_ne_top (Q n x) s) ?_
    have h4 := lintegral_congr (μ := Q n x) h1
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one, h2] at h4
    exact h4
  update n x y := by
    rw [hrec n x y]
    exact ((gain_step_iff (gain_one_le ha n) (hN n x)).2 (absorb_add
      (g := fun z : (Fin n → E) × E => g n z.1) (κ := K n)
      (η := (Q n).comap Prod.fst measurable_fst) ((hg n).comp measurable_fst)
      (fun z hz => hmin n z.1 z.2 hz) (x, y))).symm




theorem exists_harmonicRule_iff (ha : 0 ≤ a) (hinv : ∀ n x, (K n).sectR x ∘ₘ Q n x = Q n x)
    (hg : ∀ n, Measurable (g n)) (h0 : ∀ n x, 0 ≤ g n x) (hN : ∀ n x, g n x ≤ a + n + 1)
    (hrec : IsGainRecursion Q K g a) :
    (∃ r : HarmonicRule E a, r.opinion = Q) ↔ IsMinorized Q K g := by
  constructor
  · rintro ⟨r, rfl⟩ n x y hz
    have h1 := (r.update n x y).symm.trans (hrec n x y)
    have h2 := (gain_step_iff (gain_one_le ha n) (hN n x)).1 h1
    rw [ENNReal.ofReal_of_nonpos (by linarith : 1 - g n x ≤ 0), zero_smul, add_zero] at h2
    exact (exists_absorbed_row_iff hz).1 ⟨_, h2⟩
  · intro hmin
    exact ⟨gainRule ha hinv hg h0 hN hrec hmin, rfl⟩

omit [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] in
 
theorem isMinorized_of_le_one (h1 : ∀ n x, g n x ≤ 1) : IsMinorized Q K g :=
  fun n x _ hz => absurd hz (not_lt.2 (h1 n x))

end Rule

section ConstantGain

variable {g : ℝ}

theorem gain_sq_div_eq_iff (hg : 1 / 2 < g) {t : ℝ} :
    g ^ 2 / (2 * g - 1) = t ↔ g ^ 2 = t * (2 * g - 1) :=
  div_eq_iff (by linarith)



theorem gain_covariances_eq_iff (hg : 1 / 2 < g) {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : V} (hS : S ≠ 0) : (g ^ 2 / (2 * g - 1)) • S = g ^ 2 • S ↔ g = 1 := by
  rw [(smul_left_injective ℝ hS).eq_iff, gain_sq_div_eq_iff hg]
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  constructor
  · intro h
    have h1 : 2 * g - 1 = 1 := by
      refine mul_left_cancel₀ hg2 ?_
      rw [mul_one]
      exact h.symm
    linarith
  · rintro rfl
    norm_num

 
theorem gain_sampling_covariance_eq_iff (hg : 1 / 2 < g) {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : V} (hS : S ≠ 0) : (g ^ 2 / (2 * g - 1)) • S = S ↔ g = 1 := by
  nth_rewrite 2 [← one_smul ℝ S]
  rw [(smul_left_injective ℝ hS).eq_iff, gain_sq_div_eq_iff hg]
  constructor
  · intro h
    have h1 : (g - 1) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h1]
  · rintro rfl
    norm_num

namespace StepWeights

variable {a : ℝ} {w : StepWeights} {E : Type u} [MeasurableSpace E] (Q₀ P : Measure E)
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] {Φ : E → H}

omit [IsProbabilityMeasure Q₀] in
 
theorem tendsto_gain_sampling_covariance (ha : 0 < a) (hg : 1 / 2 < g)
    (hw : ∀ i, w i = g / (a + i + 1)) (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) :
    Tendsto (fun n : ℕ => (n : ℝ) •
      featureCovariance (Measure.infinitePi fun _ : ℕ => P) (w.sampleMean Q₀ Φ n)) atTop
        (𝓝 ((g ^ 2 / (2 * g - 1)) • featureCovariance P Φ)) := by
  simp only [w.featureCovariance_sampleMean Q₀ P hΦ h0 hi, smul_smul]
  exact (tendsto_mul_sampleFactor_gain ha hg hw).smul_const _



theorem tendsto_gain_continuation_covariance (ha : 0 ≤ a)
    (hw : ∀ i, w i = g / (a + i + 1)) (hΦ : StronglyMeasurable Φ) (x : ∀ n, Fin n → E)
    (hi : ∀ n, MemLp Φ 2 (w.opinion Q₀ n (x n))) {Θ : ℕ → (ℕ → E) → H}
    (hΘ : ∀ n, ∀ᵐ y ∂(w.continuationLaw Q₀ n (x n)),
      Tendsto (fun k => w.meanPath Q₀ Φ n (x n) k y) atTop (𝓝 (Θ n y))) {C : H →L[ℝ] H}
    (hC : Tendsto (fun n => featureCovariance (w.opinion Q₀ n (x n)) Φ) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) • featureCovariance (w.continuationLaw Q₀ n (x n)) (Θ n)) atTop
      (𝓝 (g ^ 2 • C)) := by
  simp only [fun n => w.featureCovariance_terminal Q₀ n (x n) hΦ (hi n) (hΘ n), smul_smul]
  exact (tendsto_mul_tailFactor_gain ha hw).smul hC

end StepWeights

end ConstantGain

end CovarianceLoss.SpectralCollapse
