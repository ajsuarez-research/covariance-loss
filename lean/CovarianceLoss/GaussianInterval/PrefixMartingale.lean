import Mathlib.Probability.HasCondDistrib
import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.GaussianInterval.MartingaleMoments
import CovarianceLoss.GaussianInterval.PosteriorLaw











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

section InMeasure

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]

 
theorem tendstoInMeasure_of_tendsto_integral_sq {X : ℕ → Ω → H} (hX : ∀ n, MemLp (X n) 2 μ)
    (h : Tendsto (fun n => ∫ ω, ‖X n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) : TendstoInMeasure μ X atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
  have h1 (n : ℕ) : eLpNorm (X n - 0) 2 μ = ENNReal.ofReal √(∫ ω, ‖X n ω‖ ^ 2 ∂μ) := by
    rw [sub_zero, (hX n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    simp
  simp only [h1]
  have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h)
  simpa using h2



theorem tendstoInMeasure_of_norm_le_add {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {X : ℕ → Ω → H} {Y : ℕ → Ω → F} {Z : ℕ → Ω → G} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hY : TendstoInMeasure μ Y atTop 0) (hZ : TendstoInMeasure μ Z atTop 0)
    (h : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ c n + ‖Y n ω‖ + ‖Z n ω‖) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY hZ ⊢
  simp only [Pi.zero_apply, sub_zero] at hY hZ ⊢
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  have h1 := (hY _ h3).add (hZ _ h3)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, hc.eventually_lt_const h3] with n hn hcn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
  linarith [hn ω, hcon.1, hcon.2]

end InMeasure

section Prefix

variable {E : Type*} [MeasurableSpace E]

omit [MeasurableSpace E] in
theorem samplePrefix_succ (n : ℕ) (ω : ℕ → E) :
    samplePrefix (n + 1) ω = Fin.snoc (α := fun _ => E) (samplePrefix n ω) (ω n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [samplePrefix]
  · simp [samplePrefix]

 
def prefixFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) :=
  Agreement.Probability.prefixFiltration E

theorem measurable_prefix_next {i k : ℕ} (h : i < k) :
    Measurable[prefixFiltration E k] fun ω : ℕ → E => (samplePrefix i ω, ω i) := by
  have h1 : Measurable fun x : Fin k → E =>
      ((fun j : Fin i => x ⟨j, j.2.trans h⟩), x ⟨i, h⟩) :=
    (Measurable.of_eval fun j => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact h1.comp (comap_measurable (samplePrefix k))

variable (P : Measure E) [IsProbabilityMeasure P]

 
theorem map_prefix_next (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun ω => (samplePrefix n ω, ω n)) =
      (Measure.pi fun _ : Fin n => P).prod P :=
  (Agreement.Probability.measurePreserving_prefix_next P n).map_eq

theorem hasCondDistrib_next (n : ℕ) :
    HasCondDistrib (fun ω : ℕ → E => ω n) (samplePrefix n) (Kernel.const _ P)
      (Measure.infinitePi fun _ : ℕ => P) where
  aemeasurable := ((measurable_samplePrefix n).prodMk (measurable_pi_apply n)).aemeasurable
  map_eq := by rw [map_prefix_next, map_samplePrefix, Measure.compProd_const]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {g : (Fin n → E) → E → F}

omit [NormedSpace ℝ F] in
theorem integrable_prefix_next (hg : StronglyMeasurable fun z : (Fin n → E) × E => g z.1 z.2)
    {C : ℝ} (hC : ∀ x y, ‖g x y‖ ≤ C) :
    Integrable (fun ω => g (samplePrefix n ω) (ω n)) (Measure.infinitePi fun _ : ℕ => P) := by
  have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
  exact Integrable.of_bound (hg.comp_measurable hm).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC _ _)

 
theorem integral_prefix_next (hg : StronglyMeasurable fun z : (Fin n → E) × E => g z.1 z.2)
    {C : ℝ} (hC : ∀ x y, ‖g x y‖ ≤ C) :
    ∫ ω, g (samplePrefix n ω) (ω n) ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ ω, ∫ y, g (samplePrefix n ω) y ∂P ∂(Measure.infinitePi fun _ : ℕ => P) := by
  have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
  have hi : Integrable (fun z : (Fin n → E) × E => g z.1 z.2)
      ((Measure.pi fun _ : Fin n => P).prod P) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => hC _ _)
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P) hm.aemeasurable
    (f := fun z : (Fin n → E) × E => g z.1 z.2) hg.aestronglyMeasurable
  have h2 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P)
    (measurable_samplePrefix n).aemeasurable (f := fun x : Fin n → E => ∫ y, g x y ∂P)
    hg.integral_prod_right'.aestronglyMeasurable
  rw [← h1, ← h2, map_prefix_next, map_samplePrefix, integral_prod _ hi]

 
theorem condExp_prefix_next [CompleteSpace F] [StandardBorelSpace E] [Nonempty E]
    (hg : StronglyMeasurable fun z : (Fin n → E) × E => g z.1 z.2) {C : ℝ}
    (hC : ∀ x y, ‖g x y‖ ≤ C) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => g (samplePrefix n ω) (ω n) |
        prefixFiltration E n] =ᵐ[Measure.infinitePi fun _ : ℕ => P]
      fun ω => ∫ y, g (samplePrefix n ω) y ∂P := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib (μ := Measure.infinitePi fun _ : ℕ => P)
    (measurable_samplePrefix n) (measurable_pi_apply n).aemeasurable hg
    (integrable_prefix_next P hg hC)
  have h2 := ae_of_ae_map (measurable_samplePrefix n).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix n).aemeasurable
      (measurable_pi_apply n).aemeasurable).mp (hasCondDistrib_next P n))
  refine h1.trans ?_
  filter_upwards [h2] with ω hω
  rw [hω, Kernel.const_apply]

end Prefix

section CentredSum

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def nextMean (P : Measure E) (g : ∀ n, (Fin n → E) → E → H) (n : ℕ)
    (x : Fin n → E) : H :=
  ∫ y, g n x y ∂P

 
noncomputable def nextVariance (P : Measure E) (g : ∀ n, (Fin n → E) → E → H) (n : ℕ)
    (x : Fin n → E) : ℝ :=
  ∫ y, ‖g n x y - nextMean P g n x‖ ^ 2 ∂P

 
noncomputable def centredSum (P : Measure E) (g : ∀ n, (Fin n → E) → E → H) (n : ℕ)
    (ω : ℕ → E) : H :=
  ∑ i ∈ range n, (g i (samplePrefix i ω) (ω i) - nextMean P g i (samplePrefix i ω))

variable {P : Measure E} [IsProbabilityMeasure P] {g : ∀ n, (Fin n → E) → E → H} {C : ℝ}

theorem norm_nextMean_le (hC : ∀ n x y, ‖g n x y‖ ≤ C) (n : ℕ) (x : Fin n → E) :
    ‖nextMean P g n x‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := g n x) (ae_of_all _ (hC n x))
  rwa [probReal_univ, mul_one] at h

theorem norm_sub_nextMean_le (hC : ∀ n x y, ‖g n x y‖ ≤ C) (n : ℕ) (x : Fin n → E) (y : E) :
    ‖g n x y - nextMean P g n x‖ ≤ 2 * C := by
  linarith [norm_sub_le (g n x y) (nextMean P g n x), hC n x y, norm_nextMean_le (P := P) hC n x]

omit [IsProbabilityMeasure P] in
theorem nextVariance_nonneg (n : ℕ) (x : Fin n → E) : 0 ≤ nextVariance P g n x :=
  integral_nonneg fun _ => sq_nonneg _

theorem nextVariance_le (hC : ∀ n x y, ‖g n x y‖ ≤ C) (n : ℕ) (x : Fin n → E) :
    nextVariance P g n x ≤ (2 * C) ^ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun y => ‖g n x y - nextMean P g n x‖ ^ 2) (C := (2 * C) ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_nextMean_le hC n x y) 2)
  rw [probReal_univ, mul_one] at h
  exact (Real.le_norm_self _).trans h

theorem stronglyMeasurable_nextMean
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2) (n : ℕ) :
    StronglyMeasurable (nextMean P g n) :=
  (hg n).integral_prod_right'

theorem stronglyMeasurable_sub_nextMean
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2) (n : ℕ) :
    StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2 - nextMean P g n z.1 :=
  (hg n).sub ((stronglyMeasurable_nextMean hg n).comp_measurable measurable_fst)

theorem stronglyMeasurable_nextVariance
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2) (n : ℕ) :
    StronglyMeasurable (nextVariance P g n) :=
  StronglyMeasurable.integral_prod_right'
    (f := fun z : (Fin n → E) × E => ‖g n z.1 z.2 - nextMean P g n z.1‖ ^ 2)
    ((stronglyMeasurable_sub_nextMean hg n).norm.pow 2)

omit [IsProbabilityMeasure P] in
theorem centredSum_succ_sub (n : ℕ) (ω : ℕ → E) :
    centredSum P g (n + 1) ω - centredSum P g n ω =
      g n (samplePrefix n ω) (ω n) - nextMean P g n (samplePrefix n ω) := by
  rw [centredSum, sum_range_succ, ← centredSum, add_sub_cancel_left]

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H]

 
theorem boundedMartingale_centredSum
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2)
    (hC : ∀ n x y, ‖g n x y‖ ≤ C) :
    BoundedMartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) (centredSum P g)
      fun _ => 2 * C where
  start := ae_of_all _ fun ω => by simp [centredSum]
  adapted k := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    exact (stronglyMeasurable_sub_nextMean hg i).comp_measurable
      (measurable_prefix_next (mem_range.mp hi))
  bound k := ae_of_all _ fun ω => by
    rw [centredSum_succ_sub]
    exact norm_sub_nextMean_le hC k _ _
  centred k := by
    have h1 : (fun ω => centredSum P g (k + 1) ω - centredSum P g k ω) = fun ω =>
        g k (samplePrefix k ω) (ω k) - nextMean P g k (samplePrefix k ω) :=
      funext fun ω => centredSum_succ_sub k ω
    rw [h1]
    refine (condExp_prefix_next P (g := fun x y => g k x y - nextMean P g k x)
      (stronglyMeasurable_sub_nextMean hg k) (norm_sub_nextMean_le hC k)).trans
      (ae_of_all _ fun ω => ?_)
    have hi : Integrable (g k (samplePrefix k ω)) P :=
      Integrable.of_bound ((hg k).comp_measurable measurable_prodMk_left).aestronglyMeasurable C
        (ae_of_all _ (hC k _))
    change ∫ y, (g k (samplePrefix k ω) y - nextMean P g k (samplePrefix k ω)) ∂P = 0
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, nextMean,
      sub_self]

 
theorem integral_sq_centredSum
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2)
    (hC : ∀ n x y, ‖g n x y‖ ≤ C) (n : ℕ) :
    ∫ ω, ‖centredSum P g n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∑ i ∈ range n,
        ∫ ω, nextVariance P g i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P) := by
  induction n with
  | zero => simp [centredSum]
  | succ k ih =>
    rw [(boundedMartingale_centredSum hg hC).second_moment_succ k, ih, sum_range_succ]
    congr 1
    simp only [centredSum_succ_sub]
    refine integral_prefix_next P (g := fun x y => ‖g k x y - nextMean P g k x‖ ^ 2)
      (C := (2 * C) ^ 2) ((stronglyMeasurable_sub_nextMean hg k).norm.pow 2) fun x y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_nextMean_le hC k x y) 2




theorem tendstoInMeasure_centredSum
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2)
    (hC : ∀ n x y, ‖g n x y‖ ≤ C)
    (h : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, nextVariance P g i (samplePrefix i ω))
      atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ • centredSum P g n ω) atTop 0 := by
  have hm (i : ℕ) : StronglyMeasurable fun ω : ℕ → E => nextVariance P g i (samplePrefix i ω) :=
    (stronglyMeasurable_nextVariance hg i).comp_measurable (measurable_samplePrefix i)
  have hV0 (n : ℕ) (ω : ℕ → E) :
      0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, nextVariance P g i (samplePrefix i ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => nextVariance_nonneg i _)
  have hV1 (n : ℕ) (ω : ℕ → E) :
      |(n : ℝ)⁻¹ * ∑ i ∈ range n, nextVariance P g i (samplePrefix i ω)| ≤ (2 * C) ^ 2 := by
    rw [abs_of_nonneg (hV0 n ω)]
    have h1 := sum_le_card_nsmul (range n) (fun i => nextVariance P g i (samplePrefix i ω))
      ((2 * C) ^ 2) fun i _ => nextVariance_le hC i _
    rw [card_range, nsmul_eq_mul] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using sq_nonneg (2 * C)
    · rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
      exact h1
  rw [tendstoInMeasure_iff_norm] at h
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
  have h2 := tendsto_integral_abs_of_tendsto_measure
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => P)
    (X := fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, nextVariance P g i (samplePrefix i ω))
    (fun n => ((Finset.stronglyMeasurable_fun_sum _ fun i _ => hm i).const_mul
      _).aestronglyMeasurable) (fun n => ae_of_all _ (hV1 n)) h
  have hS := boundedMartingale_centredSum (P := P) hg hC
  refine tendstoInMeasure_of_tendsto_integral_sq (fun n => (hS.memLp n 2).const_smul _) ?_
  refine h2.congr fun n => ?_
  simp only [abs_of_nonneg (hV0 n _)]
  have h3 (i : ℕ) : Integrable (fun ω => nextVariance P g i (samplePrefix i ω))
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound (hm i).aestronglyMeasurable ((2 * C) ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nextVariance_nonneg i _)]
      exact nextVariance_le hC i _)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h3 i, ← integral_sq_centredSum hg hC n,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

end CentredSum

end CovarianceLoss.GaussianInterval
