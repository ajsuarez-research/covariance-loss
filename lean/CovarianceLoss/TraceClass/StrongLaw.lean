import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.GaussianInterval.BootstrapProcess
import CovarianceLoss.TraceClass.OneStep





















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open Operator
open scoped Topology ENNReal NNReal

universe u v

section Comparison

variable {E : Type*} [MeasurableSpace E] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

 
theorem norm_tensor_sub_tensor_le (u v : H) :
    ‖tensor u u - tensor v v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  refine norm_le_of_traceNormLE ?_
  rw [map_sub]
  exact traceNormLE_rankOne_sub u v



theorem norm_covariance_sub_le (q p : Measure E) (Φ : E → H) :
    ‖covariance q Φ - covariance p Φ‖ ≤
      ‖∫ z, tensor (Φ z) (Φ z) ∂q - ∫ z, tensor (Φ z) (Φ z) ∂p‖ +
        (‖∫ z, Φ z ∂q‖ + ‖∫ z, Φ z ∂p‖) * ‖∫ z, Φ z ∂q - ∫ z, Φ z ∂p‖ := by
  rw [covariance, covariance, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_tensor_sub_tensor_le _ _))



theorem tendsto_covariance {ι : Type*} {l : Filter ι} {Q : ι → Measure E} {P : Measure E}
    (h1 : Tendsto (fun i => ∫ z, Φ z ∂Q i) l (𝓝 (∫ z, Φ z ∂P)))
    (h2 : Tendsto (fun i => ∫ z, tensor (Φ z) (Φ z) ∂Q i) l (𝓝 (∫ z, tensor (Φ z) (Φ z) ∂P))) :
    Tendsto (fun i => covariance (Q i) Φ) l (𝓝 (covariance P Φ)) :=
  h2.sub ((continuous_tensor_self.tendsto (∫ z, Φ z ∂P)).comp h1)



theorem norm_integral_tensor_sub_tensor_le [CompleteSpace H] {K : Measure E}
    [IsProbabilityMeasure K] (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (x : E) :
    ‖∫ z, tensor (Φ z) (Φ z) ∂K - tensor (Φ x) (Φ x)‖ ≤ 2 * B * ∫ z, ‖Φ z - Φ x‖ ∂K := by
  have h1 : MemLp Φ 2 K := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 : Integrable (fun z => ‖Φ z - Φ x‖) K :=
    ((h1.integrable one_le_two).sub (integrable_const (Φ x))).norm
  have h3 : ∫ z, tensor (Φ z) (Φ z) ∂K - tensor (Φ x) (Φ x) =
      ∫ z, (tensor (Φ z) (Φ z) - tensor (Φ x) (Φ x)) ∂K := by
    rw [integral_sub (integrable_tensor h1 h1) (integrable_const _), integral_const, probReal_univ,
      one_smul]
  rw [h3, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h2.const_mul (2 * B)) (ae_of_all _ fun z => ?_)
  refine (norm_tensor_sub_tensor_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [hB z, hB x]) (norm_nonneg _)

omit [InnerProductSpace ℝ H] in
 
theorem integral_norm_sub_le_of_lipschitz [PseudoMetricSpace E] {K : Measure E}
    [IsProbabilityMeasure K] {L : ℝ≥0} (hL : LipschitzWith L Φ) {w : ℝ} {x : E}
    (hw : ∀ᵐ z ∂K, dist z x ≤ w) : ∫ z, ‖Φ z - Φ x‖ ∂K ≤ L * w := by
  have h : ∀ᵐ z ∂K, ‖‖Φ z - Φ x‖‖ ≤ L * w := by
    filter_upwards [hw] with z hz
    rw [norm_norm, ← dist_eq_norm]
    exact (hL.dist_le_mul z x).trans (mul_le_mul_of_nonneg_left hz L.2)
  have h1 := norm_integral_le_of_norm_le_const h
  rw [probReal_univ, mul_one] at h1
  exact (Real.le_norm_self _).trans h1

end Comparison

section StrongLaw

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem strong_law_infinitePi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ψ : E → F} (hΨ : StronglyMeasurable Ψ) (hi : Integrable Ψ P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) atTop
        (𝓝 (∫ z, Ψ z ∂P)) := by
  let := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hm : Measurable Ψ := hΨ.measurable
  have h0 := identDistrib_eval (P := P) hm 0
  have h1 := strong_law_ae (μ := Measure.infinitePi fun _ : ℕ => P) (fun i ω => Ψ (ω i))
    (h0.integrable_iff.2 hi) (fun i j hij => (iIndepFun_infinitePi (P := fun _ : ℕ => P)
      (X := fun _ => Ψ) fun _ => hm).indepFun hij)
    fun i => (identDistrib_eval hm i).trans h0.symm
  rwa [h0.integral_eq] at h1

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
theorem strong_law_tensor (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, tensor (Φ (ω i)) (Φ (ω i))) atTop
        (𝓝 (∫ z, tensor (Φ z) (Φ z) ∂P)) := by
  have h1 : StronglyMeasurable fun z => tensor (Φ z) (Φ z) :=
    continuous_tensor_self.comp_stronglyMeasurable hΦ
  have h2 : Integrable (fun z => tensor (Φ z) (Φ z)) P := integrable_tensor hi hi
  exact strong_law_infinitePi (F := Operator H) (Ψ := fun z => tensor (Φ z) (Φ z)) h1 h2

omit [IsProbabilityMeasure P] in
 
theorem integral_empiricalLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ψ : E → F} (hΨ : StronglyMeasurable Ψ) (n : ℕ) (ω : ℕ → E) :
    ∫ z, Ψ z ∂empiricalLaw (samplePrefix n ω) = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i) := by
  rw [empiricalLaw, integral_weightedAtoms _ (fun _ => by positivity) hΨ, ← Finset.smul_sum,
    Finset.sum_range]
  rfl



theorem ae_tendsto_covariance_empiricalLaw (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => covariance (empiricalLaw (samplePrefix n ω)) Φ) atTop
        (𝓝 (covariance P Φ)) := by
  have h1 : StronglyMeasurable fun z => tensor (Φ z) (Φ z) :=
    continuous_tensor_self.comp_stronglyMeasurable hΦ
  filter_upwards [strong_law_infinitePi hΦ (hi.integrable one_le_two), strong_law_tensor hΦ hi]
    with ω h2 h3
  refine tendsto_covariance ?_ ?_
  · simp only [integral_empiricalLaw hΦ]
    exact h2
  · simp only [integral_empiricalLaw h1]
    exact h3

end StrongLaw

section Harmonic

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 ≤ a)

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F} {B : ℝ}
  (hΨ : StronglyMeasurable Ψ) (hB : ∀ x, ‖Ψ x‖ ≤ B)

include ha hΨ hB

 
theorem smul_integral_opinion_succ (n : ℕ) (ω : ℕ → E) :
    (a + (n + 1 : ℕ)) • ∫ z, Ψ z ∂R.opinion (n + 1) (samplePrefix (n + 1) ω) =
      (a + n) • ∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) +
        ∫ z, Ψ z ∂R.smoothing n (samplePrefix n ω, ω n) := by
  exact R.smul_integral_opinion_succ ha hΨ hB n ω




theorem telescoped_centering (n : ℕ) (ω : ℕ → E) :
    (a + n) • (∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) -
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) =
      a • (∫ z, Ψ z ∂R.opinion 0 (samplePrefix 0 ω) - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) +
        ∑ i ∈ Finset.range n, (∫ z, Ψ z ∂R.smoothing i (samplePrefix i ω, ω i) - Ψ (ω i)) := by
  exact R.telescoped_centering_sum ha hΨ hB n ω



theorem norm_centering_le {n : ℕ} (hn : 0 < a + n) (ω : ℕ → E) :
    ‖∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)‖ ≤
      (2 * a * B + ∑ i ∈ Finset.range n,
        ‖∫ z, Ψ z ∂R.smoothing i (samplePrefix i ω, ω i) - Ψ (ω i)‖) / (a + n) := by
  set S := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)
  have h1 := congrArg norm (telescoped_centering R ha hΨ hB n ω)
  have h2 : ‖S‖ ≤ B := by
    have h3 : ‖∑ i ∈ Finset.range n, Ψ (ω i)‖ ≤ n * B := by
      refine (norm_sum_le _ _).trans ?_
      have h5 := Finset.sum_le_card_nsmul (Finset.range n) (fun i => ‖Ψ (ω i)‖) B fun i _ => hB _
      rwa [Finset.card_range, nsmul_eq_mul] at h5
    rw [norm_smul, norm_inv, Real.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (norm_nonneg _).trans (hB (ω 0))
    · rwa [inv_mul_le_iff₀ (by exact_mod_cast hn)]
  have h3 : ‖∫ z, Ψ z ∂R.opinion 0 (samplePrefix 0 ω)‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  rw [le_div_iff₀ hn, mul_comm]
  rw [norm_smul, Real.norm_of_nonneg hn.le] at h1
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
  rw [norm_smul, Real.norm_of_nonneg ha]
  have h4 := mul_le_mul_of_nonneg_left ((norm_sub_le (∫ z, Ψ z ∂R.opinion 0 (samplePrefix 0 ω))
    S).trans (add_le_add h3 h2)) ha
  linarith



theorem tendsto_integral_opinion {ω : ℕ → E} {c : F}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ‖∫ z, Ψ z ∂R.smoothing i (samplePrefix i ω, ω i) - Ψ (ω i)‖) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ z, Ψ z ∂R.opinion n (samplePrefix n ω)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (2 * a * B) + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ‖∫ z, Ψ z ∂R.smoothing i (samplePrefix i ω, ω i) - Ψ (ω i)‖) atTop (𝓝 0) := by
    have h2 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * a * B)
    simpa using h2.add h
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ω 0))
  have h3 : Tendsto (fun n => ∫ z, Ψ z ∂R.opinion n (samplePrefix n ω) -
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ (ω i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine (norm_centering_le R ha hΨ hB (by positivity) ω).trans ?_
    rw [← mul_add, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ hn0 (by linarith)) (by positivity)
  simpa using h3.add hc

end Banach

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B : ℝ} (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)

include ha hΦ hB




theorem norm_secondMoment_centering_le {n : ℕ} (hn : 0 < a + n) (ω : ℕ → E) {δ : ℕ → ℝ}
    (hδ : ∀ i < n, ∫ z, ‖Φ z - Φ (ω i)‖ ∂R.smoothing i (samplePrefix i ω, ω i) ≤ δ i) :
    ‖∫ z, tensor (Φ z) (Φ z) ∂R.opinion n (samplePrefix n ω) -
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, tensor (Φ (ω i)) (Φ (ω i))‖ ≤
      (2 * a * B ^ 2 + 2 * B * ∑ i ∈ Finset.range n, δ i) / (a + n) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ω 0))
  have h1 : StronglyMeasurable fun z => tensor (Φ z) (Φ z) :=
    continuous_tensor_self.comp_stronglyMeasurable hΦ
  have h2 : ∀ x, ‖tensor (Φ x) (Φ x)‖ ≤ B ^ 2 := fun x => by
    rw [norm_tensor, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  refine (norm_centering_le R ha h1 h2 hn ω).trans ?_
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hn.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact (norm_integral_tensor_sub_tensor_le hΦ hB (ω i)).trans
    (mul_le_mul_of_nonneg_left (hδ i (Finset.mem_range.1 hi)) (by positivity))




theorem norm_secondMoment_centering_le_of_lipschitz [PseudoMetricSpace E] {L : ℝ≥0}
    (hL : LipschitzWith L Φ) {w : ℕ → ℝ}
    (hw : ∀ i (x : Fin i → E) y, ∀ᵐ z ∂R.smoothing i (x, y), dist z y ≤ w i) {n : ℕ}
    (hn : 0 < a + n) (ω : ℕ → E) :
    ‖∫ z, tensor (Φ z) (Φ z) ∂R.opinion n (samplePrefix n ω) -
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, tensor (Φ (ω i)) (Φ (ω i))‖ ≤
      (2 * a * B ^ 2 + 2 * B * L * ∑ i ∈ Finset.range n, w i) / (a + n) := by
  have h := norm_secondMoment_centering_le R ha hΦ hB hn ω (δ := fun i => L * w i) fun i _ =>
    integral_norm_sub_le_of_lipschitz hL (hw i _ _)
  rwa [← Finset.mul_sum, ← mul_assoc] at h

variable {P : Measure E} [IsProbabilityMeasure P]



theorem ae_tendsto_covariance_opinion
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, ∫ z, ‖Φ z - Φ (ω i)‖ ∂R.smoothing i (samplePrefix i ω, ω i))
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => covariance (R.opinion n (samplePrefix n ω)) Φ) atTop
        (𝓝 (covariance P Φ)) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : MemLp Φ 2 q :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : StronglyMeasurable fun z => tensor (Φ z) (Φ z) :=
    continuous_tensor_self.comp_stronglyMeasurable hΦ
  have h2 : ∀ x, ‖tensor (Φ x) (Φ x)‖ ≤ B ^ 2 := fun x => by
    rw [norm_tensor, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  filter_upwards [h, strong_law_infinitePi hΦ ((hi P).integrable one_le_two),
    strong_law_tensor hΦ (hi P)] with ω h3 h4 h5
  refine tendsto_covariance (tendsto_integral_opinion R ha hΦ hB ?_ h4)
    (tendsto_integral_opinion R ha h1 h2 ?_ h5)
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_) h3
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    have h6 : ∫ z, Φ z ∂R.smoothing i (samplePrefix i ω, ω i) - Φ (ω i) =
        ∫ z, (Φ z - Φ (ω i)) ∂R.smoothing i (samplePrefix i ω, ω i) := by
      rw [integral_sub ((hi _).integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    rw [h6]
    exact norm_integral_le_integral_norm _
  · have h7 : Tendsto (fun n : ℕ => 2 * B * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∫ z, ‖Φ z - Φ (ω i)‖ ∂R.smoothing i (samplePrefix i ω, ω i))) atTop (𝓝 0) := by
      simpa using h3.const_mul (2 * B)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h7
    rw [mul_left_comm, Finset.mul_sum (Finset.range n) _ (2 * B)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      norm_integral_tensor_sub_tensor_le hΦ hB (ω i)) (by positivity)



theorem ae_tendsto_covariance_opinion_of_lipschitz [PseudoMetricSpace E] {L : ℝ≥0}
    (hL : LipschitzWith L Φ) {w : ℕ → ℝ}
    (hw : ∀ i (x : Fin i → E) y, ∀ᵐ z ∂R.smoothing i (x, y), dist z y ≤ w i)
    (hw0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w i) atTop (𝓝 0)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n => covariance (R.opinion n (samplePrefix n ω)) Φ) atTop
        (𝓝 (covariance P Φ)) := by
  refine ae_tendsto_covariance_opinion R ha hΦ hB (ae_of_all _ fun ω => ?_)
  have h1 : Tendsto (fun n : ℕ => (L : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w i)) atTop
      (𝓝 0) := by
    simpa using hw0.const_mul (L : ℝ)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
  rw [mul_left_comm, Finset.mul_sum (Finset.range n) _ (L : ℝ)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    integral_norm_sub_le_of_lipschitz hL (hw i _ _)) (by positivity)

end Harmonic

end CovarianceLoss.TraceClass
