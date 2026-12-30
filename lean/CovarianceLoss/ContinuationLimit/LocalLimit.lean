import CovarianceLoss.ContinuationLimit.SequenceLimit













namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Φ : E → F} {B : ℝ}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {Ψ : E → G} {C : ℝ} {ψ : G}

section Sequence

variable {a : ℕ → ℝ}



theorem settled_mem (R : ∀ j, HarmonicRule E (a j)) {f : E → ℝ} (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {n : ℕ → ℕ} (x : ∀ j, Fin (n j) → E)
    (hx : Tendsto (fun j => ∫ z, Ψ z ∂(R j).opinion (n j) (x j)) atTop (𝓝 ψ)) {v : ℝ}
    (hloc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ k, ∀ z : Fin (n j + k) → E,
      ‖∫ w, Ψ w ∂(R j).opinion (n j + k) z - ψ‖ ≤ δ →
        |smoothedVariance (R j) f (n j + k) z - v| ≤ ε) :
    0 ≤ v ∧ v ≤ B ^ 2 := by
  have h1 : Tendsto (fun j => smoothedVariance (R j) f (n j) (x j)) atTop (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := hloc (ε / 2) (half_pos hε)
    filter_upwards [h2, Metric.tendsto_nhds.1 hx δ hδ] with j hj1 hj2
    rw [dist_eq_norm] at hj2
    rw [Real.dist_eq]
    exact (hj1 0 (x j) hj2.le).trans_lt (half_lt_self hε)
  exact ⟨ge_of_tendsto' h1 fun j => (smoothedVariance_mem (R j) hf hB (n j) (x j)).1,
    le_of_tendsto' h1 fun j => (smoothedVariance_mem (R j) hf hB (n j) (x j)).2⟩

variable [StandardBorelSpace E] [Nonempty E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [CompleteSpace G]






theorem tendsto_wassersteinTwo_errorLaw_of_local (R : ∀ j, HarmonicRule E (a j))
    (ha : ∀ j, 0 < a j) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hΨ : StronglyMeasurable Ψ) (hC : ∀ y, ‖Ψ y‖ ≤ C) {n m : ℕ → ℕ} (x : ∀ j, Fin (n j) → E)
    (hm : ∀ j, (m j : ℝ) ≤ a j + n j) (hs : Tendsto (fun j => a j + n j) atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) * (a j + n j + 1)⁻¹) atTop (𝓝 1))
    (hx : Tendsto (fun j => ∫ z, Ψ z ∂(R j).opinion (n j) (x j)) atTop (𝓝 ψ)) {ν : Measure F}
    [IsProbabilityMeasure ν] {v : F → ℝ} (hν : ∀ t, charFun ν t = (Real.exp (-(v t / 2)) : ℂ))
    (hloc : ∀ t, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ k,
      ∀ z : Fin (n j + k) → E, ‖∫ w, Ψ w ∂(R j).opinion (n j + k) z - ψ‖ ≤ δ →
        |smoothedVariance (R j) (fun y => ⟪t, Φ y⟫) (n j + k) z - v t| ≤ ε) :
    Tendsto (fun j => wassersteinTwo (errorLaw (R j) Φ (m j) (n j) (x j)) ν) atTop (𝓝 0) := by
  have hf (t : F) : Measurable fun y => ⟪t, Φ y⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
  have hv (t : F) := settled_mem R (hf t) (abs_inner_le_of_norm_le hB t) x hx (hloc t)
  refine tendsto_wassersteinTwo_errorLaw R ha hΦ hB x hm hs hr hν (fun t => (hv t).1)
    (fun t => (hv t).2) fun t ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := hloc t (ε / 2) (half_pos hε)
  have h2 : Tendsto (fun j => (‖t‖ * B) ^ 2 * (16 * C ^ 2 / (a j + n j) / δ ^ 2)) atTop (𝓝 0) := by
    have h3 := ((tendsto_const_nhds (x := 16 * C ^ 2)).div_atTop hs).div_const (δ ^ 2)
    simpa using h3.const_mul ((‖t‖ * B) ^ 2)
  filter_upwards [h1, h2.eventually (ge_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.1 hx (δ / 2) (half_pos hδ)] with j hj1 hj2 hj3 k
  rw [dist_eq_norm] at hj3
  refine (integral_abs_smoothedVariance_sub_le (R j) (ha j) (hf t) (abs_inner_le_of_norm_le hB t)
    hΨ hC hδ (half_pos hε).le (hv t).1 (hv t).2 (n j) (x j) hj3.le k (hj1 k)).trans ?_
  linarith

end Sequence

section OneRule

variable {a : ℝ}



def SettlesAt (R : HarmonicRule E a) (f : E → ℝ) (Ψ : E → G) (ψ : G) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E,
    ‖∫ z, Ψ z ∂R.opinion n x - ψ‖ ≤ δ → |smoothedVariance R f n x - v| ≤ ε

theorem tendsto_natCast_mul_inv_add (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (a + n + 1)⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - (a + 1) * (a + n + 1 : ℝ)⁻¹) atTop
      (𝓝 (1 - (a + 1) * 0)) := by
    refine tendsto_const_nhds.sub (Tendsto.const_mul (a + 1) (Tendsto.inv_tendsto_atTop ?_))
    exact tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  have h2 : Tendsto (fun n : ℕ => a + n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h2.eventually_gt_atTop 0] with n hn
  field_simp
  ring

variable [StandardBorelSpace E] [Nonempty E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [CompleteSpace G]





theorem exists_wassersteinTwo_scaledFeatureLaw_le (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hΨ : StronglyMeasurable Ψ)
    (hC : ∀ y, ‖Ψ y‖ ≤ C) {ν : Measure F} [IsProbabilityMeasure ν] {v : F → ℝ}
    (hν : ∀ t, charFun ν t = (Real.exp (-(v t / 2)) : ℂ))
    (hloc : ∀ t, SettlesAt R (fun y => ⟪t, Φ y⟫) Ψ ψ (v t)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n → E, ‖∫ z, Ψ z ∂R.opinion n x - ψ‖ ≤ δ →
      wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure F) ν ≤ ε := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  by_contra! h
  choose n hn x hx hW using fun j : ℕ => h ((j : ℝ) + 1)⁻¹ (by positivity) j
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have h1 : Tendsto (fun j => ∫ z, Ψ z ∂R.opinion (n j) (x j)) atTop (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hx ?_
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := tendsto_wassersteinTwo_errorLaw_of_local (fun _ => R) (fun _ => ha) hΦ hB hΨ hC x
    (m := n) (fun j => by linarith)
    (tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hn'))
    ((tendsto_natCast_mul_inv_add a).comp hn') h1 hν fun t η hη => by
      obtain ⟨δ, hδ, N, hN⟩ := hloc t η hη
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hn'.eventually_ge_atTop N] with j hj k z hz
      exact hN (n j + k) (hj.trans (Nat.le_add_right _ _)) z hz
  obtain ⟨j, hj⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  have h3 := hW j
  rw [errorLaw_self R hΦ] at h3
  exact absurd hj h3.le.not_gt



theorem tendsto_wassersteinTwo_scaledFeatureLaw (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hΨ : StronglyMeasurable Ψ)
    (hC : ∀ y, ‖Ψ y‖ ≤ C) {ν : Measure F} [IsProbabilityMeasure ν] {v : F → ℝ}
    (hν : ∀ t, charFun ν t = (Real.exp (-(v t / 2)) : ℂ))
    (hloc : ∀ t, SettlesAt R (fun y => ⟪t, Φ y⟫) Ψ ψ (v t)) {x : ℕ → E}
    (hx : Tendsto (fun n => ∫ z, Ψ z ∂R.opinion n (samplePrefix n x)) atTop (𝓝 ψ)) :
    Tendsto (fun n => wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure F) ν)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ :=
    exists_wassersteinTwo_scaledFeatureLaw_le R ha hΦ hB hΨ hC hν hloc hε
  obtain ⟨N', hN'⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hx δ hδ)
  refine ⟨max N N', fun n hn => hN n ((le_max_left _ _).trans hn) _ ?_⟩
  rw [← dist_eq_norm]
  exact (hN' n ((le_max_right _ _).trans hn)).le



theorem tendsto_measure_lt_wassersteinTwo (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hΨ : StronglyMeasurable Ψ)
    (hC : ∀ y, ‖Ψ y‖ ≤ C) {ν : Measure F} [IsProbabilityMeasure ν] {v : F → ℝ}
    (hν : ∀ t, charFun ν t = (Real.exp (-(v t / 2)) : ℂ))
    (hloc : ∀ t, SettlesAt R (fun y => ⟪t, Φ y⟫) Ψ ψ (v t)) {P : Measure (ℕ → E)}
    (hx : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      P {x | δ < ‖∫ z, Ψ z ∂R.opinion n (samplePrefix n x) - ψ‖}) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n =>
      P {x | ε < wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure F) ν})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    exists_wassersteinTwo_scaledFeatureLaw_le R ha hΦ hB hΨ hC hν hloc hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun x hxn => ?_
  rw [Set.mem_ofPred_eq] at hxn ⊢
  by_contra hcon
  exact absurd (hN n hn _ (not_lt.1 hcon)) hxn.not_ge

end OneRule

end CovarianceLoss.ContinuationLimit
