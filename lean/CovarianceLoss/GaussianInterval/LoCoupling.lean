import CovarianceLoss.GaussianInterval.BootstrapProcess
import CovarianceLoss.QuadraticTransport












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

section Mixture

variable {E : Type*} [MeasurableSpace E] {w : ℝ}

 
theorem abs_cell_combine_sub_le (hw : 0 < w ∧ w < 1) (m r : ProbabilityMeasure E) (A : Set E) :
    |cell A (combine w m r) - cell A m| ≤ 1 - w := by
  have h1 : 0 ≤ cell A m := measureReal_nonneg
  have h2 : cell A m ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ cell A r := measureReal_nonneg
  have h4 : cell A r ≤ 1 := measureReal_le_one
  have h5 : 0 < 1 - w := sub_pos.2 hw.2
  rw [cell_combine A w hw, show w * cell A m + (1 - w) * cell A r - cell A m =
    (1 - w) * (cell A r - cell A m) by ring, abs_mul, abs_of_pos h5]
  exact mul_le_of_le_one_right h5.le (abs_le.2 ⟨by linarith, by linarith⟩)

theorem combine_eq (hw : 0 < w ∧ w < 1) (m r : ProbabilityMeasure E) :
    (combine w m r : Measure E) =
      ENNReal.ofReal (1 - w) • (r : Measure E) + ENNReal.ofReal w • (m : Measure E) := by
  have h : retained w = ENNReal.ofReal w := min_eq_left (ENNReal.ofReal_le_one.2 hw.2.le)
  change (1 - retained w) • (r : Measure E) + retained w • (m : Measure E) = _
  rw [h, ENNReal.ofReal_sub _ hw.1.le, ENNReal.ofReal_one]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : E → H} {C : ℝ}

theorem integral_combine (hw : 0 < w ∧ w < 1) {m r : ProbabilityMeasure E}
    (hm : Integrable Φ (m : Measure E)) (hr : Integrable Φ (r : Measure E)) :
    ∫ y, Φ y ∂(combine w m r : Measure E) =
      w • ∫ y, Φ y ∂(m : Measure E) + (1 - w) • ∫ y, Φ y ∂(r : Measure E) := by
  rw [combine_eq hw, integral_add_measure (hr.smul_measure ENNReal.ofReal_ne_top)
    (hm.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hw.1.le, ENNReal.toReal_ofReal (sub_nonneg.2 hw.2.le), add_comm]

theorem norm_integral_combine_sub_le (hw : 0 < w ∧ w < 1) (hΦ : StronglyMeasurable Φ)
    (hC : ∀ x, ‖Φ x‖ ≤ C) (m r : ProbabilityMeasure E) :
    ‖∫ y, Φ y ∂(combine w m r : Measure E) - ∫ y, Φ y ∂(m : Measure E)‖ ≤ (1 - w) * (2 * C) := by
  have h1 (p : ProbabilityMeasure E) : Integrable Φ (p : Measure E) :=
    Integrable.of_bound hΦ.aestronglyMeasurable C (ae_of_all _ hC)
  have h2 (p : ProbabilityMeasure E) : ‖∫ y, Φ y ∂(p : Measure E)‖ ≤ C := by
    have h3 := norm_integral_le_of_norm_le_const (μ := (p : Measure E)) (ae_of_all _ hC)
    rwa [probReal_univ, mul_one] at h3
  have h5 : 0 < 1 - w := sub_pos.2 hw.2
  rw [integral_combine hw (h1 m) (h1 r), show w • ∫ y, Φ y ∂(m : Measure E) +
    (1 - w) • ∫ y, Φ y ∂(r : Measure E) - ∫ y, Φ y ∂(m : Measure E) =
      (1 - w) • (∫ y, Φ y ∂(r : Measure E) - ∫ y, Φ y ∂(m : Measure E)) by module,
    norm_smul, Real.norm_of_nonneg h5.le]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) h5.le
  linarith [h2 m, h2 r]

end Mixture

 
theorem integral_one_sub_betaMeasure {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    ∫ w, (1 - w) ∂(betaMeasure b a) = a / (b + a) := by
  have h := beta_mixed_moment hb ha 0 1
  simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, add_zero, Nat.cast_one] at h
  rw [h, beta_add_right hb ha, mul_div_cancel_right₀ _ (beta_pos hb ha).ne']

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {n : ℕ} [NeZero n] (x : Fin n → E)

 
noncomputable def loCoupling : Measure (ℝ × ProbabilityMeasure E × ProbabilityMeasure E) :=
  (betaMeasure n a).prod
    ((stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).prod (stickLaw a ha Q₀))

include ha in
theorem isProbabilityMeasure_betaMeasure_nat (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (betaMeasure n a) :=
  isProbabilityMeasureBeta (Nat.cast_pos.2 (NeZero.pos n)) ha

instance isProbabilityMeasure_loCoupling : IsProbabilityMeasure (loCoupling Q₀ ha x) := by
  have := isProbabilityMeasure_betaMeasure_nat ha n
  unfold loCoupling
  infer_instance

theorem map_fst_loCoupling : (loCoupling Q₀ ha x).map (fun t => t.2.1) =
    stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x) := by
  have := isProbabilityMeasure_betaMeasure_nat ha n
  rw [show (fun t : ℝ × ProbabilityMeasure E × ProbabilityMeasure E => t.2.1) = Prod.fst ∘ Prod.snd
    from rfl, ← Measure.map_map measurable_fst measurable_snd, loCoupling]
  have h1 := Measure.snd_prod (μ := betaMeasure n a)
    (ν := (stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).prod (stickLaw a ha Q₀))
  have h2 := Measure.fst_prod (μ := stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x))
    (ν := stickLaw a ha Q₀)
  rw [Measure.snd] at h1
  rw [Measure.fst] at h2
  rw [h1, h2]

theorem ae_open_loCoupling : ∀ᵐ t ∂(loCoupling Q₀ ha x), 0 < t.1 ∧ t.1 < 1 :=
  Measure.quasiMeasurePreserving_fst.ae (beta_open_interval n a)

 
theorem ae_abs_cell_loCoupling_le : ∀ᵐ t ∂(loCoupling Q₀ ha x), ∀ A : Set E,
    |cell A (combine t.1 t.2.1 t.2.2) - cell A t.2.1| ≤ 1 - t.1 := by
  filter_upwards [ae_open_loCoupling Q₀ ha x] with t ht A
  exact abs_cell_combine_sub_le ht t.2.1 t.2.2 A

theorem integral_one_sub_loCoupling :
    ∫ t, (1 - t.1) ∂(loCoupling Q₀ ha x) = a / (a + n) := by
  have := isProbabilityMeasure_betaMeasure_nat ha n
  have h := integral_fun_fst (μ := betaMeasure n a)
    (ν := (stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).prod (stickLaw a ha Q₀))
    fun w : ℝ => 1 - w
  rw [loCoupling, h, probReal_univ, one_smul,
    integral_one_sub_betaMeasure (Nat.cast_pos.2 (NeZero.pos n)) ha, add_comm]

 
theorem scaled_opinion_eq [MeasurableSingletonClass E] :
    ENNReal.ofReal (n + a) • (HarmonicRule.polyaRule Q₀ ha).opinion n x =
      ENNReal.ofReal n • empiricalLaw x + ENNReal.ofReal a • Q₀ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h : 0 < n + a := add_pos hn ha
  have h1 : (n + a) * (a / (a + n)) = a := by field_simp; ring
  have h2 : (n + a) * (a + n)⁻¹ = (1 : ℝ) := by rw [add_comm a]; exact mul_inv_cancel₀ h.ne'
  rw [HarmonicRule.polyaRule_opinion, smul_add, smul_smul, ← ENNReal.ofReal_mul h.le, h1,
    empiricalLaw, weightedAtoms, Finset.smul_sum, Finset.smul_sum, add_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul h.le, ← ENNReal.ofReal_mul hn.le, h2,
    nat_mul_inv_self]

variable [StandardBorelSpace E] [Nonempty E]

 
theorem map_combine_loCoupling [TopologicalSpace E] [PolishSpace E] [BorelSpace E] :
    (loCoupling Q₀ ha x).map (fun t => combine t.1 t.2.1 t.2.2) =
      (HarmonicRule.polyaRule Q₀ ha).occupationPosterior n x := by
  rw [HarmonicRule.occupationPosterior_polyaRule, loCoupling,
    stickLaw_add _ ha _ _ _ (scaled_opinion_eq Q₀ ha x)]
  exact stickLaw_congr (add_comm _ _) rfl

section Features

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {C : ℝ}



theorem quadraticTransportSq_baseline_le (hΦ : StronglyMeasurable Φ) (hC : ∀ x, ‖Φ x‖ ≤ C) :
    quadraticTransportSq
        (((HarmonicRule.polyaRule Q₀ ha).occupationPosterior n x).map
          fun m : ProbabilityMeasure E => ∫ y, Φ y ∂(m : Measure E))
        ((stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).map
          fun m : ProbabilityMeasure E => ∫ y, Φ y ∂(m : Measure E)) ≤
      ENNReal.ofReal (4 * C ^ 2 * (a / (a + n))) := by
  set F : ProbabilityMeasure E → H := fun m => ∫ y, Φ y ∂(m : Measure E) with hF
  have hFm : Measurable F := (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hFC (m : ProbabilityMeasure E) : ‖F m‖ ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := (m : Measure E)) (ae_of_all _ hC)
    rwa [probReal_univ, mul_one] at h
  have hc : Measurable fun t : ℝ × ProbabilityMeasure E × ProbabilityMeasure E =>
      combine t.1 t.2.1 t.2.2 :=
    measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd
  have h1 : MemLp (fun t => F (combine t.1 t.2.1 t.2.2)) 2 (loCoupling Q₀ ha x) :=
    MemLp.of_bound (hFm.comp hc).aestronglyMeasurable C (ae_of_all _ fun t => hFC _)
  have h2 : MemLp (fun t => F t.2.1) 2 (loCoupling Q₀ ha x) :=
    MemLp.of_bound (hFm.comp measurable_snd.fst).aestronglyMeasurable C (ae_of_all _ fun t => hFC _)
  have h3 := quadraticTransportSq_upper h1 h2
  have h4 : (loCoupling Q₀ ha x).map (fun t => F (combine t.1 t.2.1 t.2.2)) =
      ((HarmonicRule.polyaRule Q₀ ha).occupationPosterior n x).map F := by
    rw [← map_combine_loCoupling Q₀ ha x, Measure.map_map hFm hc]
    rfl
  have h5 : (loCoupling Q₀ ha x).map (fun t => F t.2.1) =
      (stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).map F := by
    rw [← map_fst_loCoupling Q₀ ha x, Measure.map_map hFm measurable_snd.fst]
    rfl
  rw [h4, h5] at h3
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hopen := ae_open_loCoupling Q₀ ha x
  have h6 : Integrable (fun t => 4 * C ^ 2 * (1 - t.1)) (loCoupling Q₀ ha x) := by
    refine Integrable.of_bound (by fun_prop) (4 * C ^ 2) ?_
    filter_upwards [hopen] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ht.2.le))]
    exact mul_le_of_le_one_right (by positivity) (by linarith [ht.1])
  rw [← integral_one_sub_loCoupling Q₀ ha x, ← integral_const_mul]
  refine integral_mono_ae ((h1.sub h2).integrable_norm_pow two_ne_zero) h6 ?_
  filter_upwards [hopen] with t ht
  have h7 := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_combine_sub_le ht hΦ hC t.2.1 t.2.2) 2
  have h8 : (1 - t.1) ^ 2 ≤ 1 - t.1 := by nlinarith [ht.1, ht.2]
  refine h7.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg C)]

 
theorem tendsto_baseline_bootstrap (hΦ : StronglyMeasurable Φ) (hC : ∀ x, ‖Φ x‖ ≤ C) {b : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (h0 : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k => quadraticTransportSq
      (((HarmonicRule.polyaRule Q₀ (hb k)).occupationPosterior n x).map
        fun m : ProbabilityMeasure E => ∫ y, Φ y ∂(m : Measure E))
      ((stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x)).map
        fun m : ProbabilityMeasure E => ∫ y, Φ y ∂(m : Measure E))) atTop (𝓝 0) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : Tendsto (fun k => 4 * C ^ 2 * (b k / (b k + n))) atTop (𝓝 0) := by
    have h2 := (h0.div (h0.add_const (n : ℝ)) (by rwa [zero_add])).const_mul (4 * C ^ 2)
    rwa [zero_div, mul_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun k => quadraticTransportSq_baseline_le Q₀ (hb k) x hΦ hC

end Features

end CovarianceLoss.GaussianInterval
