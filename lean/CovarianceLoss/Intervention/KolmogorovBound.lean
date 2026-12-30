import CovarianceLoss.GaussianInterval.NormalTail
import CovarianceLoss.SpectralCollapse.AntiConcentration
import CovarianceLoss.TransportDef












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Normal

 
theorem abs_mul_stdPDF_le_one (x : ℝ) : |x| * stdPDF x ≤ 1 := by
  rw [stdPDF_eq]
  have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    linarith [Real.pi_gt_three]
  have h2 : |x| ≤ Real.exp (x ^ 2 / 2) := by
    have h3 := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h3 : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h2
  calc |x| * ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      = (√(2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ 1 * 1 := mul_le_mul h1 h3 (by positivity) zero_le_one
    _ = 1 := one_mul 1

 
theorem one_sub_stdCDF_le {y : ℝ} (hy : 0 < y) : 1 - stdCDF y ≤ 1 / y ^ 2 := by
  refine (one_sub_stdCDF_lt hy).le.trans ?_
  have h := abs_mul_stdPDF_le_one y
  rw [abs_of_pos hy] at h
  rw [div_le_div_iff₀ hy (by positivity), one_mul]
  nlinarith

 
theorem abs_stdCDF_mul_sub_le_sub_one {r : ℝ} (hr : 1 ≤ r) (z : ℝ) :
    |stdCDF (r * z) - stdCDF z| ≤ r - 1 := by
  have key {z : ℝ} (hz : 0 ≤ z) : |stdCDF (r * z) - stdCDF z| ≤ r - 1 := by
    have hle : z ≤ r * z := le_mul_of_one_le_left hz hr
    rw [abs_of_nonneg (sub_nonneg.2 (strictMono_stdCDF.monotone hle))]
    rcases hle.eq_or_lt with h | h
    · rw [← h, sub_self]
      linarith
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope stdCDF stdPDF h
      continuous_stdCDF.continuousOn fun x _ => hasDerivAt_stdCDF x
    rw [eq_div_iff (sub_pos.2 h).ne'] at hc'
    have h1 := abs_mul_stdPDF_le_one c
    rw [abs_of_pos (hz.trans_lt hc.1)] at h1
    have h2 : z * stdPDF c ≤ 1 :=
      (mul_le_mul_of_nonneg_right hc.1.le (stdPDF_pos c).le).trans h1
    rw [← hc']
    calc stdPDF c * (r * z - z) = (r - 1) * (z * stdPDF c) := by ring
      _ ≤ (r - 1) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = r - 1 := mul_one _
  rcases le_total 0 z with hz | hz
  · exact key hz
  · have h := key (neg_nonneg.2 hz)
    rw [mul_neg, stdCDF_neg, stdCDF_neg, abs_sub_comm] at h
    convert h using 2
    ring



theorem abs_stdCDF_mul_sub_mul_le {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h2 : 0 < τ₂) (w : ℝ) :
    |stdCDF (τ₁ * w) - stdCDF (τ₂ * w)| ≤ |τ₁ ^ 2 - τ₂ ^ 2| / min (τ₁ ^ 2) (τ₂ ^ 2) := by
  have key {τ₁ τ₂ : ℝ} (h2 : 0 < τ₂) (h : τ₂ ≤ τ₁) :
      |stdCDF (τ₁ * w) - stdCDF (τ₂ * w)| ≤ |τ₁ ^ 2 - τ₂ ^ 2| / min (τ₁ ^ 2) (τ₂ ^ 2) := by
    have hs : τ₂ ^ 2 ≤ τ₁ ^ 2 := pow_le_pow_left₀ h2.le h 2
    have hr : 1 ≤ τ₁ / τ₂ := (one_le_div h2).2 h
    have h3 := abs_stdCDF_mul_sub_le_sub_one hr (τ₂ * w)
    rw [← mul_assoc, div_mul_cancel₀ _ h2.ne'] at h3
    refine h3.trans ?_
    rw [min_eq_right hs, abs_of_nonneg (sub_nonneg.2 hs), sub_div, div_self (by positivity),
      ← div_pow]
    nlinarith
  rcases le_total τ₂ τ₁ with h | h
  · exact key h2 h
  · rw [abs_sub_comm, abs_sub_comm (τ₁ ^ 2), min_comm]
    exact key h1 h

end Normal

 
def KolmogorovBound (ν : Measure ℝ) (G : ℝ → ℝ) (δ : ℝ) : Prop := ∀ x, |ν.real (Iic x) - G x| ≤ δ

namespace KolmogorovBound

variable {ν : Measure ℝ} {G G' : ℝ → ℝ} {δ δ' : ℝ}

theorem mono (h : KolmogorovBound ν G δ) (hδ : δ ≤ δ') : KolmogorovBound ν G δ' :=
  fun x => (h x).trans hδ

theorem nonneg (h : KolmogorovBound ν G δ) : 0 ≤ δ := (abs_nonneg _).trans (h 0)

 
theorem trans (h : KolmogorovBound ν G δ) (h' : ∀ x, |G x - G' x| ≤ δ') :
    KolmogorovBound ν G' (δ + δ') :=
  fun x => (abs_sub_le _ (G x) _).trans (add_le_add (h x) (h' x))

 
theorem abs_real_Iio_sub_le [IsFiniteMeasure ν] (h : KolmogorovBound ν G δ) (hG : Continuous G)
    (x : ℝ) : |ν.real (Iio x) - G x| ≤ δ := by
  rw [abs_le]
  constructor
  · have h1 : Tendsto (fun y => G y - δ) (𝓝[<] x) (𝓝 (G x - δ)) :=
      ((hG.tendsto x).sub_const δ).mono_left inf_le_left
    have h2 : G x - δ ≤ ν.real (Iio x) := by
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h3 := (abs_le.1 (h y)).1
      have h4 : ν.real (Iic y) ≤ ν.real (Iio x) :=
        measureReal_mono (Iic_subset_Iio.2 hy)
      linarith
    linarith
  · have h1 := (abs_le.1 (h x)).2
    have h2 : ν.real (Iio x) ≤ ν.real (Iic x) := measureReal_mono Iio_subset_Iic_self
    linarith

end KolmogorovBound

section Transfer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V W : Ω → ℝ} {e t : ℝ}

 
theorem real_le_add_of_sq (hV : Measurable V) (hW : Measurable W) (he : 0 ≤ e)
    (h : ∫⁻ ω, edist (V ω) (W ω) ^ 2 ∂μ ≤ ENNReal.ofReal e) (ht : 0 < t) (x : ℝ) :
    μ.real {ω | V ω ≤ x} ≤ μ.real {ω | W ω ≤ x + t} + e / t ^ 2 := by
  have ht2 : ENNReal.ofReal (t ^ 2) ≠ 0 := by simp [ht.ne']
  have hsub : {ω | V ω ≤ x} ⊆
      {ω | W ω ≤ x + t} ∪ {ω | ENNReal.ofReal (t ^ 2) ≤ edist (V ω) (W ω) ^ 2} := by
    intro ω hω
    by_cases h1 : W ω ≤ x + t
    · exact Or.inl h1
    · refine Or.inr ?_
      have h2 : t ≤ dist (V ω) (W ω) := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (by linarith [show V ω ≤ x from hω] : t ≤ W ω - V ω).trans (le_abs_self _)
      rw [mem_ofPred_eq, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le h2 2)
  have hm : Measurable fun ω => edist (V ω) (W ω) ^ 2 := (hV.edist hW).pow_const 2
  have h3 : μ.real {ω | ENNReal.ofReal (t ^ 2) ≤ edist (V ω) (W ω) ^ 2} ≤ e / t ^ 2 := by
    have h4 := (meas_ge_le_lintegral_div hm.aemeasurable ht2 ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right h _)
    rw [← ENNReal.ofReal_div_of_pos (by positivity)] at h4
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h3))



theorem KolmogorovBound.of_sq (hV : Measurable V) (hW : Measurable W) (he : 0 ≤ e)
    (h : ∫⁻ ω, edist (V ω) (W ω) ^ 2 ∂μ ≤ ENNReal.ofReal e) {G : ℝ → ℝ} {M δ : ℝ}
    (hG : ∀ x y, x ≤ y → G y - G x ≤ M * (y - x)) (hW' : KolmogorovBound (μ.map W) G δ)
    (ht : 0 < t) : KolmogorovBound (μ.map V) G (δ + M * t + e / t ^ 2) := by
  intro x
  have hmap {Z : Ω → ℝ} (hZ : Measurable Z) (y : ℝ) :
      (μ.map Z).real (Iic y) = μ.real {ω | Z ω ≤ y} := map_measureReal_apply hZ measurableSet_Iic
  have h' : ∫⁻ ω, edist (W ω) (V ω) ^ 2 ∂μ ≤ ENNReal.ofReal e := by
    simpa only [edist_comm] using h
  have h1 := real_le_add_of_sq hV hW he h ht x
  have h2 := real_le_add_of_sq hW hV he h' ht (x - t)
  rw [sub_add_cancel] at h2
  have h3 := abs_le.1 (hW' (x + t))
  have h4 := abs_le.1 (hW' (x - t))
  have h5 := hG x (x + t) (by linarith)
  have h6 := hG (x - t) x (by linarith)
  rw [hmap hW] at h3 h4
  rw [hmap hV, abs_le]
  constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]

 
theorem KolmogorovBound.of_transport {P Q : Measure ℝ} (he : 0 ≤ e)
    (h : quadraticTransportSq P Q ≤ ENNReal.ofReal e) {G : ℝ → ℝ} {M δ : ℝ}
    (hG : ∀ x y, x ≤ y → G y - G x ≤ M * (y - x)) (hQ : KolmogorovBound Q G δ) (ht : 0 < t) :
    KolmogorovBound P G (δ + M * t + e / t ^ 2) := by
  intro x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : quadraticTransportSq P Q < ENNReal.ofReal (e + ε * t ^ 2) := by
    refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    linarith [mul_pos hε (pow_pos ht 2)]
  simp only [quadraticTransportSq, iInf_lt_iff] at h1
  obtain ⟨π, hπ, h2, h3, h4⟩ := h1
  subst h2 h3
  have h5 := KolmogorovBound.of_sq (μ := π) measurable_fst measurable_snd (by positivity) h4.le hG
    hQ ht x
  refine h5.trans (le_of_eq ?_)
  rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
  ring




theorem KolmogorovBound.of_uniform_limit {T : Ω → ℝ} {S : ℕ → Ω → ℝ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hT : Measurable T) (hS : ∀ k, Measurable (S k)) (hST : ∀ k ω, |S k ω - T ω| ≤ ε k)
    {Gs : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hb : ∀ᶠ k in atTop, KolmogorovBound (μ.map (S k)) (Gs k) (δ k))
    (hG : ∀ x, Tendsto (fun k => Gs k (x + ε k)) atTop (𝓝 (G x)))
    (hG' : ∀ x, Tendsto (fun k => Gs k (x - ε k)) atTop (𝓝 (G x)))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) : KolmogorovBound (μ.map T) G δ₀ := by
  intro x
  have hmap {Z : Ω → ℝ} (hZ : Measurable Z) (y : ℝ) :
      (μ.map Z).real (Iic y) = μ.real {ω | Z ω ≤ y} := map_measureReal_apply hZ measurableSet_Iic
  rw [hmap hT, abs_le]
  constructor
  · have h1 : Tendsto (fun k => Gs k (x - ε k) - δ k) atTop (𝓝 (G x - δ₀)) := (hG' x).sub hδ
    have h2 : G x - δ₀ ≤ μ.real {ω | T ω ≤ x} := by
      refine le_of_tendsto h1 ?_
      filter_upwards [hb] with k hk
      have h3 := (abs_le.1 (hk (x - ε k))).1
      rw [hmap (hS k)] at h3
      have h4 : μ.real {ω | S k ω ≤ x - ε k} ≤ μ.real {ω | T ω ≤ x} :=
        measureReal_mono fun ω hω => by
          have h5 := (abs_le.1 (hST k ω)).1
          have h6 : S k ω ≤ x - ε k := hω
          exact (by linarith : T ω ≤ x)
      linarith
    linarith
  · have h1 : Tendsto (fun k => Gs k (x + ε k) + δ k) atTop (𝓝 (G x + δ₀)) := (hG x).add hδ
    have h2 : μ.real {ω | T ω ≤ x} ≤ G x + δ₀ := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [hb] with k hk
      have h3 := (abs_le.1 (hk (x + ε k))).2
      rw [hmap (hS k)] at h3
      have h4 : μ.real {ω | T ω ≤ x} ≤ μ.real {ω | S k ω ≤ x + ε k} :=
        measureReal_mono fun ω hω => by
          have h5 := (abs_le.1 (hST k ω)).2
          have h6 : T ω ≤ x := hω
          exact (by linarith : S k ω ≤ x + ε k)
      linarith
    linarith

end Transfer

end CovarianceLoss.Intervention
