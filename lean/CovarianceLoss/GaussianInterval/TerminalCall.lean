import CovarianceLoss.GaussianInterval.CallHarmonic
import CovarianceLoss.GaussianInterval.CallWidth
import CovarianceLoss.GaussianInterval.HarmonicRule











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

section Path

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ} {Θ : Ω → ℝ}

 
theorem HarmonicPath.neg (h : HarmonicPath μ ℱ X Y D s B c w) :
    HarmonicPath μ ℱ (fun k ω => -X k ω) Y D s B (-c) w where
  mean_start := h.mean_start.mono fun ω hω => by rw [hω]
  square_start := h.square_start
  mean_adapted k := (h.mean_adapted k).neg
  square_adapted := h.square_adapted
  mean_bound k := (h.mean_bound k).mono fun ω hω => by rwa [abs_neg]
  square_nonneg := h.square_nonneg
  square_bound := h.square_bound
  loss_nonneg := h.loss_nonneg
  mean_step k := (h.mean_step k).mono fun ω hω => by rwa [neg_sub_neg, abs_sub_comm]
  square_step := h.square_step
  mean_centred k := by
    have h1 : (fun ω => -X (k + 1) ω - -X k ω) = -fun ω => X (k + 1) ω - X k ω := by
      funext ω
      simp only [Pi.neg_apply]
      ring
    rw [h1]
    refine (condExp_neg _ _).trans ?_
    filter_upwards [h.mean_centred k] with ω hω
    rw [Pi.neg_apply, hω, Pi.zero_apply, neg_zero]
  square_centred := h.square_centred
  variance k := by
    have h1 : (fun ω => (-X (k + 1) ω - -X k ω) ^ 2) = fun ω => (X (k + 1) ω - X k ω) ^ 2 := by
      funext ω
      ring
    rw [h1]
    simpa only [neg_sq] using h.variance k




structure TerminalCallBounds (ν : Measure ℝ) (s B V : ℝ) (n : ℕ) : Prop where
  call_le : ∀ {q τ : ℝ}, 0 < q → 0 ≤ τ → ∀ x : ℝ,
    ∫ y, callHeat q (√n * (y - ∫ z, z ∂ν) - x) ∂ν ≤
      callHeat (q + τ) (-x) + HarmonicPath.callError B s q τ (max (V - τ) 0)
  put_le : ∀ {q τ : ℝ}, 0 < q → 0 ≤ τ → ∀ x : ℝ,
    ∫ y, callHeat q (-(√n * (y - ∫ z, z ∂ν)) - x) ∂ν ≤
      callHeat (q + τ) (-x) + HarmonicPath.callError B s q τ (max (V - τ) 0)
  shortfall_le : ∀ {q τ : ℝ}, 0 < q → 0 ≤ τ → ∀ (x : ℝ) {A δ : ℝ}, 0 < A → 0 < δ →
    τ * (n * (s + 1)⁻¹) - ∫ y, (√n * (y - ∫ z, z ∂ν)) ^ 2 ∂ν ≤
      2 * (√(q + τ) / stdPDF (A / √δ)) * (callHeat (q + τ) (-x) -
        ∫ y, callHeat q (√n * (y - ∫ z, z ∂ν) - x) ∂ν +
          HarmonicPath.callError B s q τ (max (V - τ) 0)) +
            (8 * B ^ 2 + 2 * x ^ 2) / A ^ 2 * τ + (δ + τ / s)

variable [IsProbabilityMeasure μ]

 
theorem HarmonicPath.terminalCallBounds (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) :
    TerminalCallBounds (μ.map Θ) s B (w - c ^ 2) n := by
  have hm : AEMeasurable Θ μ := (h.memLp_terminal hΘ 1).aestronglyMeasurable.aemeasurable
  have hc : ∫ z, z ∂(μ.map Θ) = c := by
    rw [integral_map hm (by fun_prop)]
    exact h.integral_terminal hΘ
  have hcont : ∀ {q : ℝ}, 0 < q → ∀ x : ℝ,
      Continuous fun y : ℝ => callHeat q (√n * (y - c) - x) := fun hq x =>
    (continuous_callHeat hq).comp (by fun_prop)
  have hcont' : ∀ {q : ℝ}, 0 < q → ∀ x : ℝ,
      Continuous fun y : ℝ => callHeat q (-(√n * (y - c)) - x) := fun hq x =>
    (continuous_callHeat hq).comp (by fun_prop)
  refine ⟨fun hq hτ x => ?_, fun hq hτ x => ?_, fun hq hτ x A δ hA hδ => ?_⟩
  · rw [hc, integral_map hm (hcont hq x).aestronglyMeasurable]
    exact h.integral_callHeat_terminal_le hs hΘ hn hq hτ x
  · rw [hc, integral_map hm (hcont' hq x).aestronglyMeasurable]
    have h1 := h.neg.integral_callHeat_terminal_le (Θ := fun ω => -Θ ω) hs
      (hΘ.mono fun ω hω => hω.neg) hn hq hτ x
    rw [neg_sq] at h1
    refine (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))).trans h1
    congr 1
    ring
  · rw [hc, integral_map hm (hcont hq x).aestronglyMeasurable, integral_map hm (by fun_prop)]
    exact h.variance_shortfall_le hs hΘ hn hq hτ x hA hδ

end Path

section Rule

universe u

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {f : E → ℝ} {B : ℝ}

 
theorem HarmonicSteps.terminalCallBounds {q : (k : ℕ) → Kernel (History H E k) E}
    [∀ k, IsMarkovKernel (q k)] {r : (k : ℕ) → Kernel (History H E k × E) E}
    [∀ k, IsMarkovKernel (r k)] {s : ℝ} (hq : HarmonicSteps q r s) (hs : 0 < s) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (h : H) {n : ℕ} (hn : (n : ℝ) ≤ s) :
    TerminalCallBounds ((continuation q h).map (pathTerminal q f h)) s B Var[f; q 0 (start h)]
      n := by
  have h2 := (hq.harmonicPath hs.le hf hB h).terminalCallBounds hs
    (hq.ae_tendsto_pathTerminal hs.le hf hB h) hn
  have h3 : Var[f; q 0 (start h)] =
      ∫ y, f y ^ 2 ∂(q 0 (start h)) - (∫ y, f y ∂(q 0 (start h))) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    simp only [Pi.pow_apply]
  rw [h3]
  exact h2

 
theorem HarmonicRule.terminalCallBounds {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    TerminalCallBounds (R.terminalLaw f n x) (a + n) B Var[f; R.opinion n x] n := by
  have h1 := (R.harmonicSteps n).terminalCallBounds (by positivity) hf hB x (n := n) (by linarith)
  rwa [← R.terminalLaw_apply hf, R.future_zero] at h1

end Rule

section Standardized

 
theorem callHeat_scale {σ : ℝ} (hσ : 0 < σ) (w y : ℝ) :
    callHeat (σ ^ 2 * w) (σ * y) = σ * callHeat w y := by
  rw [callHeat, callHeat, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le,
    mul_div_mul_left _ _ hσ.ne']
  ring

 
theorem callHeat_add_scale_le {q v : ℝ} (hq : 0 < q) (hv : 0 < v) (z : ℝ) :
    callHeat (q + v) (-(√v * z)) ≤ √v * callHeat 1 (-z) + q / √v := by
  have h1 := (callHeat_add_mem hv hq.le (-(√v * z))).2
  have h2 := callHeat_scale (Real.sqrt_pos.2 hv) 1 (-z)
  rw [Real.sq_sqrt hv.le, mul_one, mul_neg] at h2
  rwa [h2, add_comm v q] at h1

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem callMass_rescale_le (hi : Integrable (fun y : ℝ => y) ν) (n : ℕ) (m : ℝ) {q v : ℝ}
    (hq : 0 < q) (hv : 0 < v) (z : ℝ) :
    callMass (ν.map fun y => √n / √v * (y - m)) z ≤
      ENNReal.ofReal ((√v)⁻¹ * ∫ y, callHeat q (√n * (y - m) - √v * z) ∂ν) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 : Integrable (fun y : ℝ => callHeat q (√n * (y - m) - √v * z)) ν :=
    integrable_callHeat ((hi.sub (integrable_const m)).const_mul √n) hq _
  rw [callMass, lintegral_map (by fun_prop) (by fun_prop), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)
      (ae_of_all _ fun y => mul_nonneg (inv_pos.2 hs).le (callHeat_nonneg hq _))]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  have h2 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
    (max_le_callHeat hq (√n * (y - m) - √v * z))) (inv_pos.2 hs).le
  refine le_trans (le_of_eq ?_) h2
  field_simp

theorem putMass_rescale_le (hi : Integrable (fun y : ℝ => y) ν) (n : ℕ) (m : ℝ) {q v : ℝ}
    (hq : 0 < q) (hv : 0 < v) (z : ℝ) :
    putMass (ν.map fun y => √n / √v * (y - m)) z ≤
      ENNReal.ofReal ((√v)⁻¹ * ∫ y, callHeat q (-(√n * (y - m)) - √v * z) ∂ν) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 : Integrable (fun y : ℝ => callHeat q (-(√n * (y - m)) - √v * z)) ν :=
    integrable_callHeat ((hi.sub (integrable_const m)).const_mul √n).neg hq _
  rw [putMass, lintegral_map (by fun_prop) (by fun_prop), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)
      (ae_of_all _ fun y => mul_nonneg (inv_pos.2 hs).le (callHeat_nonneg hq _))]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  have h2 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
    (max_le_callHeat hq (-(√n * (y - m)) - √v * z))) (inv_pos.2 hs).le
  refine le_trans (le_of_eq ?_) h2
  field_simp

variable {s B V : ℝ} {n : ℕ}

private theorem ofReal_scaled_le {v q z e I : ℝ} (hv : 0 < v) (hq : 0 < q)
    (h : I ≤ callHeat (q + v) (-(√v * z)) + e) :
    ENNReal.ofReal ((√v)⁻¹ * I) ≤
      callMass (gaussianReal 0 1) z + ENNReal.ofReal ((√v)⁻¹ * (q / √v + e)) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  rw [callMass_gaussianReal]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have h1 := callHeat_add_scale_le hq hv z
  calc (√v)⁻¹ * I ≤ (√v)⁻¹ * (√v * callHeat 1 (-z) + (q / √v + e)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hs).le
    _ = callHeat 1 (-z) + (√v)⁻¹ * (q / √v + e) := by
        rw [mul_add, inv_mul_cancel_left₀ hs.ne']



theorem TerminalCallBounds.callMass_le (h : TerminalCallBounds ν s B V n)
    (hi : Integrable (fun y : ℝ => y) ν) {q v : ℝ} (hq : 0 < q) (hv : 0 < v) (z : ℝ) :
    callMass (ν.map fun y => √n / √v * (y - ∫ z, z ∂ν)) z ≤ callMass (gaussianReal 0 1) z +
      ENNReal.ofReal ((√v)⁻¹ * (q / √v + HarmonicPath.callError B s q v (max (V - v) 0))) :=
  (callMass_rescale_le hi n _ hq hv z).trans (ofReal_scaled_le hv hq (h.call_le hq hv.le (√v * z)))



theorem TerminalCallBounds.putMass_le (h : TerminalCallBounds ν s B V n)
    (hi : Integrable (fun y : ℝ => y) ν) {q v : ℝ} (hq : 0 < q) (hv : 0 < v) (z : ℝ) :
    putMass (ν.map fun y => √n / √v * (y - ∫ z, z ∂ν)) z ≤ callMass (gaussianReal 0 1) z +
      ENNReal.ofReal ((√v)⁻¹ * (q / √v + HarmonicPath.callError B s q v (max (V - v) 0))) :=
  (putMass_rescale_le hi n _ hq hv z).trans (ofReal_scaled_le hv hq (h.put_le hq hv.le (√v * z)))



theorem TerminalCallBounds.variance_shortfall_le (h : TerminalCallBounds ν s B V n)
    (hi : Integrable (fun y : ℝ => y) ν) {q v : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hv : 0 < v) (z : ℝ)
    {A δ d : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hd : callMass (gaussianReal 0 1) z ≤
      callMass (ν.map fun y => √n / √v * (y - ∫ z, z ∂ν)) z + ENNReal.ofReal d) (hd0 : 0 ≤ d) :
    v * (n * (s + 1)⁻¹) - ∫ y, (√n * (y - ∫ z, z ∂ν)) ^ 2 ∂ν ≤
      2 * (√(1 + v) / stdPDF (A / √δ)) *
        (√v * d + q / √v + HarmonicPath.callError B s q v (max (V - v) 0)) +
          (8 * B ^ 2 + 2 * (√v * z) ^ 2) / A ^ 2 * v + (δ + v / s) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 := h.shortfall_le hq hv.le (√v * z) hA hδ
  have h2 := h.call_le hq hv.le (√v * z)
  have h3 := callHeat_add_scale_le hq hv z
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, callHeat q (√n * (y - ∫ z, z ∂ν) - √v * z) ∂ν := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = HarmonicPath.callError B s q v (max (V - v) 0) := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact integral_nonneg fun y => callHeat_nonneg hq _
  rw [← hI, ← he] at h1 h2
  rw [← he]
  have h4 : √v * callHeat 1 (-z) ≤ I + √v * d := by
    have h5 := hd.trans (add_le_add (callMass_rescale_le hi n _ hq hv z) le_rfl)
    rw [← hI, callMass_gaussianReal, ← ENNReal.ofReal_add (by positivity) hd0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hs.le
    rwa [mul_add, mul_inv_cancel_left₀ hs.ne'] at h6
  have hφ : 0 < stdPDF (A / √δ) := stdPDF_pos _
  have h7 : √(q + v) / stdPDF (A / √δ) ≤ √(1 + v) / stdPDF (A / √δ) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hφ.le
  have h8 : 0 ≤ callHeat (q + v) (-(√v * z)) - I + e := by linarith
  have h9 := mul_le_mul (mul_le_mul_of_nonneg_left h7 zero_le_two)
    (by linarith : callHeat (q + v) (-(√v * z)) - I + e ≤ √v * d + q / √v + e) h8 (by positivity)
  linarith

end Standardized

end CovarianceLoss.GaussianInterval
