import CovarianceLoss.Intervention.BlockBerryEsseen
import CovarianceLoss.Intervention.EmpiricalVariance
import CovarianceLoss.Intervention.FiniteSampleCoverage














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u v

section Quantile

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ σ r c p : ℝ}





theorem KolmogorovBound.quantile_bracket
    (h : KolmogorovBound ν (fun t => stdCDF (r * (t - c) / σ)) δ) (hσ : 0 < σ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (0 < p - δ → σ * normalQuantile (p - δ) ≤ r * (lawQuantile ν p - c)) ∧
      (p + δ < 1 → r * (lawQuantile ν p - c) ≤ σ * normalQuantile (p + δ)) := by
  have hδ := h.nonneg
  constructor
  · intro h0
    have h1 := (lawQuantile_le_iff ν hp0 hp1).1 le_rfl
    have h2 := (abs_le.1 (h (lawQuantile ν p))).2
    have h3 : stdCDF (normalQuantile (p - δ)) ≤ stdCDF (r * (lawQuantile ν p - c) / σ) := by
      rw [stdCDF_normalQuantile h0 (by linarith)]
      linarith
    have h4 := strictMono_stdCDF.le_iff_le.1 h3
    rwa [le_div_iff₀ hσ, mul_comm] at h4
  · intro h0
    have hG : Continuous fun t : ℝ => stdCDF (r * (t - c) / σ) :=
      continuous_stdCDF.comp (by fun_prop)
    have h1 : stdCDF (r * (lawQuantile ν p - c) / σ) ≤ p + δ := by
      have h2 : Tendsto (fun t : ℝ => stdCDF (r * (t - c) / σ)) (𝓝[<] (lawQuantile ν p))
          (𝓝 (stdCDF (r * (lawQuantile ν p - c) / σ))) :=
        (hG.tendsto _).mono_left inf_le_left
      refine le_of_tendsto h2 ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      have h3 : ¬ lawQuantile ν p ≤ b := not_le.2 hb
      rw [lawQuantile_le_iff ν hp0 hp1, not_le] at h3
      linarith [(abs_le.1 (h b)).1]
    rw [← stdCDF_normalQuantile (by linarith : 0 < p + δ) h0] at h1
    have h4 := strictMono_stdCDF.le_iff_le.1 h1
    rwa [div_le_iff₀ hσ, mul_comm (normalQuantile _)] at h4

end Quantile

section OneRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {f : E → ℝ} {B v K d β : ℝ}



theorem kolmogorovBound_terminalLaw_blocks (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) (hv : 0 < Var[f; R.opinion n x])
    {e t : ℝ} (he : R.featureLoss f n x ≤ e) (he0 : 0 ≤ e) (ht : 0 < t) :
    KolmogorovBound (R.terminalLaw f n x)
      (fun c => stdCDF (√n * (c - ∫ y, f y ∂(R.opinion n x)) / √Var[f; R.opinion n x]))
      ((30 * √(15 + 48 * B ^ 2 / Var[f; R.opinion n x]) + 2 * max a 1) / √n +
        (√Var[f; R.opinion n x])⁻¹ * t + e / t ^ 2) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine KolmogorovBound.of_map_affine hs (∫ y, f y ∂(R.opinion n x))
    (G := fun x' => stdCDF (x' / √Var[f; R.opinion n x])) ?_
  exact KolmogorovBound.of_transport he0
    ((quadraticTransportSq_terminalLaw_le R ha hf hB n x).trans (ENNReal.ofReal_le_ofReal he))
    (fun _ _ h => stdCDF_div_sub_le (Real.sqrt_pos.2 hv) h)
    (kolmogorovBound_stickLaw_blocks ha hn (R.opinion n x) hf hB hv) ht

variable (P : Measure E)





theorem kolmogorovBound_terminalLaw_of_good (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hv : 0 < v) (hvP : v ≤ Var[f; P]) {n : ℕ} (hn : 0 < n) (hK : 0 ≤ K)
    (hd : 0 < d) (hdv : K * d ≤ v / 2) (hβ : 0 ≤ β) (hnd : (√(n : ℝ))⁻¹ ≤ d) (x : Fin n → E)
    (hx : |Var[f; R.opinion n x] - Var[f; P]| ≤ K * d)
    (hΩ : R.featureLoss f n x ≤ 8 * B ^ 2 * β ^ 3) :
    KolmogorovBound (R.terminalLaw f n x)
      (fun c => stdCDF (√n * (c - ∫ y, f y ∂(R.opinion n x)) / √Var[f; P]))
      ((30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1 + √(2 / v) + 8 * B ^ 2 + 2 / v * K) *
        (d + β)) := by
  have hq : v / 2 ≤ Var[f; R.opinion n x] := by linarith [(abs_le.1 hx).1]
  have hq0 : 0 < Var[f; R.opinion n x] := by linarith
  have hvP0 : 0 < Var[f; P] := hv.trans_le hvP
  have hdβ : 0 < d + β := by positivity
  have h1 := kolmogorovBound_terminalLaw_blocks ha hf hB hn x hq0 hΩ (by positivity) hdβ
  have h2 : (√Var[f; R.opinion n x])⁻¹ ≤ √(2 / v) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hq
  refine (h1.trans (δ' := 2 / v * K * d) fun c => ?_).mono ?_
  · refine (abs_stdCDF_div_sqrt_sub_div_sqrt_le hq0 hvP0 _).trans ?_
    have h3 : v / 2 ≤ min Var[f; R.opinion n x] Var[f; P] := le_min hq (by linarith)
    refine (div_le_div₀ (by positivity) hx (by positivity) h3).trans (le_of_eq ?_)
    field_simp
  · have h3 : (30 * √(15 + 48 * B ^ 2 / Var[f; R.opinion n x]) + 2 * max a 1) / √n ≤
        (30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1) * d := by
      rw [div_eq_mul_inv]
      refine mul_le_mul ?_ hnd (by positivity) (by positivity)
      have h4 : 48 * B ^ 2 / Var[f; R.opinion n x] ≤ 96 * B ^ 2 / v := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hq).trans (le_of_eq ?_)
        rw [div_div_eq_mul_div]
        ring
      have h5 := Real.sqrt_le_sqrt (add_le_add (le_refl (15 : ℝ)) h4)
      linarith
    have h4 : 8 * B ^ 2 * β ^ 3 / (d + β) ^ 2 ≤ 8 * B ^ 2 * β := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : β ^ 2 ≤ (d + β) ^ 2 := pow_le_pow_left₀ hβ (by linarith) 2
      calc 8 * B ^ 2 * β ^ 3 = 8 * B ^ 2 * β * β ^ 2 := by ring
        _ ≤ 8 * B ^ 2 * β * (d + β) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h2 hdβ.le
    have h6 : 0 ≤ (30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1) * β := by positivity
    have h7 : 0 ≤ 8 * B ^ 2 * d := by positivity
    have h8 : 0 ≤ 2 / v * K * β := by positivity
    nlinarith

variable (M : Mixture R) {m : ℕ → ℝ} [IsProbabilityMeasure P]

 
noncomputable def goodEventConstant (a B : ℝ) : ℝ := 6 * B ^ 2 * max a 1 + 1

 
noncomputable def blockCoverageConstant (a B v K : ℝ) : ℝ :=
  2 * ((60 * B + 1) / √v + K) + 2 * (30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1 + √(2 / v) +
    8 * B ^ 2 + 2 / v * goodEventConstant a B) + 10 * B ^ 4 + 1 + 2 / v * goodEventConstant a B




theorem abs_coverage_sub_le_blocks (ha : 0 < a) (hm : M.WithinBudget m) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hv : 0 < v) (hvP : v ≤ Var[f; P]) {n : ℕ} (hn : 0 < n) (hK : 0 ≤ K)
    (hd : 0 < d) (hd3 : d ^ 3 = (1 + m n) / n) (hβ : 0 ≤ β)
    (hc : ∫ ω, ‖√n • (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ K * d ^ 3)
    (hΩ : ∀ x : Fin n → E, R.featureLoss f n x ≤ 8 * B ^ 2 * β ^ 3) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    |(Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α} - (1 - α)| ≤
      blockCoverageConstant a B v K * (d + β) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  have hvP0 : 0 < Var[f; P] := hv.trans_le hvP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hmn0 := hm.nonneg n
  have hG0 : 0 < goodEventConstant a B := by
    rw [goodEventConstant]
    positivity
  have hdβ : 0 < d + β := by positivity
  have hC1 : 0 ≤ 2 * ((60 * B + 1) / √v + K) + 2 * (30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1 +
      √(2 / v) + 8 * B ^ 2 + 2 / v * goodEventConstant a B) + 10 * B ^ 4 := by
    positivity
  by_cases hsmall : d ≤ 1 ∧ goodEventConstant a B * d ≤ v / 2
  swap
  · have h1 : 1 ≤ (1 + 2 / v * goodEventConstant a B) * (d + β) := by
      have h2 : 0 ≤ 2 / v * goodEventConstant a B := by positivity
      rcases not_and_or.1 hsmall with h | h
      · nlinarith [not_le.1 h]
      · have h3 : 1 < 2 / v * goodEventConstant a B * d := by
          rw [mul_assoc, div_mul_eq_mul_div, lt_div_iff₀ hv]
          linarith [not_le.1 h]
        nlinarith
    have h2 : |(Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α} - (1 - α)| ≤
        1 := by
      rw [abs_le]
      constructor <;> linarith [hα.1, hα.2, measureReal_nonneg (μ := Measure.infinitePi fun _ => P)
        (s := {ω : ℕ → E | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}),
        measureReal_le_one (μ := Measure.infinitePi fun _ => P)
        (s := {ω : ℕ → E | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α})]
    refine h2.trans (h1.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hdβ.le
    rw [blockCoverageConstant]
    linarith
  obtain ⟨hd1, hdv⟩ := hsmall
  have hnd : (√(n : ℝ))⁻¹ ≤ d := by
    rw [← Real.sqrt_inv, Real.sqrt_le_left hd.le]
    have h1 : (n : ℝ)⁻¹ ≤ d ^ 3 := by
      rw [hd3, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith) hn'.le
    refine h1.trans ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg d) hd1
  have hc0 : 0 < (1 / (n : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hc3 : ((1 / (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 = 1 / n := rpow_third_pow_three (by positivity)
  set c := (1 / (n : ℝ)) ^ (1 / 3 : ℝ) with hcdef
  have hcd : c ≤ d := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hd.le ?_
    rw [hc3, hd3]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hV := kolmogorovBound_samplingCentre (R := R) P hf hB hB0 hv hvP hn hK hd hnd hc
  have hVm : Measurable fun ω : ℕ → E =>
      √n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))) :=
    (measurable_const.sub (measurable_integral_opinion R hf n)).const_mul _
  have hσ : 0 < √Var[f; P] := Real.sqrt_pos.2 hvP0
  have := R.isMarkovKernel_terminalLaw hf n
  have hnear (ω : ℕ → E) (hω : ω ∉ {ω : ℕ → E |
      c < |empVariance f n (samplePrefix n ω) - Var[f; P]|}) :=
    kolmogorovBound_terminalLaw_of_good (R := R) P ha hf hB hv hvP hn hG0.le hd hdv hβ hnd
      (samplePrefix n ω)
      (abs_variance_opinion_sub_le_of_good M P ha.le hm hf hB hn hc3 hd hd1 hd3 _ (not_lt.1 hω))
      (hΩ _)
  have hbad := measureReal_abs_empVariance_sub_le P hf hB hn hc0 hc3
  have h1 := abs_real_sub_le_of_bracket hVm hσ hV
    (δ' := (30 * √(15 + 96 * B ^ 2 / v) + 2 * max a 1 + √(2 / v) + 8 * B ^ 2 +
      2 / v * goodEventConstant a B) * (d + β)) (by positivity) hα
    (A := {ω : ℕ → E | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α})
    (D := {ω : ℕ → E | c < |empVariance f n (samplePrefix n ω) - Var[f; P]|})
    (fun ω hω h2 h3 => (hnear ω hω).mem_equalTailed (fun x y hxy => strictMono_stdCDF.monotone
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hs.le) hσ.le)) hα h2 h3)
    (fun ω hω h2 => (hnear ω hω).bracket_of_mem_equalTailed (continuous_stdCDF.comp (by fun_prop))
      hα h2)
  refine h1.trans ?_
  have h3 : ((60 * B + 1) / √v + K) * d ≤ ((60 * B + 1) / √v + K) * (d + β) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 10 * B ^ 4 * c ≤ 10 * B ^ 4 * (d + β) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 0 ≤ (1 + 2 / v * goodEventConstant a B) * (d + β) := by positivity
  rw [blockCoverageConstant]
  linarith

end OneRule

section Uniform






theorem exists_finite_sample_coverage_bound_blocks {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ}
    (B L τ Bf : ℝ) {v : ℝ} (hv : 0 < v) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : ℝ) (T : H₀ →L[ℝ] ℝ)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → (∀ y, |c₀ + T (Ψ y)| ≤ Bf) →
      v ≤ Var[fun y => c₀ + T (Ψ y); P] → ∀ n : ℕ, 0 < n → ∀ α ∈ Ioo (0 : ℝ) 1,
        |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, (c₀ + T (Ψ y)) ∂P ∈
            equalTailed (R.terminalLaw (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω)) α} -
          (1 - α)| ≤ C * (samplingRate m n + futureFraction m n ^ (1 / 3 : ℝ)) := by
  obtain ⟨C₀, hC₀, hcent⟩ := exists_uniform_centering_bound_of_lt.{u, v, 0} ha (B := B) (τ := τ)
    (L := L) (ρ := 1 / 2) (by norm_num) (eventually_mul_budget_le hm _)
  refine ⟨blockCoverageConstant a |Bf| v (2 * C₀ ^ 2), by
    rw [blockCoverageConstant, goodEventConstant]
    positivity, fun E _ _ _ H₀ _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB hT hBf hvP n hn α hα => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 := hbud.nonneg
  have hbdd := hm.bddAbove_range
  have hb0 : 0 ≤ futureFraction m n :=
    (div_nonneg (hm0 n) n.cast_nonneg).trans (le_futureFraction hbdd le_rfl)
  have hd0 : 0 < (1 + m n) / n := div_pos (by linarith [hm0 n]) hn'
  have hd3 : samplingRate m n ^ 3 = (1 + m n) / n := rpow_third_pow_three hd0.le
  have hfs : StronglyMeasurable fun y => c₀ + T (Ψ y) :=
    stronglyMeasurable_const.add (T.continuous.comp_stronglyMeasurable hΨ)
  have hBf' (y : E) : |c₀ + T (Ψ y)| ≤ |Bf| := (hBf y).trans (le_abs_self Bf)
  refine abs_coverage_sub_le_blocks (d := samplingRate m n) P M ha hbud hfs.measurable hBf' hv hvP
    hn (by positivity) (Real.rpow_pos_of_pos hd0 _) hd3 (Real.rpow_nonneg hb0 _) ?_ (fun x => ?_) hα
  · have h1 := hcent E H₀ ℝ R M Ψ c₀ T P hbud S hΨ hB hT n hn
    have h2 := (Real.sqrt_le_left (by positivity)).1 h1
    refine h2.trans ?_
    rw [hd3, mul_pow, mul_comm 2 (C₀ ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h3 : (√(n : ℝ))⁻¹ ^ 2 = 1 / n := by rw [inv_pow, Real.sq_sqrt hn'.le, one_div]
    have h4 : √(m n / n) ^ 2 = m n / n := Real.sq_sqrt (div_nonneg (hm0 n) hn'.le)
    rw [add_div]
    nlinarith [sq_nonneg ((√(n : ℝ))⁻¹ - √(m n / n))]
  · rw [rpow_third_pow_three hb0, sq_abs]
    refine M.featureLoss_le ha.le hbud hfs hBf hb0 (fun j hj => ?_) x
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hn.trans_le hj
    have h1 := le_futureFraction hbdd hj
    rw [div_le_iff₀ hj0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hb0)

end Uniform

end CovarianceLoss.Intervention
