import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.Intervention.CoverageBracket
import CovarianceLoss.Intervention.DyadicTail
import CovarianceLoss.Intervention.MeanSquare
import CovarianceLoss.Intervention.PosteriorBerryEsseen
import CovarianceLoss.Intervention.VarianceDeviation


















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u v

section OneRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} (M : Mixture R) {m : ℕ → ℝ} (P : Measure E) [IsProbabilityMeasure P]
  {f : E → ℝ} {B v K d β : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in



theorem kolmogorovBound_samplingCentre (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hB0 : 0 ≤ B)
    (hv : 0 < v) (hvP : v ≤ Var[f; P]) {n : ℕ} (hn : 0 < n) (hK : 0 ≤ K) (hd : 0 < d)
    (hnd : (√(n : ℝ))⁻¹ ≤ d)
    (hc : ∫ ω, ‖√n • (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ K * d ^ 3) :
    KolmogorovBound ((Measure.infinitePi fun _ : ℕ => P).map fun ω =>
        √n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))))
      (fun x => stdCDF (x / √Var[f; P])) (((60 * B + 1) / √v + K) * d) := by
  have hvP0 : 0 < Var[f; P] := hv.trans_le hvP
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  have hσ' : √v ≤ √Var[f; P] := Real.sqrt_le_sqrt hvP
  have hQm : Measurable fun ω : ℕ → E =>
      √n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))) :=
    (measurable_const.sub (measurable_integral_opinion R hf n)).const_mul _
  have hem : Measurable fun ω : ℕ → E => empMean f n (samplePrefix n ω) :=
    (measurable_empMean hf n).comp (measurable_samplePrefix n)
  have hPm : Measurable fun ω : ℕ → E =>
      √n * (∫ y, f y ∂P - empMean f n (samplePrefix n ω)) :=
    (measurable_const.sub hem).const_mul _
  have h1 : KolmogorovBound ((Measure.infinitePi fun _ : ℕ => P).map fun ω =>
      √n * (∫ y, f y ∂P - empMean f n (samplePrefix n ω)))
      (fun x => stdCDF (x / √Var[f; P])) (60 * B / (√n * √Var[f; P])) := by
    have h2 := kolmogorovBound_empMean P (f := fun y => -f y) hf.neg
      (fun y => by rw [abs_neg]; exact hB y) (by rwa [variance_fun_neg]) hn
    rw [variance_fun_neg] at h2
    convert h2 using 2
    funext ω
    rw [integral_neg]
    simp only [empMean, Finset.sum_neg_distrib]
    ring
  have hdiff (ω : ℕ → E) : edist (√n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))))
      (√n * (∫ y, f y ∂P - empMean f n (samplePrefix n ω))) ^ 2 =
        ENNReal.ofReal (‖√n • (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean f n (samplePrefix n ω))‖ ^ 2) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, dist_comm, Real.dist_eq, empiricalMean_real,
      Real.norm_eq_abs, smul_eq_mul]
    congr 3
    ring
  have hbd : Integrable (fun ω : ℕ → E => ‖√n • (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω))‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) := by
    refine Integrable.of_bound ?_ ((√n * (2 * B)) ^ 2) (ae_of_all _ fun ω => ?_)
    · exact ((((measurable_integral_opinion R hf n).sub hem).const_mul √n).norm.pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hs.le
      have h2 : ‖∫ y, f y ∂(R.opinion n (samplePrefix n ω))‖ ≤ B := abs_integral_le_of_abs_le hB
      have h3 := norm_empiricalMean_le (Ψ := f) (B := B) hB hn (samplePrefix n ω)
      linarith
  have h2 : ∫⁻ ω, edist (√n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))))
      (√n * (∫ y, f y ∂P - empMean f n (samplePrefix n ω))) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ENNReal.ofReal (K * d ^ 3) := by
    simp only [hdiff]
    rw [← ofReal_integral_eq_lintegral_ofReal hbd (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hc
  refine (KolmogorovBound.of_sq hQm hPm (by positivity) h2
    (fun _ _ h => stdCDF_div_sub_le (Real.sqrt_pos.2 hvP0) h) h1 hd).mono ?_
  have h3 : 60 * B / (√n * √Var[f; P]) ≤ 60 * B / √v * d := by
    calc 60 * B / (√n * √Var[f; P]) = 60 * B / √Var[f; P] * (√n)⁻¹ := by
          field_simp
      _ ≤ 60 * B / √v * d := mul_le_mul
          (div_le_div_of_nonneg_left (by positivity) hσ hσ') hnd (by positivity) (by positivity)
  have h4 : (√Var[f; P])⁻¹ * d ≤ 1 / √v * d := by
    rw [one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hσ hσ') hd.le
  have h5 : K * d ^ 3 / d ^ 2 = K * d := by
    field_simp
  rw [h5, add_mul, add_div, add_mul]
  linarith

omit M [IsProbabilityMeasure P] in




theorem kolmogorovBound_terminalLaw_of_near (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hB0 : 0 ≤ B) (hv : 0 < v) (hvP : v ≤ Var[f; P]) {n : ℕ} (hn : 0 < n)
    (hd : 0 < d) (hdv : d ≤ v / 2) (hβ : 0 ≤ β) (hnd : (√(n : ℝ))⁻¹ ≤ d) (x : Fin n → E)
    (hx : |Var[f; R.opinion n x] - Var[f; P]| ≤ d) (hΩ : R.featureLoss f n x ≤ 8 * B ^ 2 * β ^ 3) :
    KolmogorovBound (R.terminalLaw f n x)
      (fun c => stdCDF (√n * (c - ∫ y, f y ∂(R.opinion n x)) / √Var[f; P]))
      (((420 * B + 1) * √(2 / v) + 212 + a + 8 * B ^ 2 + 2 / v) * (d + β)) := by
  have hq : v / 2 ≤ Var[f; R.opinion n x] := by linarith [(abs_le.1 hx).1]
  have hq0 : 0 < Var[f; R.opinion n x] := by linarith
  have hvP0 : 0 < Var[f; P] := hv.trans_le hvP
  have hdβ : 0 < d + β := by positivity
  have h1 := kolmogorovBound_terminalLaw R ha hf hB hn x hq0 hΩ (by positivity) hdβ
  have h2 : (√Var[f; R.opinion n x])⁻¹ ≤ √(2 / v) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hq
  refine (h1.trans (δ' := 2 / v * d) fun c => ?_).mono ?_
  · refine (abs_stdCDF_div_sqrt_sub_div_sqrt_le hq0 hvP0 _).trans ?_
    have h3 : v / 2 ≤ min Var[f; R.opinion n x] Var[f; P] := le_min hq (by linarith)
    refine (div_le_div₀ hd.le hx (by positivity) h3).trans (le_of_eq ?_)
    field_simp
  · have h3 : (420 * B / √Var[f; R.opinion n x] + 212 + a) / √n ≤
        (420 * B * √(2 / v) + 212 + a) * d := by
      rw [div_eq_mul_inv]
      refine mul_le_mul ?_ hnd (by positivity) (by positivity)
      rw [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 420 * B)]
    have h4 : 8 * B ^ 2 * β ^ 3 / (d + β) ^ 2 ≤ 8 * B ^ 2 * β := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : β ^ 2 ≤ (d + β) ^ 2 := pow_le_pow_left₀ hβ (by linarith) 2
      calc 8 * B ^ 2 * β ^ 3 = 8 * B ^ 2 * β * β ^ 2 := by ring
        _ ≤ 8 * B ^ 2 * β * (d + β) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h2 hdβ.le
    have h6 : 0 ≤ (420 * B * √(2 / v) + 212 + a) * β := by positivity
    have h7 : 0 ≤ 8 * B ^ 2 * d := by positivity
    have h8 : 0 ≤ 2 / v * β := by positivity
    nlinarith



noncomputable def coverageConstant (a B v K : ℝ) : ℝ :=
  2 * ((60 * B + 1) / √v + K) + 2 * ((420 * B + 1) * √(2 / v) + 212 + a + 8 * B ^ 2 + 2 / v) +
    (100 + 80 * a) * B ^ 4 + 1 + 2 / v




theorem abs_coverage_sub_le (ha : 0 < a) (hm : M.WithinBudget m) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hv : 0 < v) (hvP : v ≤ Var[f; P]) {n : ℕ} (hn : 0 < n) (hK : 0 ≤ K)
    (hd : 0 < d) (hd3 : d ^ 3 = (1 + m n) / n) (hβ : 0 ≤ β)
    (hc : ∫ ω, ‖√n • (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ K * d ^ 3)
    (hΩ : ∀ x : Fin n → E, R.featureLoss f n x ≤ 8 * B ^ 2 * β ^ 3) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    |(Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α} - (1 - α)| ≤
      coverageConstant a B v K * (d + β) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary E))
  have hvP0 : 0 < Var[f; P] := hv.trans_le hvP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hmn0 := hm.nonneg n
  have hC1 : 0 ≤ 2 * ((60 * B + 1) / √v + K) +
      2 * ((420 * B + 1) * √(2 / v) + 212 + a + 8 * B ^ 2 + 2 / v) + (100 + 80 * a) * B ^ 4 := by
    positivity
  have hdβ : 0 < d + β := by positivity
  by_cases hsmall : d ≤ 1 ∧ d ≤ v / 2
  swap
  · have h1 : 1 ≤ (1 + 2 / v) * (d + β) := by
      have h2 : 0 ≤ 2 / v := by positivity
      rcases not_and_or.1 hsmall with h | h
      · nlinarith [not_le.1 h]
      · have h3 : 1 < 2 / v * d := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hv]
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
    rw [coverageConstant]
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
  have hmn : m n ≤ n := by
    have h1 : (1 + m n) / n ≤ 1 := by
      rw [← hd3]
      exact pow_le_one₀ hd.le hd1
    rw [div_le_one hn'] at h1
    linarith
  have hV := kolmogorovBound_samplingCentre (R := R) P hf hB hB0 hv hvP hn hK hd hnd hc
  have hVm : Measurable fun ω : ℕ → E =>
      √n * (∫ y, f y ∂P - ∫ y, f y ∂(R.opinion n (samplePrefix n ω))) :=
    (measurable_const.sub (measurable_integral_opinion R hf n)).const_mul _
  have hσ : 0 < √Var[f; P] := Real.sqrt_pos.2 hvP0
  have := R.isMarkovKernel_terminalLaw hf n
  have hnear (ω : ℕ → E) (hω : ω ∉ {ω : ℕ → E |
      d < |Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]|}) :=
    kolmogorovBound_terminalLaw_of_near (R := R) P ha hf hB hB0 hv hvP hn hd hdv hβ hnd
      (samplePrefix n ω) (not_lt.1 hω) (hΩ _)
  have hbad := measureReal_abs_variance_sub_le M P ha.le hm hf hB hn hmn0 hmn hd
  have h1 := abs_real_sub_le_of_bracket hVm hσ hV
    (δ' := ((420 * B + 1) * √(2 / v) + 212 + a + 8 * B ^ 2 + 2 / v) * (d + β)) (by positivity) hα
    (A := {ω : ℕ → E | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α})
    (D := {ω : ℕ → E | d < |Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]|})
    (fun ω hω h2 h3 => (hnear ω hω).mem_equalTailed (fun x y hxy => strictMono_stdCDF.monotone
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hs.le) hσ.le)) hα h2 h3)
    (fun ω hω h2 => (hnear ω hω).bracket_of_mem_equalTailed (continuous_stdCDF.comp (by fun_prop))
      hα h2)
  refine h1.trans ?_
  have h2 : (100 + 80 * a) * B ^ 4 * ((1 + m n) / n) / d ^ 2 = (100 + 80 * a) * B ^ 4 * d := by
    rw [← hd3]
    field_simp
  rw [h2] at hbad
  have h3 : ((60 * B + 1) / √v + K) * d ≤ ((60 * B + 1) / √v + K) * (d + β) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (100 + 80 * a) * B ^ 4 * d ≤ (100 + 80 * a) * B ^ 4 * (d + β) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 0 ≤ (1 + 2 / v) * (d + β) := by positivity
  rw [coverageConstant]
  linarith

end OneRule

section Uniform

 
noncomputable def samplingRate (m : ℕ → ℝ) (n : ℕ) : ℝ := ((1 + m n) / n) ^ (1 / 3 : ℝ)

 
noncomputable def futureFraction (m : ℕ → ℝ) (n : ℕ) : ℝ := ⨆ k : Ici n, m k / (k : ℕ)

theorem rpow_third_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem le_futureFraction {m : ℕ → ℝ} (hm : BddAbove (range fun k : ℕ => m k / k)) {n j : ℕ}
    (hj : n ≤ j) : m j / j ≤ futureFraction m n := by
  have h : range (fun k : Ici n => m k / (k : ℕ)) ⊆ range fun k : ℕ => m k / k := by
    rintro _ ⟨k, rfl⟩
    exact ⟨(k : ℕ), rfl⟩
  exact le_ciSup (f := fun k : Ici n => m k / (k : ℕ)) (hm.mono h) ⟨j, hj⟩

 
theorem tendsto_futureFraction {m : ℕ → ℝ} (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hm0 : ∀ n, 0 ≤ m n) : Tendsto (futureFraction m) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun e he => ?_, fun e he => ?_⟩
  · filter_upwards with n
    exact he.trans_le (le_trans (div_nonneg (hm0 n) n.cast_nonneg)
      (le_futureFraction hm.bddAbove_range le_rfl))
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hm.eventually (gt_mem_nhds (half_pos he)))
    filter_upwards [eventually_ge_atTop N] with n hn
    have : Nonempty (Ici n) := ⟨⟨n, mem_Ici.2 le_rfl⟩⟩
    exact (ciSup_le fun k : Ici n => (hN k (hn.trans k.2)).le).trans_lt (half_lt_self he)

 
theorem tendsto_finiteSampleRate {m : ℕ → ℝ} (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (hm0 : ∀ n, 0 ≤ m n) :
    Tendsto (fun n => samplingRate m n + futureFraction m n ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  have hthird : Tendsto (fun x : ℝ => x ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0
    rwa [Real.zero_rpow (by norm_num)] at h
  have h1 : Tendsto (fun n : ℕ => (1 + m n) / n) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using (tendsto_const_div_atTop_nhds_zero_nat 1).add hm
  have h2 : Tendsto (samplingRate m) atTop (𝓝 0) := hthird.comp h1
  have h3 : Tendsto (fun n => futureFraction m n ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    hthird.comp (tendsto_futureFraction hm hm0)
  simpa only [add_zero] using h2.add h3

 
theorem bddAbove_range_div {m : ℕ → ℝ} {c ρ : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ n : ℕ in atTop, c * m n ≤ ρ * n) : BddAbove (range fun k : ℕ => m k / k) := by
  refine Filter.IsBoundedUnder.bddAbove_range ⟨ρ / c, ?_⟩
  rw [eventually_map]
  filter_upwards [hm, eventually_gt_atTop 0] with k hk hk0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [div_le_div_iff₀ hk0' hc]
  linarith





theorem exists_coverage_bound_of_lossRate {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} {B L τ Bf v ρ : ℝ}
    (hρ : ρ < 1) (hm : ∀ᶠ n : ℕ in atTop, 2 * (1 + L) * m n ≤ ρ * n) (hv : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : ℝ) (T : H₀ →L[ℝ] ℝ)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → (∀ y, |c₀ + T (Ψ y)| ≤ Bf) →
      v ≤ Var[fun y => c₀ + T (Ψ y); P] → ∀ n : ℕ, 0 < n → ∀ β : ℝ, 0 ≤ β →
        (∀ x : Fin n → E, R.featureLoss (fun y => c₀ + T (Ψ y)) n x ≤ 8 * Bf ^ 2 * β ^ 3) →
        ∀ α ∈ Ioo (0 : ℝ) 1,
          |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, (c₀ + T (Ψ y)) ∂P ∈
              equalTailed (R.terminalLaw (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω)) α} -
            (1 - α)| ≤ C * (samplingRate m n + β) := by
  obtain ⟨C₀, hC₀, hcent⟩ := exists_uniform_centering_bound_of_lt.{u, v, 0} ha (B := B) (τ := τ)
    hρ hm
  refine ⟨coverageConstant a |Bf| v (2 * C₀ ^ 2), by rw [coverageConstant]; positivity,
    fun E _ _ _ H₀ _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB hT hBf hvP n hn β hβ hΩ α hα => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 := hbud.nonneg
  have hd0 : 0 < (1 + m n) / n := div_pos (by linarith [hm0 n]) hn'
  have hd3 : samplingRate m n ^ 3 = (1 + m n) / n := rpow_third_pow_three hd0.le
  have hf : Measurable fun y => c₀ + T (Ψ y) :=
    ((T.continuous.comp_stronglyMeasurable hΨ).measurable).const_add c₀
  have hBf' (y : E) : |c₀ + T (Ψ y)| ≤ |Bf| := (hBf y).trans (le_abs_self Bf)
  refine abs_coverage_sub_le (d := samplingRate m n) M P ha hbud hf hBf' hv hvP hn (by positivity)
    (Real.rpow_pos_of_pos hd0 _) hd3 hβ ?_ (fun x => by rw [sq_abs]; exact hΩ x) hα
  have h1 := hcent E H₀ ℝ R M Ψ c₀ T P hbud S hΨ hB hT n hn
  have h2 := (Real.sqrt_le_left (by positivity)).1 h1
  refine h2.trans ?_
  rw [hd3, mul_pow, mul_comm 2 (C₀ ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h3 : (√(n : ℝ))⁻¹ ^ 2 = 1 / n := by rw [inv_pow, Real.sq_sqrt hn'.le, one_div]
  have h4 : √(m n / n) ^ 2 = m n / n := Real.sq_sqrt (div_nonneg (hm0 n) hn'.le)
  rw [add_div]
  nlinarith [sq_nonneg ((√(n : ℝ))⁻¹ - √(m n / n))]




theorem exists_finite_sample_coverage_bound_of_lt {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ}
    {B L τ Bf v ρ : ℝ} (hρ : ρ < 1) (hm : ∀ᶠ n : ℕ in atTop, 2 * (1 + L) * m n ≤ ρ * n)
    (hv : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : ℝ) (T : H₀ →L[ℝ] ℝ)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → (∀ y, |c₀ + T (Ψ y)| ≤ Bf) →
      v ≤ Var[fun y => c₀ + T (Ψ y); P] → ∀ n : ℕ, 0 < n → ∀ α ∈ Ioo (0 : ℝ) 1,
        |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, (c₀ + T (Ψ y)) ∂P ∈
            equalTailed (R.terminalLaw (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω)) α} -
          (1 - α)| ≤ C * (samplingRate m n + futureFraction m n ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_coverage_bound_of_lossRate.{u, v} ha (B := B) (τ := τ) (Bf := Bf)
    hρ hm hv
  refine ⟨C, hC, fun E _ _ _ H₀ _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB hT hBf hvP n hn α hα => ?_⟩
  have hL : 0 ≤ L := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin 0 → E))
    exact (norm_nonneg _).trans (S.norm_op_le 0 x)
  have hbdd := bddAbove_range_div (by positivity : 0 < 2 * (1 + L)) hm
  have hb0 : 0 ≤ futureFraction m n :=
    (div_nonneg (hbud.nonneg n) n.cast_nonneg).trans (le_futureFraction hbdd le_rfl)
  have hf : StronglyMeasurable fun y => c₀ + T (Ψ y) :=
    stronglyMeasurable_const.add (T.continuous.comp_stronglyMeasurable hΨ)
  refine h E H₀ R M Ψ c₀ T P hbud S hΨ hB hT hBf hvP n hn _ (Real.rpow_nonneg hb0 _)
    (fun x => ?_) α hα
  rw [rpow_third_pow_three hb0]
  refine M.featureLoss_le ha.le hbud hf hBf hb0 (fun j hj => ?_) x
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hn.trans_le hj
  have h1 := le_futureFraction hbdd hj
  rw [div_le_iff₀ hj0] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hb0)

 
theorem eventually_mul_budget_le {m : ℕ → ℝ} (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (c : ℝ) : ∀ᶠ n : ℕ in atTop, c * m n ≤ 1 / 2 * n := by
  have h1 := hm.const_mul c
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop 0]
    with n hn hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  rwa [← mul_div_assoc, div_le_iff₀ hn1] at hn







theorem exists_finite_sample_coverage_bound {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (B L τ Bf : ℝ) {v : ℝ}
    (hv : 0 < v) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : ℝ) (T : H₀ →L[ℝ] ℝ)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → (∀ y, |c₀ + T (Ψ y)| ≤ Bf) →
      v ≤ Var[fun y => c₀ + T (Ψ y); P] → ∀ n : ℕ, 0 < n → ∀ α ∈ Ioo (0 : ℝ) 1,
        |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, (c₀ + T (Ψ y)) ∂P ∈
            equalTailed (R.terminalLaw (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω)) α} -
          (1 - α)| ≤ C * (samplingRate m n + futureFraction m n ^ (1 / 3 : ℝ)) := by
  exact exists_finite_sample_coverage_bound_of_lt ha (ρ := 1 / 2) (by norm_num)
    (eventually_mul_budget_le hm _) hv




theorem exists_finite_sample_coverage_bound_dyadic {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ}
    (B L τ Bf : ℝ) {v : ℝ} (hv : 0 < v) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : ℝ) (T : H₀ →L[ℝ] ℝ)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → (∀ y, |c₀ + T (Ψ y)| ≤ Bf) →
      v ≤ Var[fun y => c₀ + T (Ψ y); P] → ∀ n : ℕ, 0 < n →
        dyadicTail m n ≤ 2 * futureFraction m n ∧ ∀ α ∈ Ioo (0 : ℝ) 1,
          |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, (c₀ + T (Ψ y)) ∂P ∈
              equalTailed (R.terminalLaw (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω)) α} -
            (1 - α)| ≤ C * (samplingRate m n + dyadicTail m n ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_coverage_bound_of_lossRate.{u, v} ha (B := B) (L := L) (τ := τ)
    (Bf := Bf) (ρ := 1 / 2) (by norm_num) (eventually_mul_budget_le hm _) hv
  refine ⟨C, hC, fun E _ _ _ H₀ _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB hT hBf hvP n hn => ?_⟩
  have hb (k : ℕ) (hk : n ≤ k) := le_futureFraction hm.bddAbove_range hk
  refine ⟨dyadicTail_le hbud.nonneg hb, fun α hα => ?_⟩
  have ht0 : 0 ≤ dyadicTail m n := dyadicTail_nonneg hbud.nonneg
  have hf : StronglyMeasurable fun y => c₀ + T (Ψ y) :=
    stronglyMeasurable_const.add (T.continuous.comp_stronglyMeasurable hΨ)
  refine h E H₀ R M Ψ c₀ T P hbud S hΨ hB hT hBf hvP n hn _ (Real.rpow_nonneg ht0 _)
    (fun x => ?_) α hα
  rw [rpow_third_pow_three ht0]
  exact M.featureLoss_le_dyadicTail ha.le hbud hf hBf hn hb x

end Uniform

end CovarianceLoss.Intervention
