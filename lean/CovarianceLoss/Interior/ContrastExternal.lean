import CovarianceLoss.EmpiricalContinuation
import CovarianceLoss.Interior.ContrastRule
import CovarianceLoss.Interior.InProbability
import CovarianceLoss.SpectralCollapse.FiniteState











namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {a : ℝ} (ha : 0 ≤ a) (q₀ : Measure (Fin 3)) [IsProbabilityMeasure q₀]
  (hq₀ : 0 < q₀.real {1} + q₀.real {2}) (m : ℕ)

 
noncomputable def contrastForecast (n : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  ((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {0}

theorem measurable_contrastForecast (n : ℕ) : Measurable (contrastForecast ha q₀ hq₀ m n) :=
  (measurable_of_countable fun x : Fin n → Fin 3 =>
    ((contrastRule ha q₀ hq₀ m).opinion n x).real {0}).comp (measurable_samplePrefix n)

theorem measurable_empiricalMean_firstState (n : ℕ) :
    Measurable fun ω : ℕ → Fin 3 => empiricalMean firstState n (samplePrefix n ω) :=
  (measurable_of_countable (empiricalMean firstState n)).comp (measurable_samplePrefix n)

 
theorem ofReal_centering_le (hm : 3 ≤ m) {n : ℕ} (hn : 0 < n) (ω : ℕ → Fin 3) :
    ENNReal.ofReal ((a + n) * |contrastForecast ha q₀ hq₀ m n ω -
        empiricalMean firstState n (samplePrefix n ω)|) ≤
      ENNReal.ofReal a + refreshCount (splitShare q₀) m ω := by
  classical
  refine (ENNReal.ofReal_le_ofReal (abs_centering_firstState_le ha q₀ hq₀ m hn ω)).trans ?_
  rw [ENNReal.ofReal_add ha (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact add_le_add le_rfl (card_testRefreshes_le hm n ω)

 
theorem abs_centering_le_toReal (hm : 3 ≤ m) {n : ℕ} (hn : 0 < n) {ω : ℕ → Fin 3}
    (h : refreshCount (splitShare q₀) m ω < ∞) :
    |contrastForecast ha q₀ hq₀ m n ω - empiricalMean firstState n (samplePrefix n ω)| ≤
      (a + (refreshCount (splitShare q₀) m ω).toReal) / (a + n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, h.ne⟩)
    (ofReal_centering_le ha q₀ hq₀ m hm hn ω)
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add ENNReal.ofReal_ne_top h.ne,
    ENNReal.toReal_ofReal ha] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1

variable (p : Measure (Fin 3)) [IsProbabilityMeasure p]

omit [IsProbabilityMeasure q₀] in
 
theorem integral_splitScore_ne_zero (hp : 0 < p.real {1} + p.real {2})
    (hne : splitShare p ≠ splitShare q₀) : ∫ y, splitScore (splitShare q₀) y ∂p ≠ 0 := by
  rw [integral_splitScore]
  intro h
  exact hne ((div_eq_iff hp.ne').2 (by linarith))

variable (hp : 0 < p.real {1} + p.real {2}) (hne : splitShare p ≠ splitShare q₀) (hm : 3 ≤ m)
include hp hne hm

 
theorem ae_tendsto_sqrt_mul_centering :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p), Tendsto (fun n : ℕ => √n *
      (contrastForecast ha q₀ hq₀ m n ω - empiricalMean firstState n (samplePrefix n ω))) atTop
        (𝓝 0) := by
  filter_upwards [ae_refreshCount_lt_top p hm (splitShare_mem q₀)
    (integral_splitScore_ne_zero q₀ p hp hne)] with ω hω
  set F := (refreshCount (splitShare q₀) m ω).toReal with hF
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have h1 : Tendsto (fun n : ℕ => (a + F) * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul (a + F)
    simpa using h
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [norm_mul, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
  calc √n * |contrastForecast ha q₀ hq₀ m n ω - empiricalMean firstState n (samplePrefix n ω)|
      ≤ √n * ((a + F) / n) := by
        refine mul_le_mul_of_nonneg_left
          ((abs_centering_le_toReal ha q₀ hq₀ m hm hn hω).trans ?_) hs.le
        exact div_le_div_of_nonneg_left (by positivity) hn0 (le_add_of_nonneg_left ha)
    _ = (a + F) * (√n)⁻¹ := by
        nth_rewrite 2 [← Real.mul_self_sqrt hn0.le]
        field_simp

 
theorem ae_tendsto_contrastForecast :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p),
      Tendsto (fun n => contrastForecast ha q₀ hq₀ m n ω) atTop (𝓝 (p.real {0})) := by
  filter_upwards [ae_tendsto_sqrt_mul_centering ha q₀ hq₀ m p hp hne hm,
    empiricalFeature_iid p (Φ := firstState) (measurable_of_countable _) .of_finite] with ω h1 h2
  rw [integral_firstState] at h2
  have h3 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h4 := (h3.mul h1).add h2.1
  rw [mul_zero, zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  rw [inv_mul_cancel_left₀ hs, sum_range, empiricalMean]
  exact sub_add_cancel _ _

omit [IsProbabilityMeasure q₀] hm in
 
theorem limit_two_ne : (1 - p.real {0}) * splitShare q₀ ≠ p.real {1} := by
  intro h
  have h1 := measureReal_three p
  rw [show 1 - p.real {0} = p.real {1} + p.real {2} by linarith] at h
  exact hne ((div_eq_iff hp.ne').2 (by linarith))

 
theorem ae_tendsto_two :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p),
      Tendsto (fun n => ((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1}) atTop
        (𝓝 ((1 - p.real {0}) * splitShare q₀)) := by
  filter_upwards [ae_tendsto_contrastForecast ha q₀ hq₀ m p hp hne hm] with ω hω
  rw [mul_comm]
  refine ((hω.const_sub 1).const_mul (splitShare q₀)).congr fun n => ?_
  rw [contrastRule_two, contrastForecast]

 
theorem not_boundedInProbability_contrastRule : ¬ BoundedInProbability p
    fun n x => √n * ‖(contrastRule ha q₀ hq₀ m).stateVec n x - massVec p‖ := by
  intro h
  set μ := Measure.infinitePi fun _ : ℕ => p with hμ
  set L := (1 - p.real {0}) * splitShare q₀ with hL
  set c := |L - p.real {1}| / 2 with hc
  have hc0 : 0 < c := half_pos (abs_pos.2 (sub_ne_zero.2 (limit_two_ne q₀ p hp hne)))
  obtain ⟨M, hM⟩ := h (1 / 2) one_half_pos
  have h1 : TendstoInMeasure μ (fun n ω =>
      ((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1}) atTop fun _ => L :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((measurable_of_countable fun x : Fin n → Fin 3 =>
      ((contrastRule ha q₀ hq₀ m).opinion n x).real {1}).comp
        (measurable_samplePrefix n)).aestronglyMeasurable)
      (ae_tendsto_two ha q₀ hq₀ m p hp hne hm)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendstoInMeasure_iff_norm.1 h1 c hc0)
  rw [ENNReal.toReal_zero] at h2
  have h3 : Tendsto (fun n : ℕ => √(n : ℝ) * c) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hc0
  obtain ⟨n, h4, h5, h6⟩ := (hM.and ((h2.eventually_lt_const (one_half_pos)).and
    (h3.eventually_gt_atTop M))).exists
  have h7 : (Set.univ : Set (ℕ → Fin 3)) ⊆
      {ω | M < |√n * ‖(contrastRule ha q₀ hq₀ m).stateVec n (samplePrefix n ω) - massVec p‖|} ∪
        {ω | c ≤ ‖((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1} - L‖} := by
    intro ω _
    by_cases hω : c ≤ ‖((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1} - L‖
    · exact Or.inr hω
    · refine Or.inl (h6.trans_le (le_trans ?_ (le_abs_self _)))
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h8 := PiLp.norm_apply_le
        ((contrastRule ha q₀ hq₀ m).stateVec n (samplePrefix n ω) - massVec p) 1
      rw [PiLp.sub_apply, HarmonicRule.stateVec, massVec_apply, massVec_apply] at h8
      refine le_trans ?_ h8
      rw [not_le, Real.norm_eq_abs] at hω
      rw [Real.norm_eq_abs]
      set q := ((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1}
      have h9 := abs_sub_le L q (p.real {1})
      rw [abs_sub_comm L q] at h9
      linarith
  have h8 := (measureReal_mono (μ := μ) h7 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h8
  have h9 : μ.real {ω | c ≤ ‖((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)).real {1} -
      L‖} < 1 / 2 := h5
  linarith

omit [IsProbabilityMeasure q₀] hp hne hm in
 
theorem variance_firstState : Var[firstState; p] = p.real {0} * (1 - p.real {0}) := by
  rw [variance_eq_sub .of_discrete]
  simp only [Pi.pow_def, firstState_sq]
  rw [integral_firstState]
  ring



theorem tendstoInDistribution_contrastForecast {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (p.real {0} * (1 - p.real {0})).toNNReal) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Fin 3) => √n * (contrastForecast ha q₀ hq₀ m n ω - p.real {0})) atTop Z
      (fun _ => Measure.infinitePi fun _ : ℕ => p) ν := by
  rw [← variance_firstState p] at hZ
  have hm' : Measurable firstState := measurable_of_countable _
  have h1 := tendstoInDistribution_empMean hm' (.of_discrete : MemLp firstState 2 p) hZ
  have h2 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => p)
      (fun (n : ℕ) ω => √n • (∫ y, firstState y
          ∂((contrastRule ha q₀ hq₀ m).opinion n (samplePrefix n ω)) -
        empiricalMean firstState n (samplePrefix n ω))) atTop 0 := by
    simp only [integral_firstState, smul_eq_mul]
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (ae_tendsto_sqrt_mul_centering ha q₀ hq₀ m p hp hne hm)
    exact (((measurable_contrastForecast ha q₀ hq₀ m n).sub
      (measurable_empiricalMean_firstState n)).const_mul _).aestronglyMeasurable
  have h3 := (contrastRule ha q₀ hq₀ m).tendstoInDistribution_of_centering
    hm'.stronglyMeasurable h2 h1
  simp only [integral_firstState, smul_eq_mul] at h3
  exact h3

 
theorem tendsto_mul_integral_sq_centering :
    Tendsto (fun n : ℕ => n * ∫ ω, (contrastForecast ha q₀ hq₀ m n ω -
      empiricalMean firstState n (samplePrefix n ω)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => p))
        atTop (𝓝 0) := by
  set μ := Measure.infinitePi fun _ : ℕ => p with hμ
  set F := refreshCount (splitShare q₀) m with hF
  set C := ∫⁻ ω, (ENNReal.ofReal a + F ω) ^ 2 ∂μ with hC
  have hFm : Measurable F := measurable_refreshCount _ m
  have h0 : C < ∞ := by
    have h1 (ω : ℕ → Fin 3) : (ENNReal.ofReal a + F ω) ^ 2 ≤
        4 * ENNReal.ofReal a ^ 2 + 4 * F ω ^ 2 := by
      have h2 (u v : ℝ≥0∞) (h : u ≤ v) : (u + v) ^ 2 ≤ 4 * v ^ 2 := by
        calc (u + v) ^ 2 ≤ (v + v) ^ 2 := pow_le_pow_left₀ zero_le (add_le_add h le_rfl) 2
          _ = 4 * v ^ 2 := by ring
      rcases le_total (ENNReal.ofReal a) (F ω) with h | h
      · exact (h2 _ _ h).trans le_add_self
      · rw [add_comm (ENNReal.ofReal a)]
        exact (h2 _ _ h).trans le_self_add
    refine (lintegral_mono h1).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (hFm.pow_const 2)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), ENNReal.mul_lt_top (by norm_num)
        (lintegral_refreshCount_sq_lt_top p hm (splitShare_mem q₀)
          (integral_splitScore_ne_zero q₀ p hp hne))⟩
  have h1 {n : ℕ} (hn : 0 < n) : ∫ ω, (contrastForecast ha q₀ hq₀ m n ω -
      empiricalMean firstState n (samplePrefix n ω)) ^ 2 ∂μ ≤ C.toReal / (n : ℝ) ^ 2 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hms : Measurable fun ω => (contrastForecast ha q₀ hq₀ m n ω -
        empiricalMean firstState n (samplePrefix n ω)) ^ 2 :=
      ((measurable_contrastForecast ha q₀ hq₀ m n).sub
        (measurable_empiricalMean_firstState n)).pow_const 2
    rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by positivity)
        (hms.const_mul _).aestronglyMeasurable]
    refine ENNReal.toReal_mono h0.ne (lintegral_mono fun ω => ?_)
    have h3 : (n : ℝ) ^ 2 * (contrastForecast ha q₀ hq₀ m n ω -
        empiricalMean firstState n (samplePrefix n ω)) ^ 2 ≤
          ((a + n) * |contrastForecast ha q₀ hq₀ m n ω -
            empiricalMean firstState n (samplePrefix n ω)|) ^ 2 := by
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hn0.le (le_add_of_nonneg_left ha) 2) (sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left₀ zero_le (ofReal_centering_le ha q₀ hq₀ m hm hn ω) 2
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n)
    (integral_nonneg fun ω => sq_nonneg _)) ?_ (tendsto_const_div_atTop_nhds_zero_nat C.toReal)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ (n : ℝ) * (C.toReal / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (h1 hn) hn0.le
    _ = C.toReal / n := by field_simp

end CovarianceLoss.Interior
