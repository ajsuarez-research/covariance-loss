import CovarianceLoss.CountableVariation
import CovarianceLoss.Intervention.HilbertBudget
import CovarianceLoss.Intervention.KernelChange
import CovarianceLoss.SpectralCollapse.FreezeSchedule













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped ENNReal Topology

universe u v w

section Displacement

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

 
theorem half_tvDist_dirac (q : Measure E) [IsProbabilityMeasure q] (x : E) :
    tvDist q (Measure.dirac x) / 2 = q.real {x}ᶜ := by
  have hx : MeasurableSet ({x}ᶜ : Set E) := (measurableSet_singleton x).compl
  refine le_antisymm (half_tvDist_le fun A hA => ?_)
    ((half_tvDist_greatest q (Measure.dirac x)).2 ⟨{x}ᶜ, hx, ?_⟩)
  · by_cases h : x ∈ A
    · have h1 : (Measure.dirac x).real A = 1 := by simp [measureReal_def, h]
      rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 measureReal_le_one),
        ← probReal_compl_eq_one_sub hA]
      exact measureReal_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h))
    · have h1 : (Measure.dirac x).real A = 0 := by simp [measureReal_def, h]
      rw [h1, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono fun y hy => fun hyx => h (Set.mem_singleton_iff.1 hyx ▸ hy)
  · have h1 : (Measure.dirac x).real {x}ᶜ = 0 := by simp [measureReal_def]
    rw [h1, sub_zero, abs_of_nonneg measureReal_nonneg]

 
theorem iSup_half_tvDist_dirac_bool (q : Measure Bool) [IsProbabilityMeasure q] :
    ⨆ x, tvDist q (Measure.dirac x) / 2 = max (q.real {true}) (1 - q.real {true}) ∧
      1 / 2 ≤ max (q.real {true}) (1 - q.real {true}) := by
  have h1 : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  have h2 : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  have h3 : q.real {false} = 1 - q.real {true} := by
    rw [← h1, probReal_compl_eq_one_sub (measurableSet_singleton true)]
  constructor
  · simp only [half_tvDist_dirac]
    have hb : BddAbove (Set.range fun x : Bool => q.real {x}ᶜ) := (Set.finite_range _).bddAbove
    refine le_antisymm (ciSup_le fun b => ?_) (max_le ?_ ?_)
    · cases b
      · rw [h2]
        exact le_max_left _ _
      · rw [h1, h3]
        exact le_max_right _ _
    · exact (congrArg q.real h2).ge.trans (le_ciSup hb false)
    · exact (h3.symm.trans (congrArg q.real h1).symm).le.trans (le_ciSup hb true)
  · rcases le_total (1 / 2) (q.real {true}) with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (by linarith)

end Displacement

section Rule

variable (E : Type u) [MeasurableSpace E]

 
def freezeWeights : Weights E := Weights.const freeze freeze_nonneg freeze_le_one

variable {E}

theorem used_freezeWeights (n : ℕ) (x : Fin n → E) :
    (freezeWeights E).used n x = freezeCount n := by
  rw [← sum_freeze, ← Fin.sum_univ_eq_sum_range]
  rfl

variable (p : Policy E) (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}

 
theorem withinBudget_freeze (ha : 0 ≤ a) :
    (Policy.mixture (freezeWeights E) p Q₀ ha).WithinBudget fun n => freezeCount n := fun n x => by
  rw [Policy.used_mixture, used_freezeWeights]

theorem tendsto_freezeBudget : Tendsto (fun n : ℕ => (freezeCount n : ℝ) / n) atTop (𝓝 0) := by
  simpa only [sum_freeze] using tendsto_freezeCount_div

 
theorem freeze_smoothing_of_mem (ha : 0 ≤ a) {n : ℕ} (hn : n ∈ freezeSet) (x : Fin n → E) (y : E) :
    ((Policy.mix (freezeWeights E) p).rule Q₀ ha).smoothing n (x, y) =
      p.kernel n (((Policy.mix (freezeWeights E) p).rule Q₀ ha).opinion n) (x, y) := by
  have h : (freezeWeights E).toFun n x = 1 := by
    change freeze n = 1
    rw [freeze, ite_eq_left hn]
  have h1 := Policy.mixKernel_apply (freezeWeights E) p n
    (((Policy.mix (freezeWeights E) p).rule Q₀ ha).opinion n) x y
  rw [h, sub_self, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one, one_smul] at h1
  exact h1

 
theorem freeze_smoothing_of_notMem (ha : 0 ≤ a) {n : ℕ} (hn : n ∉ freezeSet) (x : Fin n → E)
    (y : E) :
    ((Policy.mix (freezeWeights E) p).rule Q₀ ha).smoothing n (x, y) = Measure.dirac y := by
  have h : (freezeWeights E).toFun n x = 0 := by
    change freeze n = 0
    rw [freeze, ite_eq_right hn]
  have h1 := Policy.mixKernel_apply (freezeWeights E) p n
    (((Policy.mix (freezeWeights E) p).rule Q₀ ha).opinion n) x y
  rw [h, sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero] at h1
  exact h1




theorem freeze_refresh_displacement (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 ≤ a)
    {n : ℕ} (hn : n ∈ freezeSet) (x : Fin n → Bool) :
    let R := (Policy.mix (freezeWeights Bool) Policy.refresh).rule Q₀ ha
    ⨆ y, tvDist (R.smoothing n (x, y)) (Measure.dirac y) / 2 =
        max ((R.opinion n x).real {true}) (1 - (R.opinion n x).real {true}) ∧
      1 / 2 ≤ max ((R.opinion n x).real {true}) (1 - (R.opinion n x).real {true}) := by
  intro R
  have := R.markov_opinion n
  have h (y : Bool) : R.smoothing n (x, y) = R.opinion n x :=
    freeze_smoothing_of_mem Policy.refresh Q₀ ha hn x y
  simp only [h]
  exact iSup_half_tvDist_dirac_bool (R.opinion n x)

end Rule

section Rate

 
theorem freezeCount_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (freezeCount n : ℝ) ≤ 3 * (n / Real.log n) := by
  rcases le_or_gt 8 n with h | h
  · exact freezeCount_le h
  · have h1 : freezeCount n = 0 := by
      refine Nat.le_zero.1 ((freezeCount_le_sum n).trans (le_of_eq ?_))
      have h2 : Nat.log 2 n < 3 := Nat.log_lt_of_lt_pow (by omega) h
      rw [Icc_eq_empty (by omega), sum_empty]
    rw [h1, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg n)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))



theorem isTheta_overlap_bound {C : ℝ} (hC : 0 < C) :
    (fun n : ℕ => 2 * √(C * freezeCount n)) =Θ[atTop] fun n : ℕ => √(n / Real.log n) := by
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) / Real.log n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn))
  have h1 : (fun n : ℕ => C * (freezeCount n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) / Real.log n :=
    (Asymptotics.isTheta_const_mul_left hC.ne').2 freezeCount_isTheta
  exact (Asymptotics.isTheta_const_mul_left two_ne_zero).2
    (h1.sqrt (Eventually.of_forall fun n => mul_nonneg hC.le (Nat.cast_nonneg _)) h0)

 
theorem freeze_rate_le {n : ℕ} (hn : 2 ≤ n) :
    (√(n : ℝ))⁻¹ + √((freezeCount n : ℝ) / n) ≤ (1 + √3) * (√(Real.log n))⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (√(n : ℝ))⁻¹ ≤ (√(Real.log n))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 hlog) (Real.sqrt_le_sqrt (Real.log_le_self hn0.le))
  have h2 : (freezeCount n : ℝ) / n ≤ 3 * (Real.log n)⁻¹ := by
    rw [div_le_iff₀ hn0]
    exact (freezeCount_le_of_two_le hn).trans_eq (by ring)
  have h3 : √((freezeCount n : ℝ) / n) ≤ √3 * (√(Real.log n))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt h2
  linarith

theorem tendsto_inv_sqrt_log (C : ℝ) :
    Tendsto (fun n : ℕ => C * (√(Real.log n))⁻¹) atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_log_natCast).inv_tendsto_atTop.const_mul C
  rwa [mul_zero] at h




theorem exists_freeze_centering_rate {a : ℝ} (ha : 0 < a) (B L τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (p : Policy E) (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (Ψ : E → H₀) (c₀ : H)
      (T : H₀ →L[ℝ] H) (P : Measure E) [IsProbabilityMeasure P],
      (Policy.mixture (freezeWeights E) p Q₀ ha.le).BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → ∀ n : ℕ, 2 ≤ n →
        let R := (Policy.mix (freezeWeights E) p).rule Q₀ ha.le
        let e := fun ω : ℕ → E => ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖
        ∫ ω, e ω ∂(Measure.infinitePi fun _ : ℕ => P) ≤
            √(∫ ω, e ω ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) ∧
          √(∫ ω, e ω ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) ≤ C * (√(Real.log n))⁻¹ := by
  obtain ⟨-, C, hC0, hC⟩ :=
    exists_uniform_centering_bound.{u, v, w} ha B L τ tendsto_freezeBudget
  refine ⟨C * (1 + √3), by positivity, ?_⟩
  intro E _ _ _ H₀ _ _ _ H _ _ _ p Q₀ _ Ψ c₀ T P _ S hΨ hB hT n hn R e
  have hn0 : 0 < n := by omega
  constructor
  · have hΦ : StronglyMeasurable fun y => c₀ + T (Ψ y) :=
      stronglyMeasurable_const.add (T.continuous.comp_stronglyMeasurable hΨ)
    have hB' (y : E) : ‖c₀ + T (Ψ y)‖ ≤ ‖c₀‖ + ‖T‖ * B :=
      (norm_add_le _ _).trans (add_le_add le_rfl ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg T))))
    have hm := withinBudget_freeze p Q₀ ha.le
    have he : MemLp e 2 (Measure.infinitePi fun _ : ℕ => P) := by
      refine MemLp.of_bound ?_ (2 * (‖c₀‖ + ‖T‖ * B) * ((a + freezeCount n) / √n))
        (ae_of_all _ fun ω => ?_)
      · exact ((((hΦ.integral_kernel (κ := R.opinion n)).sub
          (stronglyMeasurable_empiricalMean hΦ n)).comp_measurable
            (measurable_samplePrefix n)).const_smul _).norm.aestronglyMeasurable
      · rw [norm_norm]
        exact Mixture.norm_sqrt_centering_le _ ha.le hm hΦ hB' hn0 (samplePrefix n ω)
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := variance_nonneg e (Measure.infinitePi fun _ : ℕ => P)
    rw [variance_eq_sub he] at h1
    exact sub_nonneg.1 h1
  · refine (hC E H₀ H R _ Ψ c₀ T P (withinBudget_freeze p Q₀ ha.le) S hΨ hB hT n hn0).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (freeze_rate_le hn) hC0

end Rate

section Calibration

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}



theorem calibrated_freeze_refresh [StandardBorelSpace E] [Nonempty E] (ha : 0 < a) {Φ : E → H}
    {B : ℝ} (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    Calibrated ((Policy.mix (freezeWeights E) Policy.refresh).rule Q₀ ha.le) P Φ :=
  calibrated_refresh (freezeWeights E) Q₀ ha (withinBudget_freeze Policy.refresh Q₀ ha.le)
    tendsto_freezeBudget hΦ hB

 
theorem calibrated_freeze_of_finite [MeasurableSingletonClass E] [Fintype E] [Nonempty E]
    (p : Policy E) (ha : 0 < a) (Φ : E → H) :
    Calibrated ((Policy.mix (freezeWeights E) p).rule Q₀ ha.le) P Φ :=
  (Policy.mixture (freezeWeights E) p Q₀ ha.le).calibrated_of_finite ha
    (withinBudget_freeze p Q₀ ha.le) tendsto_freezeBudget Φ

end Calibration

end CovarianceLoss.Intervention
