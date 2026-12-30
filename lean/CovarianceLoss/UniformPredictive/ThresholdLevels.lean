import CovarianceLoss.DistributionLimit.LevelPath
import CovarianceLoss.UniformPredictive.LevelChaining
import CovarianceLoss.UniformPredictive.LevelIndicator

















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval CovarianceLoss.DistributionLimit
open scoped unitInterval

section Function

variable {E : Type*} [MeasurableSpace E] (p : Measure E) (f : E → ℝ) (L : ℕ)

 
noncomputable def levelFunction (m : ℕ) (z : E) : ℝ := levelIndicator (p.map f) (m / L) (f z)

variable {f}

theorem isProbabilityMeasure_law [IsProbabilityMeasure p] (hf : Measurable f) :
    IsProbabilityMeasure (p.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

theorem measurable_levelFunction (hf : Measurable f) (m : ℕ) : Measurable (levelFunction p f L m) :=
  (measurable_levelIndicator _ _).comp hf

theorem levelFunction_zero (z : E) : levelFunction p f L 0 z = 0 := by
  rw [levelFunction, Nat.cast_zero, zero_div]
  exact levelIndicator_of_le_zero _ le_rfl _

variable [IsProbabilityMeasure p]

theorem levelFunction_nonneg (hf : Measurable f) (m : ℕ) (z : E) : 0 ≤ levelFunction p f L m z := by
  have : IsProbabilityMeasure (p.map f) := isProbabilityMeasure_law p hf
  exact levelIndicator_nonneg _ _ _

theorem levelFunction_le_one (hf : Measurable f) (m : ℕ) (z : E) : levelFunction p f L m z ≤ 1 := by
  have : IsProbabilityMeasure (p.map f) := isProbabilityMeasure_law p hf
  exact levelIndicator_le_one _ _ _

theorem abs_levelFunction_le (hf : Measurable f) (m : ℕ) (z : E) : |levelFunction p f L m z| ≤ 1 :=
  abs_le.2 ⟨by linarith [levelFunction_nonneg p L hf m z], levelFunction_le_one p L hf m z⟩

theorem levelFunction_mono (hf : Measurable f) (z : E) :
    Monotone fun m => levelFunction p f L m z := by
  have : IsProbabilityMeasure (p.map f) := isProbabilityMeasure_law p hf
  exact fun m m' h => levelIndicator_mono (p.map f) (f z)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg L))

theorem integrable_levelFunction (hf : Measurable f) (m : ℕ) (A : Measure E) [IsFiniteMeasure A] :
    Integrable (levelFunction p f L m) A :=
  .of_bound (measurable_levelFunction p L hf m).aestronglyMeasurable 1
    (ae_of_all _ (abs_levelFunction_le p L hf m))

theorem integral_levelFunction (hf : Measurable f) {m : ℕ} (hm : m ≤ L) :
    ∫ z, levelFunction p f L m z ∂p = m / L := by
  have : IsProbabilityMeasure (p.map f) := isProbabilityMeasure_law p hf
  have h1 := integral_map (μ := p) hf.aemeasurable
    (measurable_levelIndicator (p.map f) ((m : ℝ) / L)).aestronglyMeasurable
  rw [integral_levelIndicator _ (by positivity)
    (div_le_one_of_le₀ (Nat.cast_le.2 hm) (Nat.cast_nonneg L))] at h1
  exact h1.symm

theorem map_real_Iic (hf : Measurable f) (A : Measure E) (t : ℝ) :
    (A.map f).real (Iic t) = A.real {z | f z ≤ t} :=
  map_measureReal_apply hf measurableSet_Iic



theorem levelFunction_blockIndex (hL : 0 < L) (hf : Measurable f) (t : ℝ) (z : E) :
    levelFunction p f L (blockIndex L (featureLevel p f t)) z ≤
        {z | f z ≤ t}.indicator (fun _ => 1) z ∧
      {z | f z ≤ t}.indicator (fun _ => 1) z ≤
        levelFunction p f L (blockIndex L (featureLevel p f t) + 1) z := by
  have : IsProbabilityMeasure (p.map f) := isProbabilityMeasure_law p hf
  obtain ⟨m, hm⟩ : ∃ m, m = blockIndex L (featureLevel p f t) := ⟨_, rfl⟩
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hmL : m < L := hm ▸ (blockIndex_le L _).trans_lt (Nat.sub_lt hL one_pos)
  have h1 := gridPoint_blockIndex_mem hL (featureLevel p f t)
  rw [← hm, coe_gridPoint hmL.le] at h1
  have h2 : (featureLevel p f t : ℝ) = (p.map f).real (Iic t) := (map_real_Iic hf p t).symm
  rw [h2] at h1
  rw [← hm]
  constructor
  · exact levelIndicator_le_indicator (p.map f) ((div_lt_one hL').2 (Nat.cast_lt.2 hmL)) h1.1 (f z)
  · rcases (Nat.succ_le_of_lt hmL).eq_or_lt with h3 | h3
    · have h4 : ((m + 1 : ℕ) : ℝ) / L = 1 := by
        rw [← h3, div_self]
        positivity
      rw [levelFunction, h4, levelIndicator_of_one_le _ le_rfl]
      exact indicator_le_self' (fun _ _ => zero_le_one) z
    · refine indicator_le_levelIndicator (p.map f) (lt_of_le_of_ne ?_ fun h4 => ?_) (f z)
      · push_cast
        rw [add_div]
        exact h1.2
      · have h5 : m = ⌊(L : ℝ) * featureLevel p f t⌋₊ := by
          rw [hm, blockIndex]
          refine min_eq_left ?_
          by_contra h6
          have h7 : blockIndex L (featureLevel p f t) = L - 1 :=
            min_eq_right (not_le.1 h6).le
          rw [← hm] at h7
          omega
        rw [h2, h4, mul_div_cancel₀ _ hL'.ne', Nat.floor_natCast] at h5
        omega

end Function

section Values

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def levelValue (b : ℝ) (A p : Measure E) (f : E → ℝ) (L m : ℕ) : ℝ :=
  b * (∫ z, levelFunction p f L m z ∂A - m / L)

 
noncomputable def thresholdValue (b : ℝ) (A p : Measure E) (f : E → ℝ) (t : ℝ) : ℝ :=
  b * (A.real {z | f z ≤ t} - p.real {z | f z ≤ t})

variable {b : ℝ} {A p : Measure E} [IsProbabilityMeasure A] [IsProbabilityMeasure p] {f : E → ℝ}

omit [IsProbabilityMeasure A] [IsProbabilityMeasure p] in
theorem levelValue_zero (L : ℕ) : levelValue b A p f L 0 = 0 := by
  simp [levelValue, levelFunction_zero]

 
theorem abs_threshold_sub_level_le (hb : 0 ≤ b) (hf : Measurable f) {L : ℕ} (hL : 0 < L) (t : ℝ) :
    |thresholdValue b A p f t - levelValue b A p f L (blockIndex L (featureLevel p f t))| ≤
      |levelValue b A p f L (blockIndex L (featureLevel p f t) + 1) -
        levelValue b A p f L (blockIndex L (featureLevel p f t))| + b / L := by
  obtain ⟨m, hm⟩ : ∃ m, m = blockIndex L (featureLevel p f t) := ⟨_, rfl⟩
  have hmL : m < L := hm ▸ (blockIndex_le L _).trans_lt (Nat.sub_lt hL one_pos)
  have h1 := gridPoint_blockIndex_mem hL (featureLevel p f t)
  have h2 := fun z => levelFunction_blockIndex p L hL hf t z
  rw [← hm, coe_gridPoint hmL.le] at h1
  have h3 : (featureLevel p f t : ℝ) = p.real {z | f z ≤ t} := rfl
  rw [h3] at h1
  simp only [← hm] at h2 ⊢
  have hA : MeasurableSet {z | f z ≤ t} := measurableSet_le hf measurable_const
  have h4 : ∫ z, {z | f z ≤ t}.indicator (fun _ => (1 : ℝ)) z ∂A = A.real {z | f z ≤ t} := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have hi : Integrable ({z | f z ≤ t}.indicator fun _ => (1 : ℝ)) A :=
    (integrable_const 1).indicator hA
  have h5 := integral_mono (integrable_levelFunction p L hf m A) hi fun z => (h2 z).1
  have h6 := integral_mono hi (integrable_levelFunction p L hf (m + 1) A) fun z => (h2 z).2
  rw [h4] at h5 h6
  have h7 : ((m + 1 : ℕ) : ℝ) / L = m / L + 1 / L := by
    push_cast
    ring
  have h8 : thresholdValue b A p f t ≤ levelValue b A p f L (m + 1) + b / L := by
    have h9 := mul_le_mul_of_nonneg_left (by linarith [h1.1] : A.real {z | f z ≤ t} -
      p.real {z | f z ≤ t} ≤ (∫ z, levelFunction p f L (m + 1) z ∂A - ((m + 1 : ℕ) : ℝ) / L) +
        1 / L) hb
    refine h9.trans (le_of_eq ?_)
    rw [levelValue]
    ring
  have h9 : levelValue b A p f L m - b / L ≤ thresholdValue b A p f t := by
    have h10 := mul_le_mul_of_nonneg_left (by linarith [h1.2] :
      (∫ z, levelFunction p f L m z ∂A - (m : ℝ) / L) - 1 / L ≤
        A.real {z | f z ≤ t} - p.real {z | f z ≤ t}) hb
    refine le_trans (le_of_eq ?_) h10
    rw [levelValue]
    ring
  have h10 := le_abs_self (levelValue b A p f L (m + 1) - levelValue b A p f L m)
  have h11 := abs_nonneg (levelValue b A p f L (m + 1) - levelValue b A p f L m)
  rw [abs_le]
  constructor <;> linarith

end Values

 
structure LevelsWithin (V : ℕ → ℝ) (K J : ℕ) (w : ℝ) : Prop where
  start : ∀ m < K * 2 ^ J, |V m - V (roundDown J m)| ≤ w
  step : ∀ m < K * 2 ^ J, |V (m + 1) - V m| ≤ w
  block : ∀ l < K, |V ((l + 1) * 2 ^ J) - V (l * 2 ^ J)| ≤ w

namespace LevelsWithin

variable {V : ℕ → ℝ} {K J : ℕ} {w : ℝ}

 
theorem abs_sub_le (h : LevelsWithin V K J w) {m m' : ℕ} (hm : m ≤ m') (hm' : m' ≤ m + 2 ^ J)
    (hL : m' < K * 2 ^ J) : |V m' - V m| ≤ 3 * w := by
  have h1 := h.start m' hL
  have h2 := h.start m (hm.trans_lt hL)
  have hw : 0 ≤ w := (abs_nonneg _).trans h1
  have h3 : m / 2 ^ J ≤ m' / 2 ^ J := Nat.div_le_div_right hm
  have h4 : m' / 2 ^ J ≤ m / 2 ^ J + 1 := by
    rw [← Nat.add_div_right m (by positivity : 0 < 2 ^ J)]
    exact Nat.div_le_div_right hm'
  have h5 : |V (roundDown J m') - V (roundDown J m)| ≤ w := by
    rcases h3.eq_or_lt with h6 | h6
    · rw [roundDown, roundDown, h6, sub_self, abs_zero]
      exact hw
    · have h7 : m' / 2 ^ J = m / 2 ^ J + 1 := le_antisymm h4 h6
      rw [roundDown, roundDown, h7]
      refine h.block _ (Nat.div_lt_of_lt_mul ?_)
      rw [mul_comm]
      exact hm.trans_lt hL
  rw [abs_le] at h1 h2 h5 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]

end LevelsWithin

 
theorem blockIndex_le_add {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) {u v : I}
    (huv : (v : ℝ) - u ≤ 1 / (2 * K)) :
    blockIndex (K * 2 ^ J) v ≤ blockIndex (K * 2 ^ J) u + 2 ^ J := by
  have hL : (0 : ℝ) < (K * 2 ^ J : ℕ) := by positivity
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  by_cases h1 : ⌊((K * 2 ^ J : ℕ) : ℝ) * u⌋₊ ≤ K * 2 ^ J - 1
  · have h2 : blockIndex (K * 2 ^ J) u = ⌊((K * 2 ^ J : ℕ) : ℝ) * u⌋₊ := min_eq_left h1
    have h3 : blockIndex (K * 2 ^ J) v ≤ ⌊((K * 2 ^ J : ℕ) : ℝ) * v⌋₊ := min_le_left _ _
    have h4 := Nat.lt_floor_add_one (((K * 2 ^ J : ℕ) : ℝ) * u)
    have h5 : (2 : ℝ) ^ J = 2 ^ (J - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hJ]
    have h6 : ((K * 2 ^ J : ℕ) : ℝ) * v ≤ ((K * 2 ^ J : ℕ) : ℝ) * u + 2 ^ (J - 1) := by
      have h7 := mul_le_mul_of_nonneg_left huv hL.le
      have h8 : ((K * 2 ^ J : ℕ) : ℝ) * (1 / (2 * K)) = 2 ^ (J - 1) := by
        push_cast
        rw [h5]
        field_simp
      rw [h8, mul_sub] at h7
      linarith
    have h7 : (⌊((K * 2 ^ J : ℕ) : ℝ) * v⌋₊ : ℝ) ≤ ((K * 2 ^ J : ℕ) : ℝ) * v :=
      Nat.floor_le (mul_nonneg hL.le v.2.1)
    have h8 : (⌊((K * 2 ^ J : ℕ) : ℝ) * v⌋₊ : ℝ) <
        ⌊((K * 2 ^ J : ℕ) : ℝ) * u⌋₊ + 1 + 2 ^ (J - 1) := by
      linarith
    have h9 : ⌊((K * 2 ^ J : ℕ) : ℝ) * v⌋₊ < ⌊((K * 2 ^ J : ℕ) : ℝ) * u⌋₊ + 1 + 2 ^ (J - 1) := by
      exact_mod_cast h8
    have h10 : 2 ^ J = 2 ^ (J - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hJ]
    have h11 : 1 ≤ 2 ^ (J - 1) := Nat.one_le_two_pow
    omega
  · have h2 : blockIndex (K * 2 ^ J) u = K * 2 ^ J - 1 := min_eq_right (not_le.1 h1).le
    rw [h2]
    exact (blockIndex_le _ v).trans (Nat.le_add_right _ _)

section Modulus

variable {E : Type*} [MeasurableSpace E] {b w : ℝ} {A p : Measure E} [IsProbabilityMeasure A]
  [IsProbabilityMeasure p] {f : E → ℝ} {K J : ℕ}

namespace LevelsWithin

 
theorem abs_threshold_sub_le (h : LevelsWithin (levelValue b A p f (K * 2 ^ J)) K J w)
    (hK : 0 < K) (hJ : 0 < J) (hb : 0 ≤ b) (hf : Measurable f) {s t : ℝ}
    (hst : |p.real {z | f z ≤ s} - p.real {z | f z ≤ t}| ≤ 1 / (2 * K)) :
    |thresholdValue b A p f s - thresholdValue b A p f t| ≤
      5 * w + 2 * (b / (K * 2 ^ J : ℕ)) := by
  have hL : 0 < K * 2 ^ J := by positivity
  have key (r : ℝ) : |thresholdValue b A p f r - levelValue b A p f (K * 2 ^ J)
      (blockIndex (K * 2 ^ J) (featureLevel p f r))| ≤ w + b / (K * 2 ^ J : ℕ) :=
    (abs_threshold_sub_level_le hb hf hL r).trans (add_le_add
      (h.step _ ((blockIndex_le _ _).trans_lt (Nat.sub_lt hL one_pos))) le_rfl)
  have hlev {r r' : ℝ} (hr : p.real {z | f z ≤ r} ≤ p.real {z | f z ≤ r'})
      (hr' : p.real {z | f z ≤ r'} - p.real {z | f z ≤ r} ≤ 1 / (2 * K)) :
      |levelValue b A p f (K * 2 ^ J) (blockIndex (K * 2 ^ J) (featureLevel p f r')) -
        levelValue b A p f (K * 2 ^ J) (blockIndex (K * 2 ^ J) (featureLevel p f r))| ≤ 3 * w := by
    refine h.abs_sub_le ?_ (blockIndex_le_add hK hJ hr')
      ((blockIndex_le _ _).trans_lt (Nat.sub_lt hL one_pos))
    exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)))
  have h1 := key s
  have h2 := key t
  have h3 : |levelValue b A p f (K * 2 ^ J) (blockIndex (K * 2 ^ J) (featureLevel p f s)) -
      levelValue b A p f (K * 2 ^ J) (blockIndex (K * 2 ^ J) (featureLevel p f t))| ≤ 3 * w := by
    rcases le_total (p.real {z | f z ≤ t}) (p.real {z | f z ≤ s}) with h4 | h4
    · exact hlev h4 ((le_abs_self _).trans hst)
    · rw [abs_sub_comm]
      rw [abs_sub_comm] at hst
      exact hlev h4 ((le_abs_self _).trans hst)
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

 
theorem abs_threshold_le (h : LevelsWithin (levelValue b A p f (1 * 2 ^ J)) 1 J w) (hb : 0 ≤ b)
    (hf : Measurable f) (t : ℝ) : |thresholdValue b A p f t| ≤ 2 * w + b / 2 ^ J := by
  have hL : 0 < 1 * 2 ^ J := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = blockIndex (1 * 2 ^ J) (featureLevel p f t) := ⟨_, rfl⟩
  have hmL : m < 1 * 2 ^ J := hm ▸ (blockIndex_le _ _).trans_lt (Nat.sub_lt hL one_pos)
  have h1 := abs_threshold_sub_level_le (A := A) (p := p) hb hf hL t
  rw [← hm] at h1
  have h2 := h.step m hmL
  have h3 := h.start m hmL
  have h4 : roundDown J m = 0 := by
    rw [roundDown, Nat.div_eq_of_lt (by simpa using hmL), zero_mul]
  have h5 : ((1 * 2 ^ J : ℕ) : ℝ) = 2 ^ J := by
    push_cast
    ring
  rw [h4, levelValue_zero, sub_zero] at h3
  rw [h5] at h1
  have h6 := abs_sub_abs_le_abs_sub (thresholdValue b A p f t) (levelValue b A p f (1 * 2 ^ J) m)
  linarith

end LevelsWithin

end Modulus

end CovarianceLoss.UniformPredictive
