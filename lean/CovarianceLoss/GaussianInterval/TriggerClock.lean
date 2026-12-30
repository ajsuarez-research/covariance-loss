import CovarianceLoss.GaussianInterval.TriggerLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath HarmonicRule
open scoped ENNReal NNReal Topology

universe u

section Joined

variable {E : Type u} {β : Type*} {S : ∀ n, Set (Fin n → E)} {Ψ : ∀ n, (Fin n → E) → β} {n : ℕ}
  (x : Fin n → E)

theorem joinedHistory_zero (p : ℕ → E) : joinedHistory x 0 p = x :=
  (congrArg (Fin.append x) (funext fun i => i.elim0)).trans ((Fin.append_elim0 x).trans rfl)

theorem joinedHistory_succ (K : ℕ) (p : ℕ → E) :
    joinedHistory x (K + 1) p = Fin.snoc (α := fun _ => E) (joinedHistory x K p) (p K) := by
  have h : (fun i : Fin (K + 1) => p i) = Fin.snoc (α := fun _ => E) (fun i : Fin K => p i) (p K) :=
    funext fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl
  rw [joinedHistory, h]
  exact Fin.append_snoc _ _ _

variable {x} {K : ℕ} {p : ℕ → E}

theorem stopAt_joinedHistory_succ_of_mem (h : joinedHistory x K p ∈ stoppedBy S (n + K)) :
    stopAt S Ψ (n + (K + 1)) (joinedHistory x (K + 1) p) =
      stopAt S Ψ (n + K) (joinedHistory x K p) := by
  rw [joinedHistory_succ]
  exact stopAt_snoc_of_mem h _

theorem stopAt_joinedHistory_succ_of_notMem (h : joinedHistory x K p ∉ stoppedBy S (n + K)) :
    stopAt S Ψ (n + (K + 1)) (joinedHistory x (K + 1) p) =
      Ψ (n + (K + 1)) (joinedHistory x (K + 1) p) := by
  rw [joinedHistory_succ]
  exact stopAt_snoc_of_notMem h _

 
theorem stopAt_of_mem {q : β → Prop} (h : ∀ m, ∀ x ∈ S m, q (Ψ m x)) :
    ∀ (m : ℕ) (x : Fin m → E), x ∈ stoppedBy S m → q (stopAt S Ψ m x)
  | 0, x, hx => h 0 x hx
  | m + 1, x, hx => by
    rw [stopAt]
    split_ifs with h1
    · exact stopAt_of_mem h m _ h1
    · exact h (m + 1) x (hx.resolve_left h1)

end Joined

section Clock

variable {E : Type u} (A : Set E) [DecidablePred (· ∈ A)] (k : ℕ)



noncomputable def liveLength (m : ℕ) (x : Fin m → E) : ℕ :=
  stopAt (visited A k) (fun m _ => m) m x

variable {A k}

theorem liveLength_le (m : ℕ) (x : Fin m → E) : liveLength A k m x ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [liveLength, stopAt]
    split_ifs
    · exact (ih _).trans m.le_succ
    · exact le_rfl

theorem liveLength_of_lt {m : ℕ} {x : Fin m → E} (h : hitCount A x < k) :
    liveLength A k m x = m :=
  stopAt_of_notMem (notMem_stoppedBy_visited.2 h)

 
theorem stopAt_hitCount_of_mem {m : ℕ} {x : Fin m → E} (h : x ∈ stoppedBy (visited A k) m) :
    stopAt (visited A k) (fun _ x => hitCount A x) m x = k :=
  le_antisymm (stopAt_visited_induction (p := fun j : ℕ => j ≤ k) (fun _ _ h => h) m x)
    (stopAt_of_mem (q := fun j : ℕ => k ≤ j) (fun _ _ h => h) m x h)

variable {n : ℕ} {x : Fin n → E}

theorem liveLength_joinedHistory_mono (p : ℕ → E) (K : ℕ) :
    liveLength A k (n + K) (joinedHistory x K p) ≤
      liveLength A k (n + (K + 1)) (joinedHistory x (K + 1) p) := by
  by_cases h : joinedHistory x K p ∈ stoppedBy (visited A k) (n + K)
  · exact (stopAt_joinedHistory_succ_of_mem (Ψ := fun m _ => m) h).ge
  · have h1 : liveLength A k (n + (K + 1)) (joinedHistory x (K + 1) p) = n + (K + 1) :=
      stopAt_joinedHistory_succ_of_notMem (Ψ := fun m _ => m) h
    rw [h1]
    exact (liveLength_le _ _).trans (Nat.le_succ _)

theorem le_liveLength_joinedHistory (hx : hitCount A x < k) (p : ℕ → E) (K : ℕ) :
    n ≤ liveLength A k (n + K) (joinedHistory x K p) := by
  induction K with
  | zero =>
    rw [joinedHistory_zero]
    exact (liveLength_of_lt hx).ge
  | succ K ih => exact ih.trans (liveLength_joinedHistory_mono p K)

variable (A k)

 
noncomputable def clockRatio (a : ℝ) (x : Fin n → E) (K : ℕ) (p : ℕ → E) : ℝ :=
  (a + n) / (a + liveLength A k (n + K) (joinedHistory x K p))

 
noncomputable def terminalClock (a : ℝ) (x : Fin n → E) (p : ℕ → E) : ℝ :=
  ⨅ K, clockRatio A k a x K p

variable {A k} {a : ℝ}

theorem clockRatio_nonneg (ha : 0 < a) (K : ℕ) (p : ℕ → E) : 0 ≤ clockRatio A k a x K p := by
  unfold clockRatio
  positivity

theorem clockRatio_le_one (ha : 0 < a) (hx : hitCount A x < k) (K : ℕ) (p : ℕ → E) :
    clockRatio A k a x K p ≤ 1 := by
  have h : (n : ℝ) ≤ liveLength A k (n + K) (joinedHistory x K p) := by
    exact_mod_cast le_liveLength_joinedHistory hx p K
  exact (div_le_one (by positivity)).2 (by linarith)

theorem antitone_clockRatio (ha : 0 < a) (p : ℕ → E) :
    Antitone fun K => clockRatio A k a x K p := by
  refine antitone_nat_of_succ_le fun K => ?_
  have h : (liveLength A k (n + K) (joinedHistory x K p) : ℝ) ≤
      liveLength A k (n + (K + 1)) (joinedHistory x (K + 1) p) := by
    exact_mod_cast liveLength_joinedHistory_mono p K
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem tendsto_clockRatio (ha : 0 < a) (p : ℕ → E) :
    Tendsto (fun K => clockRatio A k a x K p) atTop (𝓝 (terminalClock A k a x p)) :=
  tendsto_atTop_ciInf (antitone_clockRatio ha p)
    ⟨0, by rintro _ ⟨K, rfl⟩; exact clockRatio_nonneg ha K p⟩

theorem terminalClock_mem (ha : 0 < a) (hx : hitCount A x < k) (p : ℕ → E) :
    terminalClock A k a x p ∈ Icc (0 : ℝ) 1 :=
  ⟨ge_of_tendsto' (tendsto_clockRatio ha p) fun K => clockRatio_nonneg ha K p,
    le_of_tendsto' (tendsto_clockRatio ha p) fun K => clockRatio_le_one ha hx K p⟩

 
theorem abs_clockWeight_sub_pow_le (ha : 0 < a) (hx : hitCount A x < k) {η : ℝ} (hη : 0 ≤ η)
    (r K : ℕ) (p : ℕ → E) :
    |clockWeight r
        (η + stopAt (visited A k) (fun _ x => hitCount A x) (n + K) (joinedHistory x K p))
        (a + n) (a + liveLength A k (n + K) (joinedHistory x K p)) -
      (ascPochhammer ℝ r).eval (η + k) * clockRatio A k a x K p ^ r| ≤
        (ascPochhammer ℝ r).eval (η + k) * (r ^ 2 / (a + n) + (a + n) / (a + (n + K : ℕ))) := by
  have hN : 0 < a + n := by positivity
  have hC : 0 ≤ (ascPochhammer ℝ r).eval (η + k) := rising_nonneg r (by positivity)
  have hlen : (a + n) ≤ a + liveLength A k (n + K) (joinedHistory x K p) := by
    have h : (n : ℝ) ≤ liveLength A k (n + K) (joinedHistory x K p) := by
      exact_mod_cast le_liveLength_joinedHistory hx p K
    linarith
  have hlast : 0 ≤ (a + n) / (a + (n + K : ℕ)) := by positivity
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [clockWeight, ascPochhammer_zero, Polynomial.eval_one, pow_zero, div_one, mul_one,
      sub_self, abs_zero]
    positivity
  by_cases h : joinedHistory x K p ∈ stoppedBy (visited A k) (n + K)
  · rw [stopAt_hitCount_of_mem h, clockWeight, ← mul_sub, abs_mul, abs_of_nonneg hC]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact (abs_rising_ratio_sub_pow_le hN hlen r).trans (le_add_of_nonneg_right hlast)
  · have h1 : liveLength A k (n + K) (joinedHistory x K p) = n + K := stopAt_of_notMem h
    rw [clockRatio, h1]
    rw [h1] at hlen
    set I := stopAt (visited A k) (fun _ x => hitCount A x) (n + K) (joinedHistory x K p) with hI
    have h2 : (I : ℝ) ≤ k := by
      exact_mod_cast stopAt_visited_induction (p := fun j : ℕ => j ≤ k) (fun _ _ h => h) (n + K)
        (joinedHistory x K p)
    set T : ℝ := a + ((n + K : ℕ) : ℝ) with hT
    have hT0 : 0 < T := hN.trans_le hlen
    have h3 : clockWeight r (η + I) (a + n) T ≤
        (ascPochhammer ℝ r).eval (η + k) * ((a + n) / T) :=
      mul_le_mul (rising_mono r (by positivity) (by linarith)) (rising_ratio_le hN hlen hr)
        (div_nonneg (rising_nonneg r hN.le) (rising_nonneg r hT0.le)) hC
    have h4 : 0 ≤ clockWeight r (η + I) (a + n) T :=
      clockWeight_nonneg (by positivity) hN.le hT0.le
    have h5 : ((a + n) / T) ^ r ≤ (a + n) / T :=
      pow_le_of_le_one (by positivity) ((div_le_one hT0).2 hlen) hr
    have h6 : 0 ≤ (ascPochhammer ℝ r).eval (η + k) * ((a + n) / T) ^ r := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 hC
    have h8 : 0 ≤ (ascPochhammer ℝ r).eval (η + k) * ((r : ℝ) ^ 2 / (a + n)) := by positivity
    rw [mul_add, abs_le]
    constructor <;> linarith

variable [MeasurableSpace E]

theorem measurable_liveLength (hA : MeasurableSet A) (m : ℕ) : Measurable (liveLength A k m) :=
  measurable_stopAt (measurableSet_visited hA k) (fun _ => measurable_const) m

theorem measurable_joinedHistory (x : Fin n → E) (K : ℕ) :
    Measurable (joinedHistory x K : (ℕ → E) → Fin (n + K) → E) :=
  (measurable_fin_append n K).comp (measurable_const.prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)))

theorem measurable_clockRatio (hA : MeasurableSet A) (a : ℝ) (x : Fin n → E) (K : ℕ) :
    Measurable (clockRatio A k a x K) := by
  have h : Measurable fun p : ℕ → E => (liveLength A k (n + K) (joinedHistory x K p) : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_liveLength hA (n + K)).comp (measurable_joinedHistory x K))
  exact measurable_const.div (h.const_add a)

theorem measurable_terminalClock (hA : MeasurableSet A) (ha : 0 < a) (x : Fin n → E) :
    Measurable (terminalClock A k a x) :=
  measurable_of_tendsto_metrizable (fun K => measurable_clockRatio hA a x K)
    (tendsto_pi_nhds.2 fun p => tendsto_clockRatio ha p)

end Clock

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {f : E → ℝ} {B : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E}
  [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {k : ℕ}

omit [Nonempty E] in
 
theorem stopAt_triggerTest_eq (θ φ v c : ℝ) (r : ℕ) {n : ℕ} (x : Fin n → E) (K : ℕ) (p : ℕ → E) :
    stopAt (visited A k) (triggerTest Q₀ ha A f θ φ v c r n) (n + K) (joinedHistory x K p) =
      clockWeight r (a * Q₀.real A +
          stopAt (visited A k) (fun _ x => hitCount A x) (n + K) (joinedHistory x K p))
        (a + n) (a + liveLength A k (n + K) (joinedHistory x K p)) *
      (Real.exp (-(θ ^ 2 / 2 * v * clockRatio A k a x K p)) *
        Real.sin (θ * (√n * (pathMean ((triggerRule Q₀ ha hA k).future n) f x K p - c)) + φ)) := by
  set z := joinedHistory x K p with hz
  have h1 : pathMean ((triggerRule Q₀ ha hA k).future n) f x K p =
      stopAt (visited A k) ((polyaRule Q₀ ha).predictiveMean f) (n + K) z :=
    (polyaRule Q₀ ha).freeze_predictiveMean (measurableSet_visited hA k) ha.le f (n + K) z
  have h2 := stopAt_comp (S := visited A k)
    (Ψ := fun m x => (hitCount A x, m, (polyaRule Q₀ ha).predictiveMean f m x))
    (fun t : ℕ × ℕ × ℝ => clockWeight r (a * Q₀.real A + t.1) (a + n) (a + t.2.1) *
      (Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + t.2.1)))) *
        Real.sin (θ * (√n * (t.2.2 - c)) + φ))) (n + K) z
  rw [stopAt_prodMk, stopAt_prodMk] at h2
  rw [h1]
  exact h2

 
theorem abs_integral_clockRatio_sub_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hη : 0 < a * Q₀.real A) (θ φ : ℝ) {v : ℝ} (hv : 0 ≤ v) (r : ℕ) {n : ℕ} {x : Fin n → E}
    (hx : hitCount A x < k) (K : ℕ) :
    |∫ p, clockRatio A k a x K p ^ r * (Real.exp (-(θ ^ 2 / 2 * v * clockRatio A k a x K p)) *
          Real.sin (θ * (√n * (pathMean ((triggerRule Q₀ ha hA k).future n) f x K p -
            (triggerRule Q₀ ha hA k).predictiveMean f n x)) + φ))
        ∂(continuation ((triggerRule Q₀ ha hA k).future n) x) -
      (ascPochhammer ℝ r).eval (a * Q₀.real A + hitCount A x) /
        (ascPochhammer ℝ r).eval (a * Q₀.real A + k) *
          (Real.exp (-(θ ^ 2 / 2 * v)) * Real.sin φ)| ≤
      triggerBound a θ v B |Var[f; (triggerRule Q₀ ha hA k).opinion n x] - v| r n +
        (r ^ 2 / (a + n) + (a + n) / (a + (n + K : ℕ))) := by
  set T := triggerRule Q₀ ha hA k with hT
  set c := T.predictiveMean f n x with hc
  set μ := continuation (T.future n) x with hμ
  set C := (ascPochhammer ℝ r).eval (a * Q₀.real A + k) with hC
  have hC0 : 0 < C := ascPochhammer_pos r _ (by positivity)
  set W : (ℕ → E) → ℝ := fun p => Real.exp (-(θ ^ 2 / 2 * v * clockRatio A k a x K p)) *
    Real.sin (θ * (√n * (pathMean (T.future n) f x K p - c)) + φ) with hW
  have hum : Measurable (clockRatio A k a x K) := measurable_clockRatio hA a x K
  have hmm : Measurable (pathMean (T.future n) f x K) :=
    ((T.measurable_predictiveMean hf (n + K)).comp (measurable_joinedHistory x K))
  have hWm : Measurable W :=
    ((Real.measurable_exp.comp (hum.const_mul _).neg)).mul
      (Real.measurable_sin.comp ((((hmm.sub_const c).const_mul _).const_mul θ).add_const φ))
  have hW1 (p : ℕ → E) : |W p| ≤ 1 := by
    have h0 := clockRatio_nonneg (A := A) (k := k) (x := x) ha K p
    rw [hW, abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by positivity)))).trans (Real.abs_sin_le_one _)
  have hu1 (p : ℕ → E) : |clockRatio A k a x K p ^ r * W p| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (clockRatio_nonneg ha K p) r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (clockRatio_nonneg ha K p)
      (clockRatio_le_one ha hx K p))).trans (hW1 p)
  set F : (ℕ → E) → ℝ := fun p => stopAt (visited A k) (triggerTest Q₀ ha A f θ φ v c r n) (n + K)
    (joinedHistory x K p) with hF
  have hFm : Measurable F := (measurable_stopAt (measurableSet_visited hA k)
    (measurable_triggerTest Q₀ ha hA hf θ φ v c r n) (n + K)).comp (measurable_joinedHistory x K)
  have hFi : Integrable F μ :=
    integrable_of_abs_le hFm fun p => abs_stopAt_triggerTest_le Q₀ ha θ φ hv c r n _ _
  have hGi : Integrable (fun p => clockRatio A k a x K p ^ r * W p) μ :=
    integrable_of_abs_le ((hum.pow_const r).mul hWm) hu1
  have h1 := abs_integral_triggerTest_sub_le Q₀ ha hA hf hB hη θ φ hv r hx K
  rw [← hT, ← hc, ← hμ, ← hC] at h1
  have h2 : |∫ p, F p ∂μ - C * ∫ p, clockRatio A k a x K p ^ r * W p ∂μ| ≤
      C * (r ^ 2 / (a + n) + (a + n) / (a + (n + K : ℕ))) := by
    rw [← integral_const_mul, ← integral_sub hFi (hGi.const_mul C)]
    refine abs_integral_le_of_abs_le fun p => ?_
    have h3 : F p - C * (clockRatio A k a x K p ^ r * W p) =
        (clockWeight r (a * Q₀.real A +
          stopAt (visited A k) (fun _ x => hitCount A x) (n + K) (joinedHistory x K p))
            (a + n) (a + liveLength A k (n + K) (joinedHistory x K p)) -
          C * clockRatio A k a x K p ^ r) * W p := by
      rw [hF]
      simp only []
      rw [stopAt_triggerTest_eq Q₀ ha hA θ φ v c r x K p]
      ring
    rw [h3, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hW1 p)).trans
      (abs_clockWeight_sub_pow_le ha hx (by positivity) r K p)
  set Ci := (ascPochhammer ℝ r).eval (a * Q₀.real A + hitCount A x) with hCi
  set w := Real.exp (-(θ ^ 2 / 2 * v)) * Real.sin φ with hw
  set I := ∫ p, clockRatio A k a x K p ^ r * W p ∂μ with hI
  have h4 : |C * I - Ci * w| ≤
      C * (triggerBound a θ v B |Var[f; T.opinion n x] - v| r n +
        (r ^ 2 / (a + n) + (a + n) / (a + (n + K : ℕ)))) := by
    have h5 : C * I - Ci * w = -(∫ p, F p ∂μ - C * I) + (∫ p, F p ∂μ - Ci * w) := by ring
    rw [h5, mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have h5 : C * I - Ci * w = C * (I - Ci / C * w) := by
    field_simp
  rw [h5, abs_mul, abs_of_pos hC0] at h4
  exact le_of_mul_le_mul_left h4 hC0

 
theorem abs_integral_terminalClock_sub_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hη : 0 < a * Q₀.real A) (θ φ : ℝ) {v : ℝ} (hv : 0 ≤ v) (r : ℕ) {n : ℕ} {x : Fin n → E}
    (hx : hitCount A x < k) :
    |∫ p, terminalClock A k a x p ^ r * (Real.exp (-(θ ^ 2 / 2 * v * terminalClock A k a x p)) *
          Real.sin (θ * (√n * (pathTerminal ((triggerRule Q₀ ha hA k).future n) f x p -
            (triggerRule Q₀ ha hA k).predictiveMean f n x)) + φ))
        ∂(continuation ((triggerRule Q₀ ha hA k).future n) x) -
      (ascPochhammer ℝ r).eval (a * Q₀.real A + hitCount A x) /
        (ascPochhammer ℝ r).eval (a * Q₀.real A + k) *
          (Real.exp (-(θ ^ 2 / 2 * v)) * Real.sin φ)| ≤
      triggerBound a θ v B |Var[f; (triggerRule Q₀ ha hA k).opinion n x] - v| r n +
        r ^ 2 / (a + n) := by
  set T := triggerRule Q₀ ha hA k with hT
  set c := T.predictiveMean f n x with hc
  set μ := continuation (T.future n) x with hμ
  have hae : ∀ᵐ p ∂μ, Tendsto (fun K => pathMean (T.future n) f x K p) atTop
      (𝓝 (pathTerminal (T.future n) f x p)) :=
    (T.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf hB x
  have h1 : Tendsto (fun K => ∫ p, clockRatio A k a x K p ^ r *
      (Real.exp (-(θ ^ 2 / 2 * v * clockRatio A k a x K p)) *
        Real.sin (θ * (√n * (pathMean (T.future n) f x K p - c)) + φ)) ∂μ) atTop
      (𝓝 (∫ p, terminalClock A k a x p ^ r *
        (Real.exp (-(θ ^ 2 / 2 * v * terminalClock A k a x p)) *
          Real.sin (θ * (√n * (pathTerminal (T.future n) f x p - c)) + φ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K => ?_)
      (integrable_const _) (fun K => ae_of_all _ fun p => ?_) ?_
    · have hum : Measurable (clockRatio A k a x K) := measurable_clockRatio hA a x K
      have hmm : Measurable (pathMean (T.future n) f x K) :=
        ((T.measurable_predictiveMean hf (n + K)).comp (measurable_joinedHistory x K))
      exact ((hum.pow_const r).mul (((Real.measurable_exp.comp (hum.const_mul _).neg)).mul
        (Real.measurable_sin.comp ((((hmm.sub_const c).const_mul _).const_mul
          θ).add_const φ)))).aestronglyMeasurable
    · have h0 := clockRatio_nonneg (A := A) (k := k) (x := x) ha K p
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 r), abs_mul, Real.abs_exp]
      refine (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ h0 (clockRatio_le_one ha hx K p))).trans ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (by positivity)))).trans (Real.abs_sin_le_one _)
    · filter_upwards [hae] with p hp
      have h2 := tendsto_clockRatio (A := A) (k := k) (x := x) ha p
      exact (h2.pow r).mul (((Real.continuous_exp.tendsto _).comp (h2.const_mul _).neg).mul
        ((Real.continuous_sin.tendsto _).comp
          ((((hp.sub_const c).const_mul (√(n : ℝ))).const_mul θ).add_const φ)))
  have h2 : Tendsto (fun K : ℕ => (a + n) / (a + ((n + K : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K n)
        tendsto_id)))
  have h3 := ((h2.const_add ((r : ℝ) ^ 2 / (a + n))).const_add
    (triggerBound a θ v B |Var[f; T.opinion n x] - v| r n))
  rw [add_zero] at h3
  exact le_of_tendsto_of_tendsto' (h1.sub_const _).abs h3 fun K =>
    abs_integral_clockRatio_sub_le Q₀ ha hA hf hB hη θ φ hv r hx K

end HarmonicRule

end CovarianceLoss.GaussianInterval
