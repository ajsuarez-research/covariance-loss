import CovarianceLoss.ContinuationLimit.ContrastLimit
import CovarianceLoss.ContinuationLimit.SequenceLimit
import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.Intervention.HuntLemma














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}



theorem condExp_workingLaw (R : HarmonicRule E a) (n : ℕ) {Z : (ℕ → E) → ℝ}
    (hZ : Integrable Z R.workingLaw) :
    R.workingLaw[Z | prefixFiltration E n] =ᵐ[R.workingLaw]
      fun ω => ∫ y, Z y ∂(R.specifiedContinuation n (samplePrefix n ω)) := by
  have h1 := condExp_ae_eq_integral_condDistrib_id (μ := R.workingLaw)
    (measurable_samplePrefix (E := E) n) hZ
  have h2 := ae_of_ae_map (measurable_samplePrefix (E := E) n).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix (E := E) n).aemeasurable
      aemeasurable_id).1 (R.specifiedContinuation_condDistrib n))
  filter_upwards [h1, h2] with ω h1 h2
  rw [← h2]
  exact h1





theorem ae_eventually_integral_abs_sub_le (R : HarmonicRule E a) {v : ∀ n, (Fin n → E) → ℝ}
    (hv : ∀ n, Measurable (v n)) {C : ℝ} (hC : ∀ n x, |v n x| ≤ C) {V : (ℕ → E) → ℝ}
    (hV : ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n => v n (samplePrefix n ω)) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂R.workingLaw, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k,
      ∫ y, |v (n + k) (Fin.append (samplePrefix n ω) (samplePrefix k y)) - V ω|
        ∂(continuation (R.future n) (samplePrefix n ω)) ≤ ε := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → (ℕ → E) → ℝ, w = fun n ω => v n (samplePrefix n ω) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → (ℕ → E) → ℝ,
    Z = fun n ω => ⨆ p : ℕ × ℕ, |w (n + p.1) ω - w (n + p.2) ω| := ⟨_, rfl⟩
  have hwm (n : ℕ) : Measurable (w n) := by
    rw [hw]
    exact (hv n).comp (measurable_samplePrefix n)
  have hwC (n : ℕ) (ω : ℕ → E) : |w n ω| ≤ C := by
    rw [hw]
    exact hC n _
  have h2 (m n : ℕ) (ω : ℕ → E) : |w m ω - w n ω| ≤ 2 * C := by
    have h3 := abs_sub (w m ω) (w n ω)
    linarith [hwC m ω, hwC n ω]
  have hbdd (n : ℕ) (ω : ℕ → E) :
      BddAbove (Set.range fun p : ℕ × ℕ => |w (n + p.1) ω - w (n + p.2) ω|) :=
    ⟨2 * C, by
      rintro _ ⟨p, rfl⟩
      exact h2 _ _ ω⟩
  have hle (n i j : ℕ) (ω : ℕ → E) : |w (n + i) ω - w (n + j) ω| ≤ Z n ω := by
    rw [hZ]
    exact le_ciSup (hbdd n ω) (i, j)
  have hZm (n : ℕ) : Measurable (Z n) := by
    rw [hZ]
    exact Measurable.iSup fun p => ((hwm _).sub (hwm _)).norm
  have hZ0 (n : ℕ) (ω : ℕ → E) : 0 ≤ Z n ω := (abs_nonneg _).trans (hle n 0 0 ω)
  have hZC (n : ℕ) (ω : ℕ → E) : Z n ω ≤ 2 * C := by
    rw [hZ]
    exact ciSup_le fun p => h2 _ _ ω
  have hZa (m n : ℕ) (h : m ≤ n) (ω : ℕ → E) : Z n ω ≤ Z m ω := by
    have h3 (i : ℕ) : n + i = m + (n - m + i) := by omega
    rw [show Z n ω = ⨆ p : ℕ × ℕ, |w (n + p.1) ω - w (n + p.2) ω| by rw [hZ]]
    refine ciSup_le fun p => ?_
    rw [h3 p.1, h3 p.2]
    exact hle m _ _ ω
  have hZt : ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
    filter_upwards [hV] with ω hω
    rw [Metric.tendsto_atTop] at hω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hω (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ0 n ω)]
    refine lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)
    rw [hZ]
    refine ciSup_le fun p => ?_
    have h3 := hN (n + p.1) (by omega)
    have h4 := hN (n + p.2) (by omega)
    rw [Real.dist_eq] at h3 h4
    have h5 := abs_sub_le (w (n + p.1) ω) (V ω) (w (n + p.2) ω)
    rw [abs_sub_comm (V ω)] at h5
    rw [hw] at h5 ⊢
    linarith
  have hi (n : ℕ) : Integrable (Z n) R.workingLaw :=
    Integrable.of_bound (hZm n).aestronglyMeasurable (2 * C) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hZ0 n ω)]
      exact hZC n ω)
  filter_upwards [hV, ae_all_iff.2 fun n => condExp_workingLaw R n (hi n),
    ae_tendsto_condExp_of_antitone (prefixFiltration E) hZm hZ0 hZC hZa hZt] with ω h3 h4 h5 ε hε
  filter_upwards [h5.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.1 h3) (ε / 2) (half_pos hε)] with n h6 h7 k
  have hjm (x : Fin n → E) : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  have hm := hjm (samplePrefix n ω)
  rw [h4 n, R.specifiedContinuation_apply, integral_map hm.aemeasurable
    (hZm n).aestronglyMeasurable] at h6
  have hj : Integrable (fun y => Z n (joinedPath (samplePrefix n ω) y))
      (continuation (R.future n) (samplePrefix n ω)) :=
    Integrable.of_bound ((hZm n).comp hm).aestronglyMeasurable (2 * C) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hZ0 n _)]
      exact hZC n _)
  have h8 (y : ℕ → E) :
      |v (n + k) (Fin.append (samplePrefix n ω) (samplePrefix k y)) - V ω| ≤
        Z n (joinedPath (samplePrefix n ω) y) + ε / 2 := by
    have h9 := hle n k 0 (joinedPath (samplePrefix n ω) y)
    rw [Real.dist_eq] at h7
    have h10 : w (n + k) (joinedPath (samplePrefix n ω) y) =
        v (n + k) (Fin.append (samplePrefix n ω) (samplePrefix k y)) := by
      rw [hw, ← HarmonicRule.prefix_joinedPath n k]
    have h11 : w (n + 0) (joinedPath (samplePrefix n ω) y) = v n (samplePrefix n ω) := by
      rw [Nat.add_zero, hw]
      exact congrArg (v n) (HarmonicRule.prefix_start n _ y)
    rw [h10, h11] at h9
    have h12 := abs_sub_le (v (n + k) (Fin.append (samplePrefix n ω) (samplePrefix k y)))
      (v n (samplePrefix n ω)) (V ω)
    linarith
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hj.add (integrable_const (ε / 2))) (ae_of_all _ h8)).trans ?_
  have h13 := integral_add hj (integrable_const (μ := continuation (R.future n) (samplePrefix n ω))
    (ε / 2))
  rw [integral_const, probReal_univ, one_smul] at h13
  refine h13.le.trans ?_
  linarith

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_smoothedVariance (R : HarmonicRule E a) {f : E → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) : Measurable (smoothedVariance R f n) := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → E) × E → ℝ, g = fun p => ∫ z, f z ∂(R.smoothing n p) :=
    ⟨_, rfl⟩
  have hgm : StronglyMeasurable g := by
    rw [hg]
    exact hf.stronglyMeasurable.integral_kernel (κ := R.smoothing n)
  have hgB (p : (Fin n → E) × E) : |g p| ≤ B := by
    rw [hg]
    exact abs_integral_le_of_abs_le hB
  have h1 : smoothedVariance R f n = fun x =>
      (∫ y, g (x, y) ^ 2 ∂(R.opinion n x)) - (∫ y, g (x, y) ∂(R.opinion n x)) ^ 2 := by
    funext x
    have h2 := variance_eq_sub (memLp_two_of_abs_le (q := R.opinion n x)
      (hgm.measurable.comp (measurable_prodMk_left (x := x))) fun y => hgB (x, y))
    rw [smoothedVariance]
    rw [hg] at h2 ⊢
    exact h2
  rw [h1]
  exact ((hgm.pow 2).integral_kernel_prod_right' (κ := R.opinion n)).measurable.sub
    ((hgm.integral_kernel_prod_right' (κ := R.opinion n)).measurable.pow_const 2)





theorem tendsto_wassersteinTwo_errorLaw_of_mean (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (x : ∀ n, Fin n → E) {V : ℝ} (hV0 : 0 ≤ V)
    (hVB : V ≤ B ^ 2) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k,
      ∫ y, |smoothedVariance R f (n + k) (Fin.append (x n) (samplePrefix k y)) - V|
        ∂(continuation (R.future n) (x n)) ≤ ε) :
    Tendsto (fun n => wassersteinTwo (errorLaw R f n n (x n)) (gaussianReal 0 V.toNNReal)) atTop
      (𝓝 0) := by
  refine tendsto_wassersteinTwo_errorLaw (a := fun _ => a) (fun _ => R) (fun _ => ha)
    hf.stronglyMeasurable (fun y => (Real.norm_eq_abs (f y)).trans_le (hB y)) (n := fun j => j)
    (m := fun j => j) x (fun j => by linarith)
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop) (tendsto_natCast_mul_inv_add a)
    (ν := gaussianReal 0 V.toNNReal) (v := fun t => t ^ 2 * V)
    (charFun_gaussianReal_toNNReal hV0) (fun t => mul_nonneg (sq_nonneg t) hV0) (fun t => by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left hVB (sq_nonneg t)) ?_
  intro t ε hε
  filter_upwards [h (ε / (t ^ 2 + 1)) (by positivity)] with n hn k
  have h8 (y : ℕ → E) : |smoothedVariance R (fun z => ⟪t, f z⟫) (n + k)
      (Fin.append (x n) (samplePrefix k y)) - t ^ 2 * V| =
      t ^ 2 * |smoothedVariance R f (n + k) (Fin.append (x n) (samplePrefix k y)) - V| := by
    have h9 : (fun z => ⟪t, f z⟫) = fun z => t * f z := by
      funext z
      simp [mul_comm]
    rw [h9, smoothedVariance_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)]
  simp only [h8]
  rw [integral_const_mul]
  calc t ^ 2 * _ ≤ t ^ 2 * (ε / (t ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left (hn k) (sq_nonneg t)
    _ ≤ (t ^ 2 + 1) * (ε / (t ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp





theorem ae_tendsto_wassersteinTwo_centredErrorLaw (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) {V : (ℕ → E) → ℝ}
    (hV : ∀ᵐ ω ∂R.workingLaw,
      Tendsto (fun n => smoothedVariance R f n (samplePrefix n ω)) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n (samplePrefix n ω)) (gaussianReal 0 (V ω).toNNReal))
      atTop (𝓝 0) := by
  have h2 (n : ℕ) (x : Fin n → E) : |smoothedVariance R f n x| ≤ B ^ 2 := by
    obtain ⟨h3, h4⟩ := smoothedVariance_mem R hf hB n x
    rwa [abs_of_nonneg h3]
  filter_upwards [hV,
    ae_eventually_integral_abs_sub_le R (measurable_smoothedVariance R hf hB) h2 hV] with ω h3 h4
  have h5 : 0 ≤ V ω := ge_of_tendsto h3 (Eventually.of_forall fun n =>
    (smoothedVariance_mem R hf hB n _).1)
  have h6 : V ω ≤ B ^ 2 := le_of_tendsto h3 (Eventually.of_forall fun n =>
    (smoothedVariance_mem R hf hB n _).2)
  refine (tendsto_wassersteinTwo_errorLaw_of_mean R ha hf hB (fun n => samplePrefix n ω) h5 h6
    h4).congr fun n => ?_
  rw [centredErrorLaw_terminalLaw R ha hf hB, errorLaw_self R hf.stronglyMeasurable]

end Rule

end CovarianceLoss.Intervention
