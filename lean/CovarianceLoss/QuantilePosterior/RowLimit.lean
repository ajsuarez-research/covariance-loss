import CovarianceLoss.GaussianInterval.FunctionalLimit
import CovarianceLoss.GaussianInterval.LindebergRows
import CovarianceLoss.QuantilePosterior.PathCriterion
import CovarianceLoss.QuantilePosterior.UniformConvergence
















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Covariance

private theorem mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb



noncomputable def rankCov (x : Ω → Path) (P : Measure Ω) (u v : I) : ℝ :=
  ∫ ω, x ω u * x ω v ∂P - u * v

variable [IsProbabilityMeasure P] {ι : Type*} {h : ι → Ω → Path}

theorem RankPaths.integrable_mul (H : RankPaths h P) (i : ι) (u v : I) :
    Integrable (fun ω => h i ω u * h i ω v) P :=
  Integrable.of_bound ((H.measurable_apply i u).mul (H.measurable_apply i v)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (H.mem_Icc i ω u).1 (H.mem_Icc i ω v).1)]
      exact mul_le_one_of_le (H.mem_Icc i ω u).2 (H.mem_Icc i ω v).1 (H.mem_Icc i ω v).2)

theorem RankPaths.abs_rankCov_le (H : RankPaths h P) (i : ι) (u v : I) :
    |rankCov (h i) P u v| ≤ 1 := by
  have h0 : 0 ≤ ∫ ω, h i ω u * h i ω v ∂P :=
    integral_nonneg fun ω => mul_nonneg (H.mem_Icc i ω u).1 (H.mem_Icc i ω v).1
  have h1 : ∫ ω, h i ω u * h i ω v ∂P ≤ 1 := by
    refine (integral_mono (H.integrable_mul i u v) (integrable_const (1 : ℝ)) fun ω =>
      mul_le_one_of_le (H.mem_Icc i ω u).2 (H.mem_Icc i ω v).1 (H.mem_Icc i ω v).2).trans ?_
    simp
  have h2 : 0 ≤ (u : ℝ) * v := mul_nonneg u.2.1 v.2.1
  have h3 : (u : ℝ) * v ≤ 1 := mul_le_one_of_le u.2.2 v.2.1 v.2.2
  rw [rankCov, abs_le]
  constructor <;> linarith

theorem RankPaths.integral_sub_mul_sub (H : RankPaths h P) (i : ι) (u v : I) :
    ∫ ω, ((u : ℝ) - h i ω u) * ((v : ℝ) - h i ω v) ∂P = rankCov (h i) P u v := by
  have h1 : (fun ω => ((u : ℝ) - h i ω u) * ((v : ℝ) - h i ω v)) = fun ω =>
      (h i ω u * h i ω v - (v : ℝ) * h i ω u) - ((u : ℝ) * h i ω v - (u : ℝ) * v) := by
    funext ω
    ring
  have a1 := H.integrable_mul i u v
  have a2 := (H.integrable_apply i u).const_mul (v : ℝ)
  have a3 := (H.integrable_apply i v).const_mul (u : ℝ)
  have b1 : Integrable (fun ω => h i ω u * h i ω v - (v : ℝ) * h i ω u) P := a1.sub a2
  have b2 : Integrable (fun ω => (u : ℝ) * h i ω v - (u : ℝ) * v) P := a3.sub (integrable_const _)
  rw [h1, integral_sub b1 b2, integral_sub a1 a2,
    integral_sub a3 (integrable_const _), integral_const_mul, integral_const_mul, H.integral_eq,
    H.integral_eq, integral_const, probReal_univ, one_smul, rankCov]
  ring

 
noncomputable def levelSum {r : ℕ} (θ : Fin r → ℝ) (t : Fin r → I) (x : Path) : ℝ :=
  ∑ s, θ s * ((t s : ℝ) - x (t s))

variable {r : ℕ} (θ : Fin r → ℝ) (t : Fin r → I)

theorem continuous_levelSum : Continuous (levelSum θ t) :=
  continuous_finsetSum _ fun s _ => by fun_prop

omit [IsProbabilityMeasure P] in
theorem RankPaths.abs_levelSum_le (H : RankPaths h P) (i : ι) (ω : Ω) :
    |levelSum θ t (h i ω)| ≤ ∑ s, |θ s| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(H.mem_Icc i ω (t s)).1, (H.mem_Icc i ω (t s)).2, (t s).2.1, (t s).2.2]

theorem RankPaths.integral_levelSum (H : RankPaths h P) (i : ι) :
    ∫ ω, levelSum θ t (h i ω) ∂P = 0 := by
  have h1 (s : Fin r) : Integrable (fun ω => θ s * ((t s : ℝ) - h i ω (t s))) P :=
    ((integrable_const _).sub (H.integrable_apply i (t s))).const_mul _
  change ∫ ω, ∑ s, θ s * ((t s : ℝ) - h i ω (t s)) ∂P = 0
  rw [integral_finsetSum _ fun s _ => h1 s]
  refine sum_eq_zero fun s _ => ?_
  rw [integral_const_mul, integral_sub (integrable_const _) (H.integrable_apply i (t s)),
    H.integral_eq, integral_const, probReal_univ, one_smul, sub_self, mul_zero]

theorem RankPaths.integral_levelSum_sq (H : RankPaths h P) (i : ι) :
    ∫ ω, levelSum θ t (h i ω) ^ 2 ∂P =
      ∑ s, ∑ s', θ s * θ s' * rankCov (h i) P (t s) (t s') := by
  have h0 (s s' : Fin r) : Integrable (fun ω =>
      ((t s : ℝ) - h i ω (t s)) * ((t s' : ℝ) - h i ω (t s'))) P := by
    refine Integrable.of_bound (C := 1) ((measurable_const.sub (H.measurable_apply i _)).mul
      (measurable_const.sub (H.measurable_apply i _))).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
    change |((t s : ℝ) - h i ω (t s)) * ((t s' : ℝ) - h i ω (t s'))| ≤ 1
    rw [abs_mul]
    refine mul_le_one_of_le (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(H.mem_Icc i ω (t s)).1, (H.mem_Icc i ω (t s)).2, (t s).2.1, (t s).2.2,
        (H.mem_Icc i ω (t s')).1, (H.mem_Icc i ω (t s')).2, (t s').2.1, (t s').2.2]
  have h1 (s s' : Fin r) : Integrable (fun ω => θ s * θ s' *
      (((t s : ℝ) - h i ω (t s)) * ((t s' : ℝ) - h i ω (t s')))) P := (h0 s s').const_mul _
  have h2 (ω : Ω) : levelSum θ t (h i ω) ^ 2 = ∑ s, ∑ s', θ s * θ s' *
      (((t s : ℝ) - h i ω (t s)) * ((t s' : ℝ) - h i ω (t s'))) := by
    rw [levelSum, sq, sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  simp only [h2]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => h1 s s']
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun s' _ => h1 s s']
  exact sum_congr rfl fun s' _ => by rw [integral_const_mul, H.integral_sub_mul_sub]

end Covariance

section Characteristic

variable [IsProbabilityMeasure P]



theorem map_sum_pi_eq {k : ℕ} {ζ : Fin k → Ω → ℝ} (hζ : ∀ i, Measurable (ζ i))
    (hi : iIndepFun ζ P) : (Measure.pi fun _ : Fin k => P).map (fun x => ∑ i, ζ i (x i)) =
      P.map fun ω => ∑ i, ζ i ω := by
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hζ i).aemeasurable).1 hi
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin k => P) (f := ζ) fun i => (hζ i).aemeasurable
  have h3 : Measurable fun y : Fin k → ℝ => ∑ i, y i := by fun_prop
  have h4 : Measurable fun (x : Fin k → Ω) (i : Fin k) => ζ i (x i) :=
    Measurable.of_eval fun i => (hζ i).comp (measurable_pi_apply i)
  have h5 : Measurable fun (ω : Ω) (i : Fin k) => ζ i ω := Measurable.of_eval hζ
  calc (Measure.pi fun _ : Fin k => P).map (fun x => ∑ i, ζ i (x i))
      = ((Measure.pi fun _ : Fin k => P).map fun x i => ζ i (x i)).map fun y => ∑ i, y i :=
        (Measure.map_map h3 h4).symm
    _ = P.map fun ω => ∑ i, ζ i ω := by rw [h2, ← h1, Measure.map_map h3 h5]; rfl



theorem tendsto_integral_cexp_sum {k : ℕ → ℕ} {ζ : ∀ n, Fin (k n) → Ω → ℝ}
    (hζ : ∀ n i, Measurable (ζ n i)) (hi : ∀ n, iIndepFun (ζ n) P) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hb : ∀ n i ω, |ζ n i ω| ≤ c n)
    (hm : ∀ n i, ∫ ω, ζ n i ω ∂P = 0) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : Tendsto (fun n => ∑ i, ∫ ω, ζ n i ω ^ 2 ∂P) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ ω, Complex.exp ((∑ i, ζ n i ω : ℝ) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp (-(v / 2)))) := by
  have h1 := tendsto_rowSum_of_bounded (ι := fun n => Fin (k n)) (Ω := fun _ _ => Ω)
    (Q := fun _ _ => P) (Z := ζ) (v := v.toNNReal) hζ hc hb (Eventually.of_forall hm)
      (by rwa [Real.coe_toNNReal v hv0])
  have h2 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h1 1
  simp only [Measure.coe_toProbabilityMeasure] at h2
  rw [charFun_gaussianReal] at h2
  have h3 : Complex.exp ((1 : ℝ) * (0 : ℝ) * Complex.I - (v.toNNReal : ℝ≥0) * (1 : ℝ) ^ 2 / 2) =
      Complex.exp (-(v / 2)) := by
    rw [show ((v.toNNReal : ℝ≥0) : ℂ) = ((v : ℝ) : ℂ) by rw [Real.coe_toNNReal v hv0]]
    congr 1
    push_cast
    ring
  rw [← h3]
  refine h2.congr fun n => ?_
  rw [map_sum_pi_eq (hζ n) (hi n), charFun_apply_real, integral_map
    (Finset.measurable_sum _ fun i _ => hζ n i).aemeasurable (by fun_prop)]
  simp only [Complex.ofReal_one, one_mul]

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Z : Ω' → Path} {K : I → I → ℝ}

 
structure IsGaussianPath (Z : Ω' → Path) (K : I → I → ℝ) (Q : Measure Ω') : Prop where
  isGaussianProcess : IsGaussianProcess (fun (u : I) ω => Z ω u) Q
  integral_eq_zero : ∀ u, ∫ ω, Z ω u ∂Q = 0
  integral_mul : ∀ u v, ∫ ω, Z ω u * Z ω v ∂Q = K u v

 
theorem IsGaussianPath.variance_levels (hZ : IsGaussianPath Z K Q) {r : ℕ} (θ : Fin r → ℝ)
    (t : Fin r → I) : Var[fun ω => ∑ s, θ s * Z ω (t s); Q] =
      ∑ s, ∑ s', θ s * θ s' * K (t s) (t s') := by
  have := hZ.isGaussianProcess.isProbabilityMeasure
  have h1 (u : I) : MemLp (fun ω => Z ω u) 2 Q :=
    (hZ.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  rw [variance_fun_sum fun s => (h1 (t s)).const_mul (θ s)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub (h1 _) (h1 _),
    hZ.integral_eq_zero, zero_mul, sub_zero]
  change θ s * (θ s' * ∫ ω, Z ω (t s) * Z ω (t s') ∂Q) = _
  rw [hZ.integral_mul]
  ring

theorem IsGaussianPath.integral_cexp_levels (hZ : IsGaussianPath Z K Q) {r : ℕ} (θ : Fin r → ℝ)
    (t : Fin r → I) : ∫ ω, Complex.exp ((∑ s, θ s * Z ω (t s) : ℝ) * Complex.I) ∂Q =
      Complex.exp (-((∑ s, ∑ s', θ s * θ s' * K (t s) (t s') : ℝ) / 2)) := by
  have := hZ.isGaussianProcess.isProbabilityMeasure
  have h1 : HasGaussianLaw (fun ω => ∑ s, θ s * Z ω (t s)) Q :=
    ((hZ.isGaussianProcess.comp_right t).smul θ).hasGaussianLaw_fun_sum
  have hmean : ∫ ω, ∑ s, θ s * Z ω (t s) ∂Q = 0 := by
    rw [integral_finsetSum _ fun s _ =>
      ((hZ.isGaussianProcess.hasGaussianLaw_eval (t s)).integrable).const_mul (θ s)]
    refine sum_eq_zero fun s _ => ?_
    rw [integral_const_mul, hZ.integral_eq_zero, mul_zero]
  have h3 := charFun_apply_real (μ := Q.map fun ω => ∑ s, θ s * Z ω (t s)) 1
  rw [integral_map h1.aemeasurable (by fun_prop), h1.map_eq_gaussianReal, charFun_gaussianReal,
    hmean] at h3
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, one_pow, mul_one,
    zero_sub] at h3
  rw [← h3, ← hZ.variance_levels θ t]
  congr 1
  rw [show (((Var[fun ω => ∑ s, θ s * Z ω (t s); Q]).toNNReal : ℝ≥0) : ℂ) =
    ((Var[fun ω => ∑ s, θ s * Z ω (t s); Q] : ℝ) : ℂ) by
      rw [Real.coe_toNNReal _ (variance_nonneg _ _)]]

theorem IsGaussianPath.aemeasurable (hZ : IsGaussianPath Z K Q) : AEMeasurable Z Q :=
  aemeasurable_path hZ.isGaussianProcess.aemeasurable

end Characteristic

section Rows

variable [IsProbabilityMeasure P] {h : ℕ → ℕ → Ω → Path} {w : ℕ → ℕ → ℝ} {k : ℕ → ℕ} {b : ℕ → ℝ}
  {V : ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Z : Ω' → Path} {K : I → I → ℝ}

 
theorem tendsto_integral_levels (H : ∀ n, RankPaths (h n) P) (hb : Tendsto b atTop (𝓝 0))
    (hwb : ∀ n i, |w n i| ≤ b n) (hK : ∀ u v, Tendsto (fun n =>
      ∑ i ∈ range (k n), w n i ^ 2 * rankCov (h n i) P u v) atTop (𝓝 (K u v)))
    (hZ : IsGaussianPath Z K Q) (r : ℕ) (t : Fin r → I) (G : (Fin r → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (fun s => partialSum (w n) (h n) (k n) ω (t s)) ∂P) atTop
      (𝓝 (∫ ω, G (fun s => Z ω (t s)) ∂Q)) := by
  have := hZ.isGaussianProcess.isProbabilityMeasure
  refine tendsto_integral_of_cexp (Ω := fun _ => Ω) (μ := fun _ => P)
    (V := fun n ω s => partialSum (w n) (h n) (k n) ω (t s)) (W := fun ω s => Z ω (t s))
    (fun n => aemeasurable_values ((H n).measurable_partialSum (w n) (k n)).aemeasurable t)
    (aemeasurable_values hZ.aemeasurable t) (fun θ => ?_) G
  rw [hZ.integral_cexp_levels θ t]
  set ζ : ∀ n, Fin (k n) → Ω → ℝ := fun n i ω => w n i * levelSum θ t (h n i ω) with hζ
  have h1 (n : ℕ) (ω : Ω) : ∑ s, θ s * partialSum (w n) (h n) (k n) ω (t s) = ∑ i, ζ n i ω := by
    simp only [partialSum_apply, mul_sum]
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range
      (fun i => ∑ s, θ s * (w n i * ((t s : ℝ) - h n i ω (t s)))) (k n)]
    refine sum_congr rfl fun i _ => ?_
    change _ = w n i * levelSum θ t (h n i ω)
    rw [levelSum, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp only [h1]
  have hm (n : ℕ) (i : Fin (k n)) : Measurable (ζ n i) :=
    ((continuous_levelSum θ t).measurable.comp ((H n).measurable i)).const_mul _
  refine tendsto_integral_cexp_sum hm (fun n => ?_) (c := fun n => b n * ∑ s, |θ s|) ?_
    (fun n i ω => ?_) (fun n i => ?_) ?_ ?_
  · exact ((H n).fin (k n)).indep.comp (fun i x => w n i * levelSum θ t x)
      fun i => (continuous_levelSum θ t).measurable.const_mul _
  · simpa using hb.mul_const (∑ s, |θ s|)
  · rw [hζ, abs_mul]
    exact mul_le_mul (hwb n i) ((H n).abs_levelSum_le θ t i ω) (abs_nonneg _)
      ((abs_nonneg _).trans (hwb n i))
  · rw [hζ, integral_const_mul, (H n).integral_levelSum, mul_zero]
  · rw [← hZ.variance_levels θ t]
    exact variance_nonneg _ _
  · have h2 (n : ℕ) : ∑ i, ∫ ω, ζ n i ω ^ 2 ∂P = ∑ s, ∑ s', θ s * θ s' *
        ∑ i ∈ range (k n), w n i ^ 2 * rankCov (h n i) P (t s) (t s') := by
      have h3 (i : Fin (k n)) : ∫ ω, ζ n i ω ^ 2 ∂P =
          ∑ s, ∑ s', θ s * θ s' * (w n i ^ 2 * rankCov (h n i) P (t s) (t s')) := by
        simp only [hζ, mul_pow]
        rw [integral_const_mul, (H n).integral_levelSum_sq, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun s' _ => by ring
      simp only [h3]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun s' _ => ?_
      rw [← mul_sum, Fin.sum_univ_eq_sum_range
        (fun i => w n i ^ 2 * rankCov (h n i) P (t s) (t s')) (k n)]
    simp only [h2]
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun s' _ =>
      (hK (t s) (t s')).const_mul _

 
theorem RankPaths.measureReal_exists_osc_partialSum_le {h : ℕ → Ω → Path} (H : RankPaths h P)
    {w : ℕ → ℝ} {k p : ℕ} (hp : 0 < p) {b V : ℝ} (hwb : ∀ i, |w i| ≤ b)
    (hV : ∑ i ∈ range k, w i ^ 2 ≤ V) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ j < p, ε ≤ osc (gridPoint p j) (gridPoint p (j + 1)) (partialSum w h k ω)} ≤
      19200 * (V ^ 2 / p + b ^ 2 * V) / ε ^ 4 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h0 : 0 ≤ ∑ i ∈ range k, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∑ i ∈ range k, w i ^ 4 ≤ b ^ 2 * V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (sq_nonneg b))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h2 : w i ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwb i) 2
    calc w i ^ 4 = w i ^ 2 * w i ^ 2 := by ring
      _ ≤ b ^ 2 * w i ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  refine (measureReal_exists_osc_le (C := 19200 * (V ^ 2 * (1 / p) ^ 2 + b ^ 2 * V * (1 / p))) hε
    fun j hj => ?_).trans (le_of_eq ?_)
  · obtain ⟨h2, h3⟩ := H.integral_osc_partialSum_le w k (monotone_gridPoint p (Nat.le_succ j))
    refine ⟨h2, h3.trans ?_⟩
    have h4 : (gridPoint p (j + 1) : ℝ) - gridPoint p j = 1 / p := by
      rw [coe_gridPoint hj, coe_gridPoint hj.le]
      push_cast
      ring
    rw [h4]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hV 2) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · field_simp

 
theorem tendstoInDistribution_partialSum (H : ∀ n, RankPaths (h n) P)
    (hb : Tendsto b atTop (𝓝 0)) (hwb : ∀ n i, |w n i| ≤ b n)
    (hV : ∀ n, ∑ i ∈ range (k n), w n i ^ 2 ≤ V) (hK : ∀ u v, Tendsto (fun n =>
      ∑ i ∈ range (k n), w n i ^ 2 * rankCov (h n i) P u v) atTop (𝓝 (K u v)))
    [IsProbabilityMeasure Q] (hZ : IsGaussianPath Z K Q) :
    TendstoInDistribution (fun n => partialSum (w n) (h n) (k n)) atTop Z (fun _ => P) Q := by
  refine tendstoInDistribution_of_osc
    (fun n => ((H n).measurable_partialSum (w n) (k n)).aemeasurable) hZ.aemeasurable
      (tendsto_integral_levels H hb hwb hK hZ) fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (38400 * V ^ 2 / ε ^ 5)
  refine ⟨m + 1, fun p hp => ?_⟩
  have hp0 : 0 < p := (Nat.succ_pos m).trans_le hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have h1 : 19200 * (V ^ 2 / p) ≤ ε ^ 5 / 2 := by
    have h2 : 38400 * V ^ 2 / ε ^ 5 ≤ p := hm.le.trans (by exact_mod_cast (Nat.le_succ m).trans hp)
    rw [div_le_iff₀ (by positivity)] at h2
    rw [← mul_div_assoc, div_le_iff₀ hp']
    linarith
  have h3 : Tendsto (fun n => 19200 * (b n ^ 2 * V)) atTop (𝓝 0) := by
    simpa using ((hb.pow 2).mul_const V).const_mul 19200
  filter_upwards [h3.eventually (gt_mem_nhds (show 0 < ε ^ 5 / 2 by positivity))] with n hn
  refine ((H n).measureReal_exists_osc_partialSum_le hp0 (hwb n) (hV n) hε).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h4 : ε * ε ^ 4 = ε ^ 5 := by ring
  rw [h4, mul_add]
  linarith

end Rows

end CovarianceLoss.QuantilePosterior
