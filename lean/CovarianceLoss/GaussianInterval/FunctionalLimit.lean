import CovarianceLoss.GaussianInterval.GridLimit
import CovarianceLoss.GaussianInterval.SkorokhodWeak
import CovarianceLoss.GaussianInterval.StoppedPath












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset unitInterval

open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

section Vector

variable {Ω : ℕ → Type*} {m : ∀ j, MeasurableSpace (Ω j)} {μ : ∀ j, Measure (Ω j)}
  [∀ j, IsProbabilityMeasure (μ j)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'}
  [IsProbabilityMeasure P]

theorem inner_toLp_eq {k : ℕ} (x : Fin k → ℝ) (θ : EuclideanSpace ℝ (Fin k)) :
    ⟪WithLp.toLp 2 x, θ⟫ = ∑ i, θ i * x i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]



theorem tendsto_integral_of_cexp {k : ℕ} {V : ∀ j, Ω j → Fin k → ℝ} {W : Ω' → Fin k → ℝ}
    (hV : ∀ j, AEMeasurable (V j) (μ j)) (hW : AEMeasurable W P)
    (h : ∀ θ : Fin k → ℝ, Tendsto (fun j => ∫ ω, Complex.exp ((∑ i, θ i * V j ω i : ℝ) *
      Complex.I) ∂(μ j)) atTop
        (𝓝 (∫ ω, Complex.exp ((∑ i, θ i * W ω i : ℝ) * Complex.I) ∂P)))
    (G : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun j => ∫ ω, G (V j ω) ∂(μ j)) atTop (𝓝 (∫ ω, G (W ω) ∂P)) := by
  have hL : Continuous (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    PiLp.continuous_toLp 2 _
  have hL' : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) :=
    PiLp.continuous_ofLp 2 _
  have hV' (j : ℕ) : AEMeasurable (fun ω => (WithLp.toLp 2 (V j ω) : EuclideanSpace ℝ (Fin k)))
      (μ j) := hL.measurable.comp_aemeasurable (hV j)
  have hW' : AEMeasurable (fun ω => (WithLp.toLp 2 (W ω) : EuclideanSpace ℝ (Fin k))) P :=
    hL.measurable.comp_aemeasurable hW
  have h1 (j : ℕ) : IsProbabilityMeasure ((μ j).map fun ω =>
      (WithLp.toLp 2 (V j ω) : EuclideanSpace ℝ (Fin k))) :=
    (Measure.isProbabilityMeasure_map_iff (hV' j)).2 inferInstance
  have h2 : IsProbabilityMeasure (P.map fun ω =>
      (WithLp.toLp 2 (W ω) : EuclideanSpace ℝ (Fin k))) :=
    (Measure.isProbabilityMeasure_map_iff hW').2 inferInstance
  have h3 : Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin k)))
      (fun j => ⟨(μ j).map fun ω => WithLp.toLp 2 (V j ω), h1 j⟩) atTop
        (𝓝 ⟨P.map fun ω => WithLp.toLp 2 (W ω), h2⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ => ?_
    simp only [ProbabilityMeasure.coe_mk, charFun_apply]
    rw [integral_map hW' (by fun_prop)]
    simp only [inner_toLp_eq]
    refine (h fun i => θ i).congr fun j => ?_
    rw [integral_map (hV' j) (by fun_prop)]
    simp only [inner_toLp_eq]
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3
    (G.compContinuous ⟨WithLp.ofLp, hL'⟩)
  simp only [ProbabilityMeasure.coe_mk] at h4
  rw [integral_map hW' (by fun_prop)] at h4
  refine h4.congr fun j => ?_
  rw [integral_map (hV' j) (by fun_prop)]
  rfl

end Vector

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

 
noncomputable def IsNormalizedBrownian.unitPath (hB : IsNormalizedBrownian B P) (κ : ℝ) (ω : Ω) :
    SkorokhodSpace where
  toFun t := κ * B (toNNReal t) ω
  isCadlag := (continuous_const.mul ((hB.continuous ω).comp toNNReal_continuous)).isCadlag

theorem IsNormalizedBrownian.unitPath_apply (hB : IsNormalizedBrownian B P) (κ : ℝ) (ω : Ω)
    (t : I) : hB.unitPath κ ω t = κ * B (toNNReal t) ω :=
  rfl

theorem IsNormalizedBrownian.continuous_unitPath (hB : IsNormalizedBrownian B P) (κ : ℝ)
    (ω : Ω) : Continuous (hB.unitPath κ ω) :=
  continuous_const.mul ((hB.continuous ω).comp toNNReal_continuous)

theorem IsNormalizedBrownian.measurable_unitPath_apply (hB : IsNormalizedBrownian B P) (κ : ℝ)
    (t : I) : Measurable fun ω => hB.unitPath κ ω t :=
  (hB.measurable _).const_mul _

 
theorem IsNormalizedBrownian.integral_cexp_combination (hB : IsNormalizedBrownian B P) (κ : ℝ)
    {k : ℕ} (θ : Fin k → ℝ) (t : Fin k → I) :
    ∫ ω, Complex.exp ((∑ i, θ i * hB.unitPath κ ω (t i) : ℝ) * Complex.I) ∂P =
      (Real.exp (-(1 / 2 * (κ ^ 2 * ∑ i, ∑ l, θ i * θ l * min (t i : ℝ) (t l)))) : ℂ) := by
  have := hB.isProbabilityMeasure
  have hG0 : IsGaussianProcess (fun (i : Fin k) ω => θ i * hB.unitPath κ ω (t i)) P := by
    have h0 := (hB.isPreBrownian.isGaussianProcess.comp_right fun i => toNNReal (t i)).smul
      fun i => θ i * κ
    refine h0.congr fun i => Eventually.of_forall fun ω => ?_
    simp only [hB.unitPath_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hG : HasGaussianLaw (fun ω => ∑ i, θ i * hB.unitPath κ ω (t i)) P :=
    hG0.hasGaussianLaw_fun_sum
  have hB1 (i : Fin k) : MemLp (B (toNNReal (t i))) 2 P :=
    (hB.isPreBrownian.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have hm (i : Fin k) : MemLp (fun ω => θ i * hB.unitPath κ ω (t i)) 2 P :=
    ((hB1 i).const_mul κ).const_mul (θ i)
  have hmean : ∫ ω, ∑ i, θ i * hB.unitPath κ ω (t i) ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => (hm i).integrable one_le_two]
    refine sum_eq_zero fun i _ => ?_
    simp only [hB.unitPath_apply]
    rw [integral_const_mul, integral_const_mul, hB.isPreBrownian.integral_eval, mul_zero, mul_zero]
  have hvar : Var[fun ω => ∑ i, θ i * hB.unitPath κ ω (t i); P] =
      κ ^ 2 * ∑ i, ∑ l, θ i * θ l * min (t i : ℝ) (t l) := by
    rw [variance_fun_sum hm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [hB.unitPath_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, hB.isPreBrownian.covariance_fun_eval, NNReal.coe_min,
      coe_toNNReal, coe_toNNReal]
    ring
  have hmeas : AEMeasurable (fun ω => ∑ i, θ i * hB.unitPath κ ω (t i)) P := hG.aemeasurable
  have h1 := charFun_apply_real (μ := P.map fun ω => ∑ i, θ i * hB.unitPath κ ω (t i)) 1
  rw [integral_map hmeas (by fun_prop), hG.map_eq_gaussianReal, charFun_gaussianReal, hmean,
    hvar] at h1
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, one_pow, mul_one,
    zero_sub] at h1
  rw [← h1, Complex.ofReal_exp]
  congr 1
  have h2 : 0 ≤ κ ^ 2 * ∑ i, ∑ l, θ i * θ l * min (t i : ℝ) (t l) := by
    rw [← hvar]
    exact variance_nonneg _ _
  rw [show (((κ ^ 2 * ∑ i, ∑ l, θ i * θ l * min (t i : ℝ) (t l)).toNNReal : ℝ≥0) : ℂ) =
    ((κ ^ 2 * ∑ i, ∑ l, θ i * θ l * min (t i : ℝ) (t l) : ℝ) : ℂ) by
      rw [Real.coe_toNNReal _ h2]]
  push_cast
  ring

end Brownian

section Sequence

variable {Ω : ℕ → Type*} {m : ∀ j, MeasurableSpace (Ω j)} {μ : ∀ j, Measure (Ω j)}
  {ℱ : ∀ j, Filtration ℕ (m j)} {X Y D : ∀ j, ℕ → Ω j → ℝ} {Θ : ∀ j, Ω j → ℝ} {s : ℕ → ℝ}
  {n : ℕ → ℕ} {c w : ℕ → ℝ} {A v : ℝ} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'}
  {W : ℝ≥0 → Ω' → ℝ}

 
theorem tendsto_sum_gain (hs0 : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun j => n j / s j) atTop (𝓝 1)) {t u : I} {a b : ℕ → ℕ}
    (ha : ∀ j, clockIndex (s j) t = a j) (hb : ∀ j, clockIndex (s j) u = b j) :
    Tendsto (fun j => ∑ r ∈ range (min (a j) (b j)), (n j : ℝ) * ((s j + r + 1) ^ 2)⁻¹) atTop
      (𝓝 (min (t : ℝ) u)) := by
  have h1 (j : ℕ) : clockIndex (s j) (min t u) = (min (a j) (b j) : ℕ) := by
    rw [(monotone_clockIndex (hs0 j)).map_min, ha, hb]
    exact ((Nat.mono_cast (α := ℕ∞)).map_min).symm
  have h2 (j : ℕ) := sum_gain_mem (hs0 j) (n j) (h1 j)
  have h3 : ((min t u : I) : ℝ) = min (t : ℝ) u :=
    Monotone.map_min (f := ((↑) : I → ℝ)) fun _ _ h => h
  have h4 : Tendsto (fun j => 1 / s j) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hs).congr fun j => (one_div _).symm
  rw [← h3]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ (fun j => (h2 j).1) fun j => (h2 j).2
  · simpa using hr.mul ((tendsto_const_nhds (x := ((min t u : I) : ℝ))).sub h4)
  · simpa using hr.mul_const ((min t u : I) : ℝ)

theorem ae_urnPath_apply {j : ℕ} (hs0 : 0 < s j)
    (hΘ : ∀ᵐ ω ∂(μ j), Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω))) (t : I) :
    ∀ᵐ ω ∂(μ j), urnPath (s j) (n j) (X j) (c j) (Θ j) ω t =
      extendSeq (fun k => √(n j) * (X j k ω - c j)) (√(n j) * (Θ j ω - c j))
        (clockIndex (s j) t) :=
  hΘ.mono fun _ hω => embedPath_apply hs0 (tendsto_scaled hω _ _) t

 
theorem tendsto_integral_cexp_urnPath [∀ j, IsProbabilityMeasure (μ j)]
    (h : ∀ j, HarmonicPath (μ j) (ℱ j) (X j) (Y j) (D j) (s j) A (c j) (w j))
    (hΘ : ∀ j, ∀ᵐ ω ∂(μ j), Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω)))
    (hs0 : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop) (hn : ∀ j, (n j : ℝ) ≤ s j)
    (hr : Tendsto (fun j => n j / s j) atTop (𝓝 1)) (hv : 0 ≤ v)
    (hw : Tendsto (fun j => w j - c j ^ 2) atTop (𝓝 v))
    (hL : Tendsto (fun j => pathLoss (μ j) (D j) (s j) (n j)) atTop (𝓝 0))
    (hW : IsNormalizedBrownian W P) {k : ℕ} (θ : Fin k → ℝ) {t : Fin k → I}
    (ht : ∀ i, (t i : ℝ) < 1) :
    Tendsto (fun j => ∫ ω, Complex.exp ((∑ i, θ i *
      urnPath (s j) (n j) (X j) (c j) (Θ j) ω (t i) : ℝ) * Complex.I) ∂(μ j)) atTop
      (𝓝 (∫ ω, Complex.exp ((∑ i, θ i * hW.unitPath √v ω (t i) : ℝ) * Complex.I) ∂P)) := by
  set a : ℕ → Fin k → ℕ := fun j i => ⌊s j * t i / (1 - t i)⌋₊ with ha
  have ha' (j : ℕ) (i : Fin k) : clockIndex (s j) (t i) = a j i := clockIndex_of_lt (ht i)
  have h1 (j : ℕ) : ∫ ω, Complex.exp ((∑ i, θ i *
      urnPath (s j) (n j) (X j) (c j) (Θ j) ω (t i) : ℝ) * Complex.I) ∂(μ j) =
      ∫ ω, Complex.exp ((∑ i, θ i * (√(n j) * (X j (a j i) ω - c j)) : ℝ) * Complex.I)
        ∂(μ j) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i => ae_urnPath_apply (n := n) (c := c) (hs0 j) (hΘ j) (t i)]
      with ω hω
    simp only [hω, ha', extendSeq_natCast]
  simp only [h1]
  rw [hW.integral_cexp_combination, Real.sq_sqrt hv]
  have h2 : Tendsto (fun j => (Real.exp (-(1 / 2 * (v * ∑ i, ∑ l, θ i * θ l *
      ∑ r ∈ range (min (a j i) (a j l)), (n j : ℝ) * ((s j + r + 1) ^ 2)⁻¹))) : ℂ)) atTop
      (𝓝 (Real.exp (-(1 / 2 * (v * ∑ i, ∑ l, θ i * θ l * min (t i : ℝ) (t l)))) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    refine (Tendsto.const_mul _ (Tendsto.const_mul _ ?_)).neg
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ ?_
    exact tendsto_sum_gain hs0 hs hr (fun j => ha' j i) fun j => ha' j l
  have hq : Tendsto (fun j => (√(s j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs)
  have hδ : Tendsto (fun j => |w j - c j ^ 2 - v|) atTop (𝓝 0) := by
    simpa using (hw.sub_const v).abs
  have h3 := tendsto_combinationError A (∑ i, |θ i|) v hq hL hδ
  have h4 := squeeze_zero_norm (fun j => (h j).norm_integral_cexp_combination_sub_le (hs0 j)
    (hΘ j) (hn j) hv θ (a j)) h3
  simpa using h4.add h2

theorem aemeasurable_urnPath_apply {j : ℕ} (hs0 : 0 < s j) (hX : ∀ k, Measurable (X j k))
    (hΘm : AEMeasurable (Θ j) (μ j))
    (hΘ : ∀ᵐ ω ∂(μ j), Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω))) (t : I) :
    AEMeasurable (fun ω => urnPath (s j) (n j) (X j) (c j) (Θ j) ω t) (μ j) := by
  have h1 : AEMeasurable (fun ω => extendSeq (fun k => √(n j) * (X j k ω - c j))
      (√(n j) * (Θ j ω - c j)) (clockIndex (s j) t)) (μ j) := by
    induction clockIndex (s j) t using ENat.recTopCoe with
    | top =>
      simp only [extendSeq_top]
      exact (hΘm.sub_const _).const_mul _
    | coe i =>
      simp only [extendSeq_natCast]
      exact (((hX i).sub_const _).const_mul _).aemeasurable
  exact h1.congr ((ae_urnPath_apply hs0 hΘ t).mono fun _ hω => hω.symm)

theorem aemeasurable_urnPath {j : ℕ} (hs0 : 0 < s j) (hX : ∀ k, Measurable (X j k))
    (hΘ : ∀ᵐ ω ∂(μ j), Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω))) :
    AEMeasurable (urnPath (s j) (n j) (X j) (c j) (Θ j)) (μ j) :=
  aemeasurable_embedPath hs0 (fun k => ((hX k).sub_const _).const_mul _)
    (hΘ.mono fun _ hω => tendsto_scaled hω _ _)



theorem exists_grid_oscillation_le [∀ j, IsProbabilityMeasure (μ j)]
    (h : ∀ j, HarmonicPath (μ j) (ℱ j) (X j) (Y j) (D j) (s j) A (c j) (w j))
    (hΘ : ∀ j, ∀ᵐ ω ∂(μ j), Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω)))
    (hs0 : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop) (hn : ∀ j, (n j : ℝ) ≤ s j)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K, ∀ k ≥ K, ∀ᶠ j in atTop, μ j {ω | ∃ t, ε < |urnPath (s j) (n j) (X j) (c j) (Θ j) ω t -
      urnPath (s j) (n j) (X j) (c j) (Θ j) ω (gridPoint k (blockIndex k t))|} ≤
        ENNReal.ofReal η := by
  refine ⟨⌈192 * A ^ 4 / (ε ^ 4 * η)⌉₊ + 1, fun k hk => ?_⟩
  have hk0 : 0 < k := (Nat.succ_pos _).trans_le hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  filter_upwards [hs.eventually_ge_atTop (k : ℝ)] with j hj
  refine ((h j).measure_oscillation_le (hs0 j) (hn j) (hΘ j) hk0 hε).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 1 / s j ≤ 1 / k := one_div_le_one_div_of_le hk' hj
  have h2 : 0 ≤ 1 / s j := (one_div_pos.2 (hs0 j)).le
  have h3 : (4 * A ^ 2 * (1 / k + 1 / s j)) ^ 2 ≤ (4 * A ^ 2 * (1 / k + 1 / k)) ^ 2 := by
    gcongr
  have h4 : 192 * A ^ 4 / (ε ^ 4 * η) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hk)
  calc (k : ℝ) * (3 * (4 * A ^ 2 * (1 / k + 1 / s j)) ^ 2 / ε ^ 4)
      ≤ k * (3 * (4 * A ^ 2 * (1 / k + 1 / k)) ^ 2 / ε ^ 4) := by gcongr
    _ = 192 * A ^ 4 / ε ^ 4 / k := by
        field_simp
        ring
    _ ≤ η := by
        rw [div_le_iff₀ hk']
        rw [div_le_iff₀ (by positivity)] at h4 ⊢
        linarith





theorem tendstoInDistribution_urnPath [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure P]
    (h : ∀ j, HarmonicPath (μ j) (ℱ j) (X j) (Y j) (D j) (s j) A (c j) (w j))
    (hΘm : ∀ j, AEMeasurable (Θ j) (μ j))
    (hΘ : ∀ j, ∀ᵐ ω ∂(μ j), Tendsto (fun k => X j k ω) atTop (𝓝 (Θ j ω)))
    (hs0 : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop) (hn : ∀ j, (n j : ℝ) ≤ s j)
    (hr : Tendsto (fun j => n j / s j) atTop (𝓝 1)) (hv : 0 ≤ v)
    (hw : Tendsto (fun j => w j - c j ^ 2) atTop (𝓝 v))
    (hL : Tendsto (fun j => pathLoss (μ j) (D j) (s j) (n j)) atTop (𝓝 0))
    (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution (fun j => urnPath (s j) (n j) (X j) (c j) (Θ j)) atTop
      (hW.unitPath √v) μ P := by
  have hX (j k : ℕ) : Measurable (X j k) := ((h j).mean_adapted k).measurable.mono
    ((ℱ j).le k) le_rfl
  refine tendstoInDistribution_of_grid (fun j => aemeasurable_urnPath (hs0 j) (hX j) (hΘ j))
    (fun j t => aemeasurable_urnPath_apply (hs0 j) (hX j) (hΘm j) (hΘ j) t)
    (hW.continuous_unitPath _) (hW.measurable_unitPath_apply _) (fun k hk G => ?_)
    fun ε hε η hη => exists_grid_oscillation_le h hΘ hs0 hs hn hε hη
  refine tendsto_integral_of_cexp (fun j => aemeasurable_pi_iff.2 fun i =>
    aemeasurable_urnPath_apply (hs0 j) (hX j) (hΘm j) (hΘ j) _)
    (aemeasurable_pi_iff.2 fun i => (hW.measurable_unitPath_apply _ _).aemeasurable)
    (fun θ => tendsto_integral_cexp_urnPath h hΘ hs0 hs hn hr hv hw hL hW θ fun i => ?_) G
  rw [coe_gridPoint i.2.le, div_lt_one (by exact_mod_cast hk)]
  exact_mod_cast i.2

end Sequence

end CovarianceLoss.GaussianInterval
