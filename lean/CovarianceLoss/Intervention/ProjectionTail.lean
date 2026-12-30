import CovarianceLoss.Intervention.CovarianceConsistency
import CovarianceLoss.Intervention.DeficitTrace














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

section Block

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

 
theorem inner_featureCovariance_eq_integral (hΦ : MemLp Φ 2 q) (x y : H) :
    ⟪featureCovariance q Φ x, y⟫ =
      ∫ z, ⟪Φ z - ∫ w, Φ w ∂q, x⟫ * ⟪Φ z - ∫ w, Φ w ∂q, y⟫ ∂q := by
  set c := ∫ w, Φ w ∂q
  have hi := hΦ.integrable one_le_two
  have hx : MemLp (fun z => ⟪Φ z, x⟫) 2 q := hΦ.inner_const x
  have hy : MemLp (fun z => ⟪Φ z, y⟫) 2 q := hΦ.inner_const y
  have hxy : Integrable (fun z => ⟪Φ z, x⟫ * ⟪Φ z, y⟫) q := hx.integrable_mul hy
  have h1 : Integrable (fun z => ⟪Φ z, x⟫ * ⟪c, y⟫) q := (hi.inner_const x).mul_const _
  have h2 : Integrable (fun z => ⟪c, x⟫ * ⟪Φ z, y⟫) q := (hi.inner_const y).const_mul _
  have hm (v : H) : ∫ z, ⟪Φ z, v⟫ ∂q = ⟪c, v⟫ := by
    simpa only [real_inner_comm v] using integral_inner (𝕜 := ℝ) hi v
  rw [inner_featureCovariance hΦ]
  have h3 (z : E) : ⟪Φ z - c, x⟫ * ⟪Φ z - c, y⟫ =
      ⟪Φ z, x⟫ * ⟪Φ z, y⟫ - ⟪Φ z, x⟫ * ⟪c, y⟫ - ⟪c, x⟫ * ⟪Φ z, y⟫ + ⟪c, x⟫ * ⟪c, y⟫ := by
    rw [inner_sub_left, inner_sub_left]
    ring
  simp only [h3]
  have h4 : Integrable (fun z => ⟪Φ z, x⟫ * ⟪Φ z, y⟫ - ⟪Φ z, x⟫ * ⟪c, y⟫) q := hxy.sub h1
  have h5 : Integrable (fun z => ⟪Φ z, x⟫ * ⟪Φ z, y⟫ - ⟪Φ z, x⟫ * ⟪c, y⟫ -
      ⟪c, x⟫ * ⟪Φ z, y⟫) q := h4.sub h2
  rw [integral_add h5 (integrable_const _), integral_sub h4 h2, integral_sub hxy h1,
    integral_mul_const, integral_const_mul, hm, hm, integral_const, probReal_univ, one_smul]
  ring

omit [IsProbabilityMeasure q] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in


theorem sum_abs_cross_le {G F : E → H} (hG : MemLp G 2 q) (hF : MemLp F 2 q) {d : ℕ}
    {u v : Fin d → H} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) :
    ∑ i, |∫ z, ⟪G z, u i⟫ * ⟪F z, v i⟫ ∂q| ≤
      √(∫ z, ‖G z‖ ^ 2 ∂q) * √(∫ z, ‖F z‖ ^ 2 ∂q) := by
  have hu2 (i : Fin d) : MemLp (fun z => ⟪G z, u i⟫) 2 q := hG.inner_const (u i)
  have hv2 (i : Fin d) : MemLp (fun z => ⟪F z, v i⟫) 2 q := hF.inner_const (v i)
  have hi (i : Fin d) : Integrable (fun z => |⟪G z, u i⟫ * ⟪F z, v i⟫|) q :=
    ((hu2 i).integrable_mul (hv2 i)).abs
  have h1 : ∑ i, |∫ z, ⟪G z, u i⟫ * ⟪F z, v i⟫ ∂q| ≤
      ∫ z, ∑ i, |⟪G z, u i⟫ * ⟪F z, v i⟫| ∂q := by
    rw [integral_finsetSum _ fun i _ => hi i]
    exact sum_le_sum fun i _ => abs_integral_le_integral_abs
  refine h1.trans (le_trans (integral_mono (integrable_finsetSum _ fun i _ => hi i)
    (hG.norm.integrable_mul hF.norm) fun z => ?_) (integral_norm_mul_norm_le hG hF))
  have h2 (w : Fin d → H) (hw : Orthonormal ℝ w) (x : H) : ∑ i, ⟪x, w i⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := hw.sum_inner_products_le x (s := univ)
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm x] using h
  change ∑ i, |⟪G z, u i⟫ * ⟪F z, v i⟫| ≤ ‖G z‖ * ‖F z‖
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [abs_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [sq_abs]
  rw [mul_pow]
  exact mul_le_mul (h2 u hu _) (h2 v hv _) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

 
theorem featureCovariance_comp_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (T : H →L[ℝ] F) (hΦ : MemLp Φ 2 q) :
    featureCovariance q (fun z => T (Φ z)) =
      T ∘L featureCovariance q Φ ∘L ContinuousLinearMap.adjoint T := by
  have h1 : MemLp (fun z => T (Φ z)) 2 q := T.comp_memLp' hΦ
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_featureCovariance h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, inner_featureCovariance hΦ,
    T.integral_comp_comm (hΦ.integrable one_le_two)]
  simp only [ContinuousLinearMap.adjoint_inner_right]

variable (U : Submodule ℝ H) [U.HasOrthogonalProjection]

 
theorem featureCovariance_starProjection (hΦ : MemLp Φ 2 q) :
    featureCovariance q (fun z => U.starProjection (Φ z)) =
      U.starProjection ∘L featureCovariance q Φ ∘L U.starProjection := by
  rw [featureCovariance_comp_clm _ hΦ, (isSelfAdjoint_starProjection U).adjoint_eq]

 
theorem hasSum_trace_tail {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H) (hΦ : MemLp Φ 2 q) :
    HasSum (fun i => ⟪featureCovariance q Φ (b i) -
      U.starProjection (featureCovariance q Φ (b i)), b i⟫)
        (featureVariance q fun z => Φ z - U.starProjection (Φ z)) := by
  set c := ∫ w, Φ w ∂q
  have hG : MemLp (fun z => Φ z - c) 2 q := hΦ.sub (memLp_const c)
  set S : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - U.starProjection with hS
  have hS' (x : H) : S x = x - U.starProjection x := rfl
  have hsymm (x y : H) : ⟪S x, y⟫ = ⟪x, S y⟫ := by
    rw [hS', hS', inner_sub_left, inner_sub_right, U.inner_starProjection_left_eq_right]
  have hidem (x : H) : S (S x) = S x := by
    rw [hS' (S x), hS' x, map_sub, U.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x),
      sub_self, sub_zero]
  have hSG : MemLp (fun z => S (Φ z - c)) 2 q := S.comp_memLp' hG
  have hSΦ : MemLp (fun z => S (Φ z)) 2 q := S.comp_memLp' hΦ
  have hval : featureVariance q (fun z => Φ z - U.starProjection (Φ z)) =
      ∫ z, ⟪Φ z - c, S (Φ z - c)⟫ ∂q := by
    change featureVariance q (fun z => S (Φ z)) = _
    rw [featureVariance_eq hSΦ, S.integral_comp_comm (hΦ.integrable one_le_two)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [← map_sub, ← real_inner_self_eq_norm_sq, hsymm, hidem]
  rw [hval]
  have hterm (i : ι) : ⟪featureCovariance q Φ (b i) -
      U.starProjection (featureCovariance q Φ (b i)), b i⟫ =
        ∫ z, ⟪Φ z - c, b i⟫ * ⟪b i, S (Φ z - c)⟫ ∂q := by
    rw [← hS', hsymm, inner_featureCovariance_eq_integral hΦ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [← hsymm, real_inner_comm (b i) (S (Φ z - c))]
  simp only [hterm]
  refine hasSum_integral_of_dominated_convergence
    (fun i z => ‖⟪Φ z - c, b i⟫‖ ^ 2 + ‖⟪b i, S (Φ z - c)⟫‖ ^ 2) (fun i => ?_) (fun i => ?_)
    ?_ ?_ ?_
  · exact ((hG.inner_const (b i)).integrable_mul (hSG.const_inner (b i))).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖⟪Φ z - c, b i⟫‖ - ‖⟪b i, S (Φ z - c)⟫‖),
      norm_nonneg ⟪Φ z - c, b i⟫, norm_nonneg ⟪b i, S (Φ z - c)⟫]
  · refine ae_of_all _ fun z => ?_
    have h1 := b.summable_norm_inner_sq (Φ z - c)
    simp only [real_inner_comm (Φ z - c)] at h1
    exact h1.add (b.summable_norm_inner_sq (S (Φ z - c)))
  · have h1 (z : E) : ∑' i, (‖⟪Φ z - c, b i⟫‖ ^ 2 + ‖⟪b i, S (Φ z - c)⟫‖ ^ 2) =
        ‖Φ z - c‖ ^ 2 + ‖S (Φ z - c)‖ ^ 2 := by
      have h2 := b.hasSum_norm_inner_sq (Φ z - c)
      simp only [real_inner_comm (Φ z - c)] at h2
      exact (h2.add (b.hasSum_norm_inner_sq (S (Φ z - c)))).tsum_eq
    simp only [h1]
    exact hG.norm.integrable_sq.add hSG.norm.integrable_sq
  · exact ae_of_all _ fun z => b.hasSum_inner_mul_inner (Φ z - c) (S (Φ z - c))

omit [IsProbabilityMeasure q] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem featureVariance_tail_le (q : Measure E) (Φ : E → H) :
    featureVariance q (fun z => Φ z - U.starProjection (Φ z)) ≤
      ∫ z, ‖Φ z - U.starProjection (Φ z)‖ ^ 2 ∂q := by
  rw [featureVariance]
  exact sub_le_self _ (sq_nonneg _)




theorem traceNormLE_sub_compress (hΦ : MemLp Φ 2 q) :
    TraceNormLE (featureCovariance q Φ -
        U.starProjection ∘L featureCovariance q Φ ∘L U.starProjection)
      (featureVariance q (fun z => Φ z - U.starProjection (Φ z)) +
        2 * √(featureVariance q Φ) *
          √(featureVariance q fun z => Φ z - U.starProjection (Φ z))) := by
  set c := ∫ w, Φ w ∂q
  set P := U.starProjection with hP
  have hG : MemLp (fun z => Φ z - c) 2 q := hΦ.sub (memLp_const c)
  have hPG : MemLp (fun z => P (Φ z - c)) 2 q := P.comp_memLp' hG
  have hSG : MemLp (fun z => (Φ z - c) - P (Φ z - c)) 2 q := hG.sub hPG
  have hr : featureVariance q (fun z => Φ z - P (Φ z)) =
      ∫ z, ‖(Φ z - c) - P (Φ z - c)‖ ^ 2 ∂q := by
    have h1 : MemLp (fun z => P (Φ z)) 2 q := P.comp_memLp' hΦ
    have h2 : MemLp (fun z => Φ z - P (Φ z)) 2 q := hΦ.sub h1
    rw [featureVariance_eq h2, integral_sub (hΦ.integrable one_le_two)
      (h1.integrable one_le_two), P.integral_comp_comm (hΦ.integrable one_le_two)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [map_sub, sub_sub_sub_comm]
  have hv : featureVariance q Φ = ∫ z, ‖Φ z - c‖ ^ 2 ∂q := featureVariance_eq hΦ
  have hPle : ∫ z, ‖P (Φ z - c)‖ ^ 2 ∂q ≤ featureVariance q Φ := by
    rw [hv]
    refine integral_mono hPG.norm.integrable_sq hG.norm.integrable_sq fun z => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le _) 2
  intro d u v hu hv'
  have hr0 : 0 ≤ ∫ z, ‖(Φ z - c) - P (Φ z - c)‖ ^ 2 ∂q := integral_nonneg fun _ => sq_nonneg _
  have hsplit (x y : H) : ⟪(featureCovariance q Φ - P ∘L featureCovariance q Φ ∘L P) x, y⟫ =
      ∫ z, ⟪(Φ z - c) - P (Φ z - c), x⟫ * ⟪(Φ z - c) - P (Φ z - c), y⟫ ∂q +
        ∫ z, ⟪(Φ z - c) - P (Φ z - c), x⟫ * ⟪P (Φ z - c), y⟫ ∂q +
          ∫ z, ⟪P (Φ z - c), x⟫ * ⟪(Φ z - c) - P (Φ z - c), y⟫ ∂q := by
    have h1 (f g : E → H) (hf : MemLp f 2 q) (hg : MemLp g 2 q) (x y : H) :
        Integrable (fun z => ⟪f z, x⟫ * ⟪g z, y⟫) q :=
      (hf.inner_const x).integrable_mul (hg.inner_const y)
    have h2 : Integrable (fun z => ⟪(Φ z - c) - P (Φ z - c), x⟫ * ⟪(Φ z - c) - P (Φ z - c), y⟫ +
        ⟪(Φ z - c) - P (Φ z - c), x⟫ * ⟪P (Φ z - c), y⟫) q :=
      (h1 _ _ hSG hSG x y).add (h1 _ _ hSG hPG x y)
    rw [sub_apply, inner_sub_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hP, U.inner_starProjection_left_eq_right, ← hP, inner_featureCovariance_eq_integral hΦ,
      inner_featureCovariance_eq_integral hΦ,
      ← integral_add (h1 _ _ hSG hSG x y) (h1 _ _ hSG hPG x y),
      ← integral_add h2 (h1 _ _ hPG hSG x y), ← integral_sub (h1 _ _ hG hG x y) (h1 _ _ hG hG _ _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h3 (w : H) : ⟪Φ z - c, P w⟫ = ⟪P (Φ z - c), w⟫ :=
      (U.inner_starProjection_left_eq_right (Φ z - c) w).symm
    beta_reduce
    rw [h3, h3, inner_sub_left (Φ z - c) _ x, inner_sub_left (Φ z - c) _ y]
    ring
  simp only [hsplit, Real.norm_eq_abs]
  have h1 := sum_abs_cross_le hSG hSG hu hv'
  have h2 := sum_abs_cross_le hSG hPG hu hv'
  have h3 := sum_abs_cross_le hPG hSG hu hv'
  rw [Real.mul_self_sqrt hr0] at h1
  have h4 : √(∫ z, ‖P (Φ z - c)‖ ^ 2 ∂q) ≤ √(featureVariance q Φ) := Real.sqrt_le_sqrt hPle
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg
    (∫ z, ‖(Φ z - c) - P (Φ z - c)‖ ^ 2 ∂q))
  refine (sum_le_sum fun i _ => abs_add_three _ _ _).trans ?_
  rw [sum_add_distrib, sum_add_distrib, hr]
  linarith



theorem traceNormLE_sub_compress_of_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {t : ℝ}
    (ht : ∫ z, ‖Φ z - U.starProjection (Φ z)‖ ^ 2 ∂q ≤ t) :
    TraceNormLE (featureCovariance q Φ -
        U.starProjection ∘L featureCovariance q Φ ∘L U.starProjection) (t + 2 * B * √t) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure q
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀)
  have h2 : MemLp Φ 2 q := memLp_two_of_norm_le hΦ hB q
  have h1 := (featureVariance_tail_le U q Φ).trans ht
  have h3 : √(featureVariance q Φ) ≤ B := (Real.sqrt_le_sqrt (featureVariance_le hB q)).trans
    (Real.sqrt_sq hB0).le
  refine traceNormLE_mono (traceNormLE_sub_compress U h2) (add_le_add h1 ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) (Real.sqrt_le_sqrt h1)
    (Real.sqrt_nonneg _) (by positivity)

end Block

section Coordinates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sub_starProjection_le (U : Submodule ℝ H) [U.HasOrthogonalProjection] (x : H) :
    ‖x - U.starProjection x‖ ≤ ‖x‖ := by
  rw [← U.starProjection_orthogonal_val x]
  exact Uᗮ.norm_starProjection_apply_le x



theorem traceNormLE_compress (U : Submodule ℝ H) [FiniteDimensional ℝ U] (A : H →L[ℝ] H) :
    TraceNormLE (U.starProjection ∘L A ∘L U.starProjection)
      (∑ k, ∑ l, |⟪A (stdOrthonormalBasis ℝ U k : H), (stdOrthonormalBasis ℝ U l : H)⟫|) := by
  set e := fun k => (stdOrthonormalBasis ℝ U k : H) with he
  have hP : U.starProjection = ∑ k, rankOne ℝ (e k) (e k) :=
    (stdOrthonormalBasis ℝ U).starProjection_eq_sum_rankOne
  have hn (k) : ‖e k‖ = 1 := (stdOrthonormalBasis ℝ U).orthonormal.1 k
  have h : U.starProjection ∘L A ∘L U.starProjection =
      ∑ k, ∑ l, ⟪A (e k), e l⟫ • rankOne ℝ (e l) (e k) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [hP, ContinuousLinearMap.comp_apply, sum_apply, smul_apply, rankOne_apply, map_sum,
      map_smul, smul_smul]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_smul, real_inner_comm (A (e k)), mul_comm]
  rw [h]
  refine traceNormLE_sum _ fun k _ => traceNormLE_sum _ fun l _ => ?_
  have h1 := traceNormLE_smul_abs (traceNormLE_rankOne (e l) (e k)) ⟪A (e k), e l⟫
  rwa [hn, hn, one_mul, mul_one] at h1

variable {E : Type*} [MeasurableSpace E] {Φ : E → H} {B : ℝ}



noncomputable def coordinateTests (Φ : E → H) (U : ℕ → Submodule ℝ H)
    [∀ j, FiniteDimensional ℝ (U j)] : Set (E → ℝ) :=
  (Set.range fun (j : ℕ) (y : E) => ‖Φ y - (U j).starProjection (Φ y)‖ ^ 2) ∪
    ((⋃ j, Set.range fun k (y : E) => ⟪Φ y, (stdOrthonormalBasis ℝ (U j) k : H)⟫) ∪
      ⋃ j, Set.range fun (k : Fin (Module.finrank ℝ (U j)) × Fin (Module.finrank ℝ (U j)))
        (y : E) => ⟪Φ y, (stdOrthonormalBasis ℝ (U j) k.1 : H)⟫ *
          ⟪Φ y, (stdOrthonormalBasis ℝ (U j) k.2 : H)⟫)

omit [MeasurableSpace E] in
theorem countable_coordinateTests (Φ : E → H) (U : ℕ → Submodule ℝ H)
    [∀ j, FiniteDimensional ℝ (U j)] : (coordinateTests Φ U).Countable :=
  (Set.countable_range _).union ((Set.countable_iUnion fun _ => Set.countable_range _).union
    (Set.countable_iUnion fun _ => Set.countable_range _))

theorem of_mem_coordinateTests (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    {U : ℕ → Submodule ℝ H} [∀ j, FiniteDimensional ℝ (U j)] {g : E → ℝ}
    (hg : g ∈ coordinateTests Φ U) : Measurable g ∧ ∃ C, ∀ y, |g y| ≤ C := by
  have hin (x : H) : Measurable fun y => ⟪Φ y, x⟫ := (hΦ.inner stronglyMeasurable_const).measurable
  have hle (x : H) (hx : ‖x‖ = 1) (y : E) : |⟪Φ y, x⟫| ≤ B := by
    have h := abs_real_inner_le_norm (Φ y) x
    rw [hx, mul_one] at h
    exact h.trans (hB y)
  rcases hg with ⟨j, rfl⟩ | hg | hg
  · refine ⟨((hΦ.sub ((U j).starProjection.continuous.comp_stronglyMeasurable hΦ)).norm.pow
      2).measurable, B ^ 2, fun y => ?_⟩
    beta_reduce
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (hB y)) 2
    exact norm_sub_starProjection_le (U j) (Φ y)
  · obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hg
    exact ⟨hin _, B, hle _ ((stdOrthonormalBasis ℝ (U j)).orthonormal.1 k)⟩
  · obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hg
    refine ⟨(hin _).mul (hin _), B * B, fun y => ?_⟩
    beta_reduce
    rw [abs_mul]
    exact mul_le_mul (hle _ ((stdOrthonormalBasis ℝ (U j)).orthonormal.1 k.1) y)
      (hle _ ((stdOrthonormalBasis ℝ (U j)).orthonormal.1 k.2) y) (abs_nonneg _)
      ((abs_nonneg _).trans (hle _ ((stdOrthonormalBasis ℝ (U j)).orthonormal.1 k.1) y))

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {p : Measure E} [IsProbabilityMeasure p]





theorem tendsto_traceNorm_of_coordinates {ι : Type*} {l : Filter ι} {q : ι → Measure E}
    [∀ i, IsProbabilityMeasure (q i)] (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (U : ℕ → Submodule ℝ H) [∀ j, FiniteDimensional ℝ (U j)]
    (hU : ∀ x, Tendsto (fun j => (U j).starProjection x) atTop (𝓝 x))
    (h : ∀ g ∈ coordinateTests Φ U, Tendsto (fun i => ∫ y, g y ∂(q i)) l (𝓝 (∫ y, g y ∂p))) :
    Tendsto (fun i => traceNorm (featureCovariance (q i) Φ - featureCovariance p Φ)) l (𝓝 0) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure p
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀)
  have h2 (r : Measure E) [IsProbabilityMeasure r] : MemLp Φ 2 r := memLp_two_of_norm_le hΦ hB r
  set t : ℕ → Measure E → ℝ := fun j r => ∫ y, ‖Φ y - (U j).starProjection (Φ y)‖ ^ 2 ∂r with ht
  have hlim : Tendsto (fun j => t j p) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := p)
      (F := fun j y => ‖Φ y - (U j).starProjection (Φ y)‖ ^ 2) (f := fun _ => 0) (fun _ => B ^ 2)
      (fun j => (of_mem_coordinateTests hΦ hB (U := U)
        (Or.inl ⟨j, rfl⟩)).1.aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_starProjection_le (U j) (Φ y)).trans (hB y)) 2)
      (ae_of_all _ fun y => by
        have h3 := (((hU (Φ y)).const_sub (Φ y)).norm).pow 2
        simpa using h3)
    simpa using h1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | ht
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' ht, ENNReal.ofReal_toReal_le⟩
  set F : ℝ → ℝ := fun s => s + 2 * B * √s with hF
  have hFc : Continuous F := continuous_id.add (continuous_const.mul Real.continuous_sqrt)
  have hF0 : F 0 = 0 := by simp [hF]
  have hj : Tendsto (fun j => F (t j p) + 0 + F (t j p)) atTop (𝓝 0) := by
    have h3 := (hFc.tendsto 0).comp hlim
    rw [hF0] at h3
    simpa using (h3.add_const 0).add h3
  obtain ⟨j, hj⟩ := (hj.eventually_lt_const hδ).exists
  set e := fun k => (stdOrthonormalBasis ℝ (U j) k : H) with he
  have hentry : Tendsto (fun i => ∑ k, ∑ l', |⟪(featureCovariance (q i) Φ - featureCovariance p Φ)
      (e k), e l'⟫|) l (𝓝 0) := by
    have h3 (k l') : Tendsto (fun i => |⟪(featureCovariance (q i) Φ - featureCovariance p Φ)
        (e k), e l'⟫|) l (𝓝 0) := by
      have h4 := h _ (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, (k, l'), rfl⟩)))
      have h5 := h _ (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨j, k, rfl⟩)))
      have h6 := h _ (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨j, l', rfl⟩)))
      have h7 (r : Measure E) [IsProbabilityMeasure r] (x : H) :
          ∫ y, ⟪Φ y, x⟫ ∂r = ⟪∫ y, Φ y ∂r, x⟫ := by
        simpa only [real_inner_comm x] using
          integral_inner (𝕜 := ℝ) ((h2 r).integrable one_le_two) x
      simp only [h7] at h5 h6
      have h8 := ((h4.sub (h5.mul h6)).sub_const
        (⟪featureCovariance p Φ (e k), e l'⟫)).abs
      rw [inner_featureCovariance (h2 p), sub_self, abs_zero] at h8
      refine h8.congr fun i => ?_
      rw [sub_apply, inner_sub_left, inner_featureCovariance (h2 (q i)),
        inner_featureCovariance (h2 p)]
    simpa using tendsto_finsetSum univ fun k _ => tendsto_finsetSum univ fun l' _ => h3 k l'
  have hi : Tendsto (fun i => F (t j (q i)) + ∑ k, ∑ l', |⟪(featureCovariance (q i) Φ -
      featureCovariance p Φ) (e k), e l'⟫| + F (t j p)) l (𝓝 (F (t j p) + 0 + F (t j p))) :=
    ((((hFc.tendsto _).comp (h _ (Or.inl ⟨j, rfl⟩))).add hentry).add_const _)
  filter_upwards [hi.eventually_lt_const hj] with i hi
  refine ((traceNorm_le_ofReal_iff hδ.le).2 (traceNormLE_mono ?_ hi.le)).trans hδε
  have h3 := traceNormLE_sub_compress_of_le (q := q i) (U j) hΦ hB (le_refl (t j (q i)))
  have h4 := traceNormLE_sub_compress_of_le (q := p) (U j) hΦ hB (le_refl (t j p))
  have h5 := traceNormLE_compress (U j) (featureCovariance (q i) Φ - featureCovariance p Φ)
  have h6 : featureCovariance (q i) Φ - featureCovariance p Φ =
      (featureCovariance (q i) Φ - (U j).starProjection ∘L featureCovariance (q i) Φ ∘L
        (U j).starProjection) + (U j).starProjection ∘L
          (featureCovariance (q i) Φ - featureCovariance p Φ) ∘L (U j).starProjection -
        (featureCovariance p Φ - (U j).starProjection ∘L featureCovariance p Φ ∘L
          (U j).starProjection) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have h7 := traceNormLE_sub (h3.add h5) h4
  rwa [← h6] at h7

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
variable (H) in


theorem exists_projections : ∃ U : ℕ → Submodule ℝ H, Monotone U ∧
    ∃ _ : ∀ j, FiniteDimensional ℝ (U j),
      ∀ x, Tendsto (fun j => (U j).starProjection x) atTop (𝓝 x) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  set U : ℕ → Submodule ℝ H := fun j => Submodule.span ℝ (d '' Set.Iio j) with hU
  have hfin (j : ℕ) : FiniteDimensional ℝ (U j) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio j).image d)
  have hmono : Monotone U := fun i j hij =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hij))
  refine ⟨U, hmono, hfin, fun x => Submodule.starProjection_tendsto_self U hmono x ?_⟩
  intro y _
  have h1 : Set.range d ⊆ (⨆ j, U j : Submodule ℝ H) := by
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (i + 1)
      (Submodule.subset_span ⟨i, Set.mem_Iio.2 i.lt_succ_self, rfl⟩)
  exact closure_mono h1 (hd y)




theorem ae_tendsto_traceNorm_of_coordinates {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {q : ℕ → Ω → Measure E} [∀ n ω, IsProbabilityMeasure (q n ω)] (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (h : ∀ g : E → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, g y ∂(q n ω)) atTop (𝓝 (∫ y, g y ∂p))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => traceNorm (featureCovariance (q n ω) Φ - featureCovariance p Φ))
      atTop (𝓝 0) := by
  obtain ⟨U, -, hfin, hU⟩ := exists_projections H
  filter_upwards [(ae_ball_iff (countable_coordinateTests Φ U)).2 fun g hg =>
    h g (of_mem_coordinateTests hΦ hB hg).1 (of_mem_coordinateTests hΦ hB hg).2] with ω hω
  exact tendsto_traceNorm_of_coordinates hΦ hB U hU hω

end Coordinates

end CovarianceLoss.Intervention
