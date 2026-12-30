import CovarianceLoss.BergerCorollary.PartialBrownian
import CovarianceLoss.TraceClass.SquareRoot
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

















namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling GaussianInterval Function
open scoped Topology RealInnerProductSpace NNReal ENNReal

section Series

variable {H : Type*} [NormedAddCommGroup H] {v : ℕ → H} {φ : ℕ → ℕ}

 
theorem exists_fast_indices (hv : Summable fun j => ‖v j‖ ^ 2) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ k, ∑' j, ‖v j‖ ^ 2 - ∑ j ∈ range (φ k), ‖v j‖ ^ 2 ≤ (1 / 4) ^ (k + 1) := by
  refine extraction_forall_of_eventually (P := fun k n =>
    ∑' j, ‖v j‖ ^ 2 - ∑ j ∈ range n, ‖v j‖ ^ 2 ≤ (1 / 4) ^ (k + 1)) fun k => ?_
  have h := (tendsto_const_nhds (x := ∑' j, ‖v j‖ ^ 2)).sub hv.hasSum.tendsto_sum_nat
  rw [sub_self] at h
  exact h.eventually_le_const (by positivity)

theorem eLpNorm_two_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → H}
    (hf : MemLp f 2 P) : eLpNorm f 2 P = ENNReal.ofReal √(∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sqrt_eq_rpow, one_div]

variable [InnerProductSpace ℝ H]

 
theorem eLpNorm_partialBrownian_sub_lt (hv : Summable fun j => ‖v j‖ ^ 2) (hφ : StrictMono φ)
    (h : ∀ k, ∑' j, ‖v j‖ ^ 2 - ∑ j ∈ range (φ k), ‖v j‖ ^ 2 ≤ (1 / 4) ^ (k + 1)) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    eLpNorm (partialBrownian v (φ n) s - partialBrownian v (φ m) s) 2 brownianSeqLaw <
      ENNReal.ofReal ((1 / 2) ^ N) := by
  wlog hnm : m ≤ n generalizing n m
  · rw [eLpNorm_sub_comm]
    exact this m n hm hn (le_of_not_ge hnm)
  have h1 : ∑ j ∈ range (φ n), ‖v j‖ ^ 2 ≤ ∑' j, ‖v j‖ ^ 2 :=
    hv.sum_le_tsum _ fun j _ => sq_nonneg _
  have h2 : ∑ j ∈ range (φ N), ‖v j‖ ^ 2 ≤ ∑ j ∈ range (φ m), ‖v j‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (hφ.monotone hm)) fun j _ _ => sq_nonneg _
  have h3 : ∑ j ∈ range (φ m), ‖v j‖ ^ 2 ≤ ∑ j ∈ range (φ n), ‖v j‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (hφ.monotone hnm)) fun j _ _ => sq_nonneg _
  have h4 : ∫ ω, ‖partialBrownian v (φ n) s ω - partialBrownian v (φ m) s ω‖ ^ 2 ∂brownianSeqLaw ≤
      (1 / 4) ^ (N + 1) := by
    rw [integral_norm_partialBrownian_sub_sq v hs.1.le (hφ.monotone hnm)]
    refine (mul_le_of_le_one_left (sub_nonneg.2 h3) hs.2).trans ?_
    linarith [h N]
  rw [eLpNorm_two_eq ((memLp_partialBrownian v _ s).sub (memLp_partialBrownian v _ s))]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    ((Real.sqrt_lt' (by positivity)).2 (lt_of_le_of_lt h4 ?_))
  have h5 : ((1 / 2 : ℝ) ^ N) ^ 2 = (1 / 4) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h5, pow_succ]
  have h6 : (0 : ℝ) < (1 / 4) ^ N := by positivity
  linarith

variable [CompleteSpace H]




theorem exists_seriesBrownian (hv : Summable fun j => ‖v j‖ ^ 2) :
    ∃ (φ : ℕ → ℕ) (W : ℝ → (ℕ → ℝ≥0 → ℝ) → H), StrictMono φ ∧ StronglyMeasurable (uncurry W) ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, MemLp (W s) 2 brownianSeqLaw ∧
        Tendsto (fun k => ∫ ω, ‖partialBrownian v (φ k) s ω - W s ω‖ ^ 2 ∂brownianSeqLaw) atTop
          (𝓝 0) := by
  obtain ⟨φ, hφ, h⟩ := exists_fast_indices hv
  set W : ℝ → (ℕ → ℝ≥0 → ℝ) → H := fun s ω =>
    limUnder atTop fun k => partialBrownian v (φ k) s ω with hWdef
  have hWm : StronglyMeasurable (uncurry W) :=
    StronglyMeasurable.limUnder fun k => stronglyMeasurable_partialBrownian v (φ k)
  refine ⟨φ, W, hφ, hWm, fun s hs => ?_⟩
  have hX (k : ℕ) := memLp_partialBrownian v (φ k) s
  have hB : ∑' i : ℕ, ENNReal.ofReal ((1 / 2) ^ i) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hc := fun N n m hn hm => eLpNorm_partialBrownian_sub_lt hv hφ h hs N n m hn hm
  have h1 : ∀ᵐ ω ∂brownianSeqLaw,
      Tendsto (fun k => partialBrownian v (φ k) s ω) atTop (𝓝 (W s ω)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm (fun k => (hX k).aestronglyMeasurable)
      one_le_two hB hc] with ω hω
    exact tendsto_nhds_limUnder hω
  have h2 := Lp.cauchy_tendsto_of_tendsto (fun k => (hX k).aestronglyMeasurable) (W s) hB hc h1
  have h3 : MemLp (W s) 2 brownianSeqLaw := Lp.memLp_of_cauchy_tendsto one_le_two hX (W s) h2
  refine ⟨h3, ?_⟩
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h5 := h4.pow 2
  rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h5
  refine h5.congr fun k => ?_
  rw [Function.comp_apply, eLpNorm_two_eq ((hX k).sub h3),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  rfl

end Series

section Process

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : ℕ → H} {φ : ℕ → ℕ}
  {W : ℝ → (ℕ → ℝ≥0 → ℝ) → H}

 
theorem tendsto_integral_sq_sum_inner (hW : ∀ s ∈ Set.Ioc (0 : ℝ) 1, MemLp (W s) 2 brownianSeqLaw ∧
      Tendsto (fun k => ∫ ω, ‖partialBrownian v (φ k) s ω - W s ω‖ ^ 2 ∂brownianSeqLaw) atTop
        (𝓝 0)) {κ : Type*} (I : Finset κ) (u : κ → H) (r : κ → Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun k => ∫ ω, (∑ i ∈ I, ⟪u i, partialBrownian v (φ k) (r i) ω⟫ -
      ∑ i ∈ I, ⟪u i, W (r i) ω⟫) ^ 2 ∂brownianSeqLaw) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (#I : ℝ) * ∑ i ∈ I, ‖u i‖ ^ 2 *
      ∫ ω, ‖partialBrownian v (φ k) (r i) ω - W (r i) ω‖ ^ 2 ∂brownianSeqLaw) atTop (𝓝 0) := by
    have h := (tendsto_finsetSum I fun i _ =>
      ((hW (r i) (r i).2).2.const_mul (‖u i‖ ^ 2))).const_mul (#I : ℝ)
    simpa only [mul_zero, sum_const_zero] using h
  refine squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _) (fun k => ?_) h1
  have hi (i : κ) : MemLp (fun ω => partialBrownian v (φ k) (r i) ω - W (r i) ω) 2
      brownianSeqLaw := (memLp_partialBrownian v _ _).sub (hW (r i) (r i).2).1
  have hsum : Integrable (fun ω => (#I : ℝ) * ∑ i ∈ I, ‖u i‖ ^ 2 *
      ‖partialBrownian v (φ k) (r i) ω - W (r i) ω‖ ^ 2) brownianSeqLaw :=
    (integrable_finsetSum _ fun i _ =>
      ((hi i).integrable_norm_pow two_ne_zero).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hsum
    (ae_of_all _ fun ω => ?_)).trans (le_of_eq ?_)
  · beta_reduce
    rw [← sum_sub_distrib]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
    rw [← inner_sub_right, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  · rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      ((hi i).integrable_norm_pow two_ne_zero).const_mul _]
    simp only [integral_const_mul]

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem map_sum_inner_eq_gaussianReal (hW : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      MemLp (W s) 2 brownianSeqLaw ∧ Tendsto (fun k =>
        ∫ ω, ‖partialBrownian v (φ k) s ω - W s ω‖ ^ 2 ∂brownianSeqLaw) atTop (𝓝 0))
    {κ : Type*} [Fintype κ] (u : κ → H) (r : κ → Set.Ioc (0 : ℝ) 1) :
    brownianSeqLaw.map (fun ω => ∑ i, ⟪u i, W (r i) ω⟫) =
      gaussianReal 0 (∫ ω, (∑ i, ⟪u i, W (r i) ω⟫) ^ 2 ∂brownianSeqLaw).toNNReal := by
  refine map_eq_gaussianReal_of_tendsto (Y := fun k ω =>
    ∑ i, ⟪u i, partialBrownian v (φ k) (r i) ω⟫)
    (memLp_finsetSum _ fun i _ => (hW (r i) (r i).2).1.const_inner (𝕜 := ℝ) (u i)) (fun k => ?_)
    (fun k => ?_) (tendsto_integral_sq_sum_inner hW Finset.univ u r)
  · exact (((isGaussianProcess_partialBrownian v (φ k)).comp_right r).comp_left
      fun i => innerSL ℝ (u i)).hasGaussianLaw_fun_sum (I := Finset.univ)
  · rw [integral_finsetSum _ fun i _ =>
      ((memLp_partialBrownian v (φ k) (r i)).const_inner (𝕜 := ℝ) (u i)).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => integral_partialBrownian v (φ k) (r i) (u i)

 
theorem isGaussianProcess_of_series (hW : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      MemLp (W s) 2 brownianSeqLaw ∧ Tendsto (fun k =>
        ∫ ω, ‖partialBrownian v (φ k) s ω - W s ω‖ ^ 2 ∂brownianSeqLaw) atTop (𝓝 0)) :
    IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) brownianSeqLaw where
  hasGaussianLaw I := by
    classical
    have hm : AEMeasurable (fun ω => I.restrict fun s : Set.Ioc (0 : ℝ) 1 => W s ω)
        brownianSeqLaw := AEMeasurable.of_eval fun i =>
      (hW i.1 i.1.2).1.aestronglyMeasurable.aemeasurable
    refine ⟨hm, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    set u : I → H := fun i => (InnerProductSpace.toDual ℝ H).symm
      (L ∘L ContinuousLinearMap.single ℝ (fun _ : I => H) i) with hu
    have h1 (w : I → H) : L w = ∑ i, ⟪u i, w i⟫ := by
      conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu, InnerProductSpace.toDual_symm_apply]
      rfl
    refine ⟨0, (∫ ω, (∑ i : I, ⟪u i, W (i.1 : ℝ) ω⟫) ^ 2 ∂brownianSeqLaw).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
    refine Eq.trans ?_ (map_sum_inner_eq_gaussianReal hW u fun i : I => i.1)
    congr 1
    funext ω
    exact h1 _

 
theorem brownianMoments_of_series (hφ : StrictMono φ) (hWm : StronglyMeasurable (uncurry W))
    (hW : ∀ s ∈ Set.Ioc (0 : ℝ) 1, MemLp (W s) 2 brownianSeqLaw ∧ Tendsto (fun k =>
      ∫ ω, ‖partialBrownian v (φ k) s ω - W s ω‖ ^ 2 ∂brownianSeqLaw) atTop (𝓝 0))
    {S : H →L[ℝ] H} (hS : ∀ x y, HasSum (fun j => ⟪x, v j⟫ * ⟪y, v j⟫) ⟪x, S y⟫) :
    BrownianMoments brownianSeqLaw S W where
  measurable := hWm
  memLp s hs x := (hW s hs).1.const_inner (𝕜 := ℝ) x
  centred s hs x := by
    have h := map_sum_inner_eq_gaussianReal hW (fun _ : Unit => x) fun _ => ⟨s, hs⟩
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    have hm : AEMeasurable (fun ω => ⟪x, W s ω⟫) brownianSeqLaw :=
      ((hW s hs).1.const_inner (𝕜 := ℝ) x).aestronglyMeasurable.aemeasurable
    rw [← integral_map hm (f := fun r : ℝ => r) measurable_id.aestronglyMeasurable, h,
      integral_id_gaussianReal]
  moment s hs t ht x y := by
    have hlim (z : H) : Tendsto (fun k => ∫ ω, (⟪x, partialBrownian v (φ k) s ω⟫ +
        ⟪z, partialBrownian v (φ k) t ω⟫) ^ 2 ∂brownianSeqLaw) atTop
          (𝓝 (∫ ω, (⟪x, W s ω⟫ + ⟪z, W t ω⟫) ^ 2 ∂brownianSeqLaw)) := by
      have h := tendsto_integral_sq_sum_inner hW Finset.univ ![x, z] ![⟨s, hs⟩, ⟨t, ht⟩]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact tendsto_integral_sq (((hW s hs).1.const_inner (𝕜 := ℝ) x).add
        ((hW t ht).1.const_inner (𝕜 := ℝ) z)) (fun k =>
          ((memLp_partialBrownian v (φ k) s).const_inner (𝕜 := ℝ) x).add
            ((memLp_partialBrownian v (φ k) t).const_inner (𝕜 := ℝ) z)) h
    have hpol {f g : (ℕ → ℝ≥0 → ℝ) → ℝ} (hf : MemLp f 2 brownianSeqLaw)
        (hg : MemLp g 2 brownianSeqLaw) : ∫ ω, (f ω + g ω) ^ 2 ∂brownianSeqLaw -
          ∫ ω, (f ω + -g ω) ^ 2 ∂brownianSeqLaw = 4 * ∫ ω, f ω * g ω ∂brownianSeqLaw := by
      have i1 : Integrable (fun ω => (f ω + g ω) ^ 2) brownianSeqLaw := (hf.add hg).integrable_sq
      have i2 : Integrable (fun ω => (f ω + -g ω) ^ 2) brownianSeqLaw :=
        (hf.add hg.neg).integrable_sq
      rw [← integral_sub i1 i2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      ring
    have h1 := (hlim y).sub (hlim (-y))
    simp only [inner_neg_left] at h1
    rw [hpol ((hW s hs).1.const_inner (𝕜 := ℝ) x) ((hW t ht).1.const_inner (𝕜 := ℝ) y)] at h1
    simp only [hpol ((memLp_partialBrownian v _ s).const_inner (𝕜 := ℝ) x)
      ((memLp_partialBrownian v _ t).const_inner (𝕜 := ℝ) y),
      integral_partialBrownian_mul v _ hs.1.le ht.1.le] at h1
    have h2 := (((hS x y).tendsto_sum_nat.comp hφ.tendsto_atTop).const_mul (min s t)).const_mul 4
    exact mul_left_cancel₀ four_ne_zero (tendsto_nhds_unique h1 h2)

end Process

section Existence

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {S : H →L[ℝ] H} {τ : ℝ}
  {ι : Type*}




theorem exists_hilbertBrownian (hS : S.IsPositive) (b : HilbertBasis ι ℝ H)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) :
    ∃ W : ℝ → (ℕ → ℝ≥0 → ℝ) → H, BrownianMoments brownianSeqLaw S W ∧
      IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) brownianSeqLaw := by
  have hc : Countable ι := HilbertCoupling.countable_orthonormal b.orthonormal
  have : Encodable ι := Encodable.ofCountable ι
  obtain ⟨R, hR, hRS, -⟩ := TraceClass.exists_positive_sqrt
    (C := TraceClass.Operator.ofLE S (TraceClass.traceNormLE_of_diagonal hS b hτ)) hS
  have hR' (x y : H) : ⟪R x, y⟫ = ⟪x, R y⟫ := hR.1 x y
  have hRS' (x : H) : R (R x) = S x := congrArg (fun A : H →L[ℝ] H => A x) hRS
  set v : ℕ → H := extend Encodable.encode (fun i => R (b i)) 0 with hv
  have he : Injective (Encodable.encode : ι → ℕ) := Encodable.encode_injective
  have hext {F : H → ℝ} (hF : F 0 = 0) : (fun j => F (v j)) =
      extend Encodable.encode (fun i => F (R (b i))) 0 := by
    funext j
    by_cases hj : ∃ i : ι, Encodable.encode i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hv, he.extend_apply, he.extend_apply]
    · rw [hv, extend_apply' _ _ _ hj, extend_apply' _ _ _ hj, Pi.zero_apply, Pi.zero_apply, hF]
  have h1 : Summable fun j => ‖v j‖ ^ 2 := by
    rw [hext (F := fun x => ‖x‖ ^ 2) (by simp)]
    refine ((hasSum_extend_zero he).2 (hτ.congr_fun fun i => ?_)).summable
    rw [← real_inner_self_eq_norm_sq, hR', hRS', real_inner_comm]
  have h2 (x y : H) : HasSum (fun j => ⟪x, v j⟫ * ⟪y, v j⟫) ⟪x, S y⟫ := by
    rw [hext (F := fun z => ⟪x, z⟫ * ⟪y, z⟫) (by simp)]
    refine (hasSum_extend_zero he).2 ?_
    have h3 := b.hasSum_inner_mul_inner (R x) (R y)
    rw [hR', hRS'] at h3
    refine h3.congr_fun fun i => ?_
    rw [← hR' x, ← hR' y, real_inner_comm (R y)]
  obtain ⟨φ, W, hφ, hWm, hW⟩ := exists_seriesBrownian h1
  exact ⟨W, brownianMoments_of_series hφ hWm hW h2, isGaussianProcess_of_series hW⟩

end Existence

end CovarianceLoss.BergerCorollary
