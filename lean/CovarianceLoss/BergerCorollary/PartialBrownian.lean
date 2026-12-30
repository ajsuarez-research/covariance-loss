import CovarianceLoss.GaussianInterval.PosteriorLaw
import CovarianceLoss.LocalizedSampling.VectorBrownian














namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling GaussianInterval Function
open scoped Topology RealInnerProductSpace NNReal ENNReal

section Law

 
noncomputable def brownianSeqLaw : Measure (ℕ → ℝ≥0 → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianLimit

noncomputable instance : IsProbabilityMeasure brownianSeqLaw := by
  unfold brownianSeqLaw
  infer_instance

theorem map_prefix_brownianSeqLaw (n : ℕ) :
    brownianSeqLaw.map (samplePrefix n) = brownianLaw (Fin n) := map_samplePrefix gaussianLimit n

theorem memLp_brownianSeq_eval (s : ℝ≥0) (j : ℕ) :
    MemLp (fun ω : ℕ → ℝ≥0 → ℝ => brownian s (ω j)) 2 brownianSeqLaw :=
  ((isGaussianProcess_brownian.hasGaussianLaw_eval s).memLp_two).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianLimit) j)

 
theorem integral_brownianSeq_mul (s t : ℝ≥0) (j k : ℕ) :
    ∫ ω, brownian s (ω j) * brownian t (ω k) ∂brownianSeqLaw =
      if j = k then ((min s t : ℝ≥0) : ℝ) else 0 := by
  have hj : j < max j k + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hk : k < max j k + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have h := integral_brownian_mul (ι := Fin (max j k + 1)) s t ⟨j, hj⟩ ⟨k, hk⟩
  rw [← map_prefix_brownianSeqLaw, integral_map (measurable_samplePrefix _).aemeasurable] at h
  · simp only [Fin.mk.injEq] at h
    exact h
  · exact (((measurable_brownian s).comp (measurable_pi_apply _)).mul
      ((measurable_brownian t).comp (measurable_pi_apply _))).aestronglyMeasurable

end Law

section Partial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : ℕ → H} {s : ℝ}

 
noncomputable def partialBrownian (v : ℕ → H) (n : ℕ) (s : ℝ) (ω : ℕ → ℝ≥0 → ℝ) : H :=
  vectorBrownian (fun j : Fin n => v j) s (samplePrefix n ω)

theorem partialBrownian_eq (v : ℕ → H) (n : ℕ) (s : ℝ) (ω : ℕ → ℝ≥0 → ℝ) :
    partialBrownian v n s ω = ∑ j ∈ range n, brownian s.toNNReal (ω j) • v j :=
  (Finset.sum_range fun j => brownian s.toNNReal (ω j) • v j).symm

theorem stronglyMeasurable_partialBrownian (v : ℕ → H) (n : ℕ) :
    StronglyMeasurable (uncurry (partialBrownian v n)) := by
  have e : uncurry (partialBrownian v n) = uncurry (vectorBrownian fun j : Fin n => v j) ∘
      fun z : ℝ × (ℕ → ℝ≥0 → ℝ) => (z.1, samplePrefix n z.2) := rfl
  rw [e]
  exact (stronglyMeasurable_vectorBrownian _).comp_measurable
    (measurable_fst.prodMk ((measurable_samplePrefix n).comp measurable_snd))

theorem memLp_partialBrownian (v : ℕ → H) (n : ℕ) (s : ℝ) :
    MemLp (partialBrownian v n s) 2 brownianSeqLaw := by
  have h : MemLp (fun ω => ∑ j ∈ range n, brownian s.toNNReal (ω j) • v j) 2 brownianSeqLaw :=
    memLp_finsetSum _ fun j _ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (v j)).comp_memLp' (memLp_brownianSeq_eval _ j)
  exact h.congr_norm ((stronglyMeasurable_partialBrownian v n).comp_measurable
    measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [partialBrownian_eq])

 
theorem integral_partialBrownian_mul (v : ℕ → H) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : H) :
    ∫ ω, ⟪x, partialBrownian v n s ω⟫ * ⟪y, partialBrownian v n t ω⟫ ∂brownianSeqLaw =
      min s t * ∑ j ∈ range n, ⟪x, v j⟫ * ⟪y, v j⟫ := by
  have e (ω : ℕ → ℝ≥0 → ℝ) : ⟪x, partialBrownian v n s ω⟫ * ⟪y, partialBrownian v n t ω⟫ =
      ∑ j ∈ range n, ∑ k ∈ range n, (⟪x, v j⟫ * ⟪y, v k⟫) *
        (brownian s.toNNReal (ω j) * brownian t.toNNReal (ω k)) := by
    rw [partialBrownian_eq, partialBrownian_eq, inner_sum, inner_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right]
    ring
  have hi (j k : ℕ) : Integrable (fun ω : ℕ → ℝ≥0 → ℝ => (⟪x, v j⟫ * ⟪y, v k⟫) *
      (brownian s.toNNReal (ω j) * brownian t.toNNReal (ω k))) brownianSeqLaw :=
    ((memLp_brownianSeq_eval _ j).integrable_mul (memLp_brownianSeq_eval _ k)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => hi j k, sum_eq_single_of_mem j hj]
  · rw [integral_const_mul, integral_brownianSeq_mul, ite_eq_left rfl, NNReal.coe_min,
      Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht]
    ring
  · intro k _ hk
    rw [integral_const_mul, integral_brownianSeq_mul, ite_eq_right (Ne.symm hk), mul_zero]

theorem integral_partialBrownian (v : ℕ → H) (n : ℕ) (s : ℝ) (x : H) :
    ∫ ω, ⟪x, partialBrownian v n s ω⟫ ∂brownianSeqLaw = 0 := by
  have h0 (j : ℕ) : ∫ ω : ℕ → ℝ≥0 → ℝ, brownian s.toNNReal (ω j) ∂brownianSeqLaw = 0 := by
    have h := integral_brownian_eval (ι := Fin (j + 1)) s.toNNReal ⟨j, j.lt_succ_self⟩
    rw [← map_prefix_brownianSeqLaw, integral_map (measurable_samplePrefix _).aemeasurable] at h
    · exact h
    · exact ((measurable_brownian _).comp (measurable_pi_apply _)).aestronglyMeasurable
  simp only [partialBrownian_eq, inner_sum, real_inner_smul_right]
  rw [integral_finsetSum _ fun j _ =>
    ((memLp_brownianSeq_eval _ j).integrable one_le_two).mul_const _]
  exact sum_eq_zero fun j _ => by rw [integral_mul_const, h0, zero_mul]

 
theorem integral_norm_partialBrownian_sub_sq (v : ℕ → H) (hs : 0 ≤ s) {n m : ℕ} (h : n ≤ m) :
    ∫ ω, ‖partialBrownian v m s ω - partialBrownian v n s ω‖ ^ 2 ∂brownianSeqLaw =
      s * (∑ j ∈ range m, ‖v j‖ ^ 2 - ∑ j ∈ range n, ‖v j‖ ^ 2) := by
  have e (ω : ℕ → ℝ≥0 → ℝ) : ‖partialBrownian v m s ω - partialBrownian v n s ω‖ ^ 2 =
      ∑ j ∈ Ico n m, ∑ k ∈ Ico n m, ⟪v j, v k⟫ *
        (brownian s.toNNReal (ω j) * brownian s.toNNReal (ω k)) := by
    rw [partialBrownian_eq, partialBrownian_eq, ← sum_Ico_eq_sub _ h, ← real_inner_self_eq_norm_sq,
      sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hi (j k : ℕ) : Integrable (fun ω : ℕ → ℝ≥0 → ℝ => ⟪v j, v k⟫ *
      (brownian s.toNNReal (ω j) * brownian s.toNNReal (ω k))) brownianSeqLaw :=
    ((memLp_brownianSeq_eval _ j).integrable_mul (memLp_brownianSeq_eval _ k)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k,
    ← sum_Ico_eq_sub _ h, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => hi j k, sum_eq_single_of_mem j hj]
  · rw [integral_const_mul, integral_brownianSeq_mul, ite_eq_left rfl, min_self,
      Real.coe_toNNReal _ hs, real_inner_self_eq_norm_sq, mul_comm]
  · intro k _ hk
    rw [integral_const_mul, integral_brownianSeq_mul, ite_eq_right (Ne.symm hk), mul_zero]

 
theorem isGaussianProcess_partialBrownian [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (v : ℕ → H) (n : ℕ) :
    IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => partialBrownian v n s) brownianSeqLaw where
  hasGaussianLaw I := by
    have h1 := (isGaussianProcess_vectorBrownian fun j : Fin n => v j).hasGaussianLaw I
    have h2 := h1.isGaussian_map
    have hm := h1.aemeasurable
    rw [← map_prefix_brownianSeqLaw] at h2 hm
    rw [AEMeasurable.map_map_of_aemeasurable hm (measurable_samplePrefix n).aemeasurable] at h2
    exact h2.hasGaussianLaw (hm.comp_aemeasurable (measurable_samplePrefix n).aemeasurable)

end Partial

end CovarianceLoss.BergerCorollary
