import CovarianceLoss.IntegrableContinuation
import CovarianceLoss.TraceClass.OneStep























namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open Operator
open scoped Topology ENNReal

universe u v

section Conditional

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]

 
theorem condExp_continuation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : X) (k : ℕ) {G : History X E k × E → F} (hG : StronglyMeasurable G)
    (hi : Integrable (fun y : ℕ → E => G (withStart h k y, y k)) (continuation q h)) :
    (continuation q h)[fun y => G (withStart h k y, y k) | futureFiltration E h k]
      =ᵐ[continuation q h] fun y => ∫ e, G (withStart h k y, e) ∂(q k (withStart h k y)) := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib (measurable_withStart h k)
    (measurable_pi_apply k).aemeasurable hG hi
  have h2 := ae_of_ae_map (measurable_withStart h k).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_withStart h k).aemeasurable
      (measurable_pi_apply k).aemeasurable).mp (continuation_draw q h k))
  refine h1.trans ?_
  filter_upwards [h2] with y hy
  rw [hy]

 
theorem condExp_next {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : X) (k : ℕ) {f : History X E (k + 1) → F} (hf : StronglyMeasurable f)
    (hi : Integrable f ((continuation q h).map (withStart h (k + 1)))) :
    (continuation q h)[fun y => f (withStart h (k + 1) y) | futureFiltration E h k]
      =ᵐ[continuation q h] fun y =>
        ∫ e, f (append (withStart h k y, e)) ∂q k (withStart h k y) := by
  have h1 : ∀ y : ℕ → E, f (withStart h (k + 1) y) = f (append (withStart h k y, y k)) :=
    fun y => congrArg f (withStart_succ h k y)
  have h2 : Integrable (fun y => f (withStart h (k + 1) y)) (continuation q h) :=
    hi.comp_measurable (measurable_withStart h (k + 1))
  exact (condExp_congr_ae (ae_of_all _ h1)).trans
    (condExp_continuation (G := fun p => f (append p)) h k (hf.comp_measurable measurable_append)
      (h2.congr (ae_of_all _ h1)))

end Conditional

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ) (x : Fin n → E)

 
noncomputable def historyLaw (k : ℕ) : Measure (History (Fin n → E) E k) :=
  (continuation (R.future n) x).map (withStart x k)

instance (k : ℕ) : IsProbabilityMeasure (historyLaw R n x k) :=
  inferInstanceAs (IsProbabilityMeasure ((continuation (R.future n) x).map _))

include ha in
 
theorem future_comp_historyLaw (k : ℕ) :
    R.future n k ∘ₘ historyLaw R n x k = R.opinion n x := by
  have hs : 0 ≤ a + n := by positivity
  refine Measure.ext fun A hA => ?_
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hB : ∀ y, |A.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ A <;> simp [hy]
  have h1 := (R.harmonicSteps n).harmonicPath hs hf hB x
  have h2 : ∀ k y, pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k y =
      (R.future n k (withStart x k y)).real A := fun k y => by
    rw [pathMean, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have h3 : ∫ y, pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k y
      ∂continuation (R.future n) x = (R.opinion n x).real A := by
    induction k with
    | zero =>
      have h4 := integral_congr_ae h1.mean_start
      rw [h4, integral_const, probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul,
        mul_one, R.future_zero]
    | succ k ih =>
      have h4 := integral_condExp ((futureFiltration E x).le k)
        (f := fun y => pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x (k + 1) y -
          pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k y)
        (μ := continuation (R.future n) x)
      rw [integral_congr_ae (h1.mean_centred k),
        integral_sub ((h1.memLp_mean _ 1).integrable le_rfl)
          ((h1.memLp_mean _ 1).integrable le_rfl), ih] at h4
      simp only [Pi.zero_apply, integral_zero] at h4
      linarith
  have hm : Measurable fun z => R.future n k z A := (R.future n k).measurable_coe hA
  rw [Measure.bind_apply hA (R.future n k).aemeasurable, historyLaw,
    lintegral_map hm (measurable_withStart x k)]
  simp only [h2] at h3
  have h5 : ∀ y, R.future n k (withStart x k y) A =
      ENNReal.ofReal ((R.future n k (withStart x k y)).real A) := fun y =>
    (ofReal_measureReal (measure_ne_top _ _)).symm
  simp only [h5]
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun y => measureReal_nonneg), h3,
    ofReal_measureReal (measure_ne_top _ _)]
  exact ((h1.memLp_mean k 1).integrable le_rfl).congr (ae_of_all _ (h2 k))

section Feature

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : E → H)

 
noncomputable def pathMeanOf (k : ℕ) (y : ℕ → E) : H := ∫ e, Φ e ∂R.future n k (withStart x k y)

 
noncomputable def pathSecond (k : ℕ) (y : ℕ → E) : Operator H :=
  ∫ e, tensor (Φ e) (Φ e) ∂R.future n k (withStart x k y)

 
noncomputable def pathCovariance (k : ℕ) (y : ℕ → E) : Operator H :=
  covariance (R.future n k (withStart x k y)) Φ

 
noncomputable def pathDeficit (k : ℕ) (y : ℕ → E) : Operator H :=
  deficit (R.future n k (withStart x k y)) ((R.futureSmoothing n k).sectR (withStart x k y)) Φ



noncomputable def pathPotential (k : ℕ) (y : ℕ → E) : Operator H :=
  potential (a + n + k + 1) (∫ e, Φ e ∂R.opinion n x) (R.future n k (withStart x k y)) Φ

end Feature

section Step

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

 
theorem gain_mem {a : ℝ} (ha : 0 < a) (n k : ℕ) : 0 < a + n + k + 1 ∧ 0 ≤ (a + n + k + 1)⁻¹ ∧
    (a + n + k + 1)⁻¹ ≤ 1 := by
  have h1 : 0 < a + n + k + 1 := by positivity
  exact ⟨h1, (inv_pos.2 h1).le, inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))⟩

include ha

omit [InnerProductSpace ℝ H] in
theorem memLp_comp_historyLaw (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    MemLp Φ 2 (R.future n k ∘ₘ historyLaw R n x k) := by
  rwa [future_comp_historyLaw R ha]

omit [InnerProductSpace ℝ H] in
theorem ae_history_memLp (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    ∀ᵐ y ∂continuation (R.future n) x, MemLp Φ 2 (R.future n k (withStart x k y)) :=
  ae_of_ae_map (measurable_withStart x k).aemeasurable
    (ae_memLp hΦ (memLp_comp_historyLaw R ha n x hi k))

theorem integrable_pathSecond (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    Integrable (pathSecond R n x Φ k) (continuation (R.future n) x) := by
  have h1 := memLp_comp_historyLaw R ha n x hi k
  exact (integrable_feature_mean (integrable_tensor h1 h1)).comp_measurable
    (measurable_withStart x k)

variable [CompleteSpace H]

theorem memLp_pathMeanOf (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    MemLp (pathMeanOf R n x Φ k) 2 (continuation (R.future n) x) :=
  (memLp_feature_mean (memLp_comp_historyLaw R ha n x hi k)).comp_measurePreserving
    ⟨measurable_withStart x k, rfl⟩

variable (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))

include hΦ hi

 
theorem condExp_pathSecond_step (k : ℕ) :
    (continuation (R.future n) x)[pathSecond R n x Φ (k + 1) | futureFiltration E x k]
      =ᵐ[continuation (R.future n) x] pathSecond R n x Φ k := by
  have h1 := memLp_comp_historyLaw R ha n x hi (k + 1)
  have h2 := condExp_next (q := R.future n) x k
    (f := fun z => ∫ e, tensor (Φ e) (Φ e) ∂R.future n (k + 1) z)
    ((continuous_tensor_self.comp_stronglyMeasurable hΦ).integral_kernel (κ := R.future n (k + 1)))
    (integrable_feature_mean (integrable_tensor h1 h1))
  obtain ⟨-, h3, h4⟩ := gain_mem ha n k
  refine h2.trans ?_
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact integral_secondMoment_step ((R.harmonicSteps n).invariant k _) hΦ hy h3 h4
    ((R.harmonicSteps n).update k _)

theorem martingale_pathSecond :
    Martingale (pathSecond R n x Φ) (futureFiltration E x) (continuation (R.future n) x) :=
  martingale_nat (fun k => ((continuous_tensor_self.comp_stronglyMeasurable hΦ).integral_kernel
      (κ := R.future n k)).comp_measurable (Measurable.of_comap_le le_rfl))
    (integrable_pathSecond R ha n x hi) fun k => (condExp_pathSecond_step R ha n x hΦ hi k).symm

 
theorem condExp_pathMeanOf_step (k : ℕ) :
    (continuation (R.future n) x)[pathMeanOf R n x Φ (k + 1) | futureFiltration E x k]
      =ᵐ[continuation (R.future n) x] pathMeanOf R n x Φ k := by
  have h1 := memLp_comp_historyLaw R ha n x hi (k + 1)
  have h2 := condExp_next (q := R.future n) x k (f := fun z => ∫ e, Φ e ∂R.future n (k + 1) z)
    (hΦ.integral_kernel (κ := R.future n (k + 1)))
    (integrable_feature_mean (h1.integrable one_le_two))
  obtain ⟨-, h3, h4⟩ := gain_mem ha n k
  refine h2.trans ?_
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact integral_mean_step ((R.harmonicSteps n).invariant k _) hΦ hy h3 h4
    ((R.harmonicSteps n).update k _)



theorem condExp_tensor_increment (k : ℕ) :
    (continuation (R.future n) x)[fun y =>
        tensor (pathMeanOf R n x Φ (k + 1) y - pathMeanOf R n x Φ k y)
          (pathMeanOf R n x Φ (k + 1) y - pathMeanOf R n x Φ k y) | futureFiltration E x k]
      =ᵐ[continuation (R.future n) x] fun y =>
        (a + n + k + 1)⁻¹ ^ 2 • (pathCovariance R n x Φ k y - pathDeficit R n x Φ k y) := by
  let f : History (Fin n → E) E (k + 1) → H := fun z => ∫ e, Φ e ∂R.future n (k + 1) z
  let m : History (Fin n → E) E k → H := fun z => ∫ e, Φ e ∂R.future n k z
  let G : History (Fin n → E) E k × E → Operator H := fun p =>
    tensor (f (append p) - m p.1) (f (append p) - m p.1)
  have hf : StronglyMeasurable f := hΦ.integral_kernel (κ := R.future n (k + 1))
  have hm : StronglyMeasurable m := hΦ.integral_kernel (κ := R.future n k)
  have hG : StronglyMeasurable G := continuous_tensor_self.comp_stronglyMeasurable
    ((hf.comp_measurable measurable_append).sub (hm.comp_measurable measurable_fst))
  have h1 : ∀ y : ℕ → E, tensor (pathMeanOf R n x Φ (k + 1) y - pathMeanOf R n x Φ k y)
      (pathMeanOf R n x Φ (k + 1) y - pathMeanOf R n x Φ k y) = G (withStart x k y, y k) := by
    intro y
    have h2 : pathMeanOf R n x Φ (k + 1) y = f (append (withStart x k y, y k)) :=
      congrArg f (withStart_succ x k y)
    rw [h2]
    rfl
  have h3 : MemLp (fun y => pathMeanOf R n x Φ (k + 1) y - pathMeanOf R n x Φ k y) 2
      (continuation (R.future n) x) :=
    (memLp_pathMeanOf R ha n x hi (k + 1)).sub (memLp_pathMeanOf R ha n x hi k)
  have h4 := condExp_continuation (q := R.future n) x k hG
    ((integrable_tensor h3 h3).congr (ae_of_all _ h1))
  obtain ⟨-, h5, h6⟩ := gain_mem ha n k
  refine (condExp_congr_ae (ae_of_all _ h1)).trans (h4.trans ?_)
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  have h7 := integral_tensor_step ((R.harmonicSteps n).invariant k _) hΦ hy h5 h6
    ((R.harmonicSteps n).update k _) (m (withStart x k y))
  have h8 : ∫ e, Φ e ∂R.future n k (withStart x k y) - m (withStart x k y) = 0 := sub_self _
  rw [h8, map_zero, zero_add] at h7
  exact h7

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem integrable_pathCovariance (k : ℕ) :
    Integrable (pathCovariance R n x Φ k) (continuation (R.future n) x) :=
  (integrable_covariance hΦ (memLp_comp_historyLaw R ha n x hi k)).comp_measurable
    (measurable_withStart x k)

 
theorem norm_integral_pathCovariance_le (k : ℕ) :
    ‖∫ y, pathCovariance R n x Φ k y ∂continuation (R.future n) x‖ ≤
      ∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x := by
  have h1 := norm_integral_covariance_le hΦ (memLp_comp_historyLaw R ha n x hi k)
  rw [future_comp_historyLaw R ha, historyLaw, integral_map
    (measurable_withStart x k).aemeasurable
      (stronglyMeasurable_covariance (R.future n k) hΦ).aestronglyMeasurable] at h1
  exact h1

 
theorem norm_integral_pathDeficit_le (k : ℕ) :
    ‖∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x‖ ≤
      ∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x := by
  have h1 := norm_integral_deficit_le (ae_of_all (historyLaw R n x k)
    ((R.harmonicSteps n).invariant k)) hΦ (memLp_comp_historyLaw R ha n x hi k)
  rw [future_comp_historyLaw R ha, historyLaw, integral_map
    (measurable_withStart x k).aemeasurable
      (stronglyMeasurable_deficit (R.future n k) (R.futureSmoothing n k)
        hΦ).aestronglyMeasurable] at h1
  exact h1

theorem integrable_pathDeficit (k : ℕ) :
    Integrable (pathDeficit R n x Φ k) (continuation (R.future n) x) :=
  (integrable_deficit (ae_of_all _ ((R.harmonicSteps n).invariant k)) hΦ
    (memLp_comp_historyLaw R ha n x hi k)).comp_measurable (measurable_withStart x k)



theorem condExp_pathCovariance_step (k : ℕ) :
    (continuation (R.future n) x)[pathCovariance R n x Φ (k + 1) | futureFiltration E x k]
      =ᵐ[continuation (R.future n) x] fun y =>
        (1 - (a + n + k + 1)⁻¹ ^ 2) • pathCovariance R n x Φ k y +
          (a + n + k + 1)⁻¹ ^ 2 • pathDeficit R n x Φ k y := by
  have h2 := condExp_next (q := R.future n) x k
    (f := fun z => covariance (R.future n (k + 1) z) Φ)
    (stronglyMeasurable_covariance (R.future n (k + 1)) hΦ)
    (integrable_covariance hΦ (memLp_comp_historyLaw R ha n x hi (k + 1)))
  obtain ⟨-, h3, h4⟩ := gain_mem ha n k
  refine h2.trans ?_
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact integral_covariance_step ((R.harmonicSteps n).invariant k _) hΦ hy h3 h4
    ((R.harmonicSteps n).update k _)

theorem integrable_pathPotential (k : ℕ) :
    Integrable (pathPotential R n x Φ k) (continuation (R.future n) x) :=
  (integrable_potential hΦ (memLp_comp_historyLaw R ha n x hi k) (a + n + k + 1)
    (∫ e, Φ e ∂R.opinion n x)).comp_measurable (measurable_withStart x k)



theorem condExp_pathPotential_step (k : ℕ) :
    (continuation (R.future n) x)[pathPotential R n x Φ (k + 1) | futureFiltration E x k]
      =ᵐ[continuation (R.future n) x] fun y => pathPotential R n x Φ k y -
        ((a + n + k + 1) * (a + n + k + 1 + 1))⁻¹ • pathDeficit R n x Φ k y := by
  obtain ⟨h0, h3, h4⟩ := gain_mem ha n k
  have h5 : a + n + ((k + 1 : ℕ) : ℝ) + 1 = a + n + k + 1 + 1 := by
    push_cast
    ring
  have h2 := condExp_next (q := R.future n) x k
    (f := fun z => potential (a + n + k + 1 + 1) (∫ e, Φ e ∂R.opinion n x)
      (R.future n (k + 1) z) Φ)
    (stronglyMeasurable_potential (R.future n (k + 1)) hΦ _ _)
    (integrable_potential hΦ (memLp_comp_historyLaw R ha n x hi (k + 1)) _ _)
  have h8 : pathPotential R n x Φ (k + 1) = fun y => potential (a + n + k + 1 + 1)
      (∫ e, Φ e ∂R.opinion n x) (R.future n (k + 1) (withStart x (k + 1) y)) Φ := by
    funext y
    rw [pathPotential, h5]
  rw [h8]
  refine h2.trans ?_
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact integral_potential_step ((R.harmonicSteps n).invariant k _) hΦ hy h3 h4
    ((R.harmonicSteps n).update k _) h0 rfl _

end Step

section Sum

 
theorem hasSum_weights {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => ((t + k) * (t + k + 1))⁻¹) t⁻¹ := by
  have h1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((t + k) * (t + k + 1))⁻¹ = t⁻¹ - (t + N)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h2 : t + N ≠ 0 := by positivity
      have h3 : t + N + 1 ≠ 0 := by positivity
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by positivity]
  simp only [h1]
  have h4 : Tendsto (fun N : ℕ => (t + N)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa using h4.const_sub t⁻¹

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem pathPotential_zero (y : ℕ → E) :
    pathPotential R n x Φ 0 y = (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ := by
  have h1 : withStart x 0 y = start x := Prod.ext rfl (Subsingleton.elim _ _)
  rw [pathPotential, h1, R.future_zero, potential, sub_self, map_zero, zero_add, Nat.cast_zero,
    add_zero]

variable (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))

include ha hΦ hi



theorem integral_pathPotential (N : ℕ) :
    ∫ y, pathPotential R n x Φ N y ∂continuation (R.future n) x =
      (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        ∑ k ∈ Finset.range N, ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
          ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x := by
  induction N with
  | zero =>
    simp only [pathPotential_zero, integral_const, probReal_univ, one_smul, Finset.range_zero,
      Finset.sum_empty, sub_zero]
  | succ N ih =>
    have h1 : Integrable (fun y => ((a + n + N + 1) * (a + n + N + 1 + 1))⁻¹ •
        pathDeficit R n x Φ N y) (continuation (R.future n) x) :=
      (integrable_pathDeficit R ha n x hΦ hi N).smul ((a + n + N + 1) * (a + n + N + 1 + 1))⁻¹
    rw [← integral_condExp ((futureFiltration E x).le N),
      integral_congr_ae (condExp_pathPotential_step R ha n x hΦ hi N),
      integral_sub (integrable_pathPotential R ha n x hΦ hi N) h1, integral_smul, ih,
      Finset.sum_range_succ, sub_sub]
    have h2 : a + n + N + 1 + 1 = a + n + N + 2 := by ring
    rw [h2]

end Sum

section Terminal

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))

include ha hΦ hi

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] hΦ in
theorem memLp_initialMeasure :
    MemLp Φ 2 (initialMeasure (Fin n → E) E ∘ₘ R.jointLaw ha n x) := by
  have h1 := mixture_of_rectangles (by positivity)
    (rectangles_of_beta (by positivity) (R.jointLaw_initial_beta ha n x))
  rwa [h1]

theorem memLp_terminalFeature :
    MemLp (R.terminalFeature Φ n x) 2 (continuation (R.future n) x) := by
  have h2 := memLp_initialMeasure R ha n x hi
  rw [← R.jointLaw_observations ha n x,
    memLp_map_measure_iff (R.stronglyMeasurable_terminalFeature hΦ n x).aestronglyMeasurable
      measurable_observations.aemeasurable]
  exact ((memLp_feature_mean h2).condExp (by norm_num)).ae_eq
    (R.terminalFeature_eq_joint ha n x hΦ hi).symm

 
theorem tendsto_integral_norm_sq_pathMeanOf_sub :
    Tendsto (fun k => ∫ y, ‖pathMeanOf R n x Φ k y - R.terminalFeature Φ n x y‖ ^ 2
      ∂continuation (R.future n) x) atTop (𝓝 0) := by
  obtain ⟨-, -, h1, -⟩ := R.jointLaw_hilbert ha n x hΦ hi
  refine h1.congr fun k => ?_
  have h2 : StronglyMeasurable fun y =>
      ‖pathMeanOf R n x Φ k y - R.terminalFeature Φ n x y‖ ^ 2 :=
    ((((hΦ.integral_kernel (κ := R.future n k)).comp_measurable
      (measurable_withStart x k)).sub (R.stronglyMeasurable_terminalFeature hΦ n x)).norm).pow 2
  rw [← R.jointLaw_observations ha n x,
    integral_map measurable_observations.aemeasurable h2.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [R.terminalFeature_eq_joint ha n x hΦ hi, R.history_eq_withStart ha n x]
    with ω h3 h4
  rw [← h3, forecasts_apply, h4 k]
  rfl

 
theorem integral_terminalFeature :
    ∫ y, R.terminalFeature Φ n x y ∂continuation (R.future n) x = ∫ e, Φ e ∂R.opinion n x := by
  have h1 := mixture_of_rectangles (by positivity)
    (rectangles_of_beta (by positivity) (R.jointLaw_initial_beta ha n x))
  have h2 := (memLp_initialMeasure R ha n x hi).integrable one_le_two
  have h3 := setIntegral_feature_mean h2 Set.univ
  rw [Measure.restrict_univ, h1] at h3
  rw [← R.jointLaw_observations ha n x, integral_map measurable_observations.aemeasurable
    (R.stronglyMeasurable_terminalFeature hΦ n x).aestronglyMeasurable, ← h3]
  exact (integral_congr_ae (R.terminalFeature_eq_joint ha n x hΦ hi)).trans
    (integral_condExp (iSup_le fun k => Filtration.le _ k))

 
theorem tendsto_integral_tensor_pathMeanOf :
    Tendsto (fun k => ∫ y, tensor (pathMeanOf R n x Φ k y - ∫ e, Φ e ∂R.opinion n x)
        (pathMeanOf R n x Φ k y - ∫ e, Φ e ∂R.opinion n x) ∂continuation (R.future n) x) atTop
      (𝓝 (covariance (continuation (R.future n) x) (R.terminalFeature Φ n x))) := by
  have h1 := memLp_terminalFeature R ha n x hΦ hi
  rw [covariance_eq_integral h1, integral_terminalFeature R ha n x hΦ hi]
  refine tendsto_integral_tensor
    (fun k => (memLp_pathMeanOf R ha n x hi k).sub (memLp_const _)) (h1.sub (memLp_const _)) ?_
  simpa only [sub_sub_sub_cancel_right] using
    tendsto_integral_norm_sq_pathMeanOf_sub R ha n x hΦ hi

 
theorem tendsto_integral_pathPotential :
    Tendsto (fun N => ∫ y, pathPotential R n x Φ N y ∂continuation (R.future n) x) atTop
      (𝓝 (covariance (continuation (R.future n) x) (R.terminalFeature Φ n x))) := by
  have h1 : ∀ N, ∫ y, pathPotential R n x Φ N y ∂continuation (R.future n) x =
      ∫ y, tensor (pathMeanOf R n x Φ N y - ∫ e, Φ e ∂R.opinion n x)
        (pathMeanOf R n x Φ N y - ∫ e, Φ e ∂R.opinion n x) ∂continuation (R.future n) x +
      (a + n + N + 1)⁻¹ • ∫ y, pathCovariance R n x Φ N y ∂continuation (R.future n) x :=
    fun N => by
      have h2 : MemLp (fun y => pathMeanOf R n x Φ N y - ∫ e, Φ e ∂R.opinion n x) 2
        (continuation (R.future n) x) := (memLp_pathMeanOf R ha n x hi N).sub (memLp_const _)
      have h3 : Integrable (fun y => (a + n + N + 1)⁻¹ • pathCovariance R n x Φ N y)
          (continuation (R.future n) x) :=
        (integrable_pathCovariance R ha n x hΦ hi N).smul (a + n + N + 1)⁻¹
      rw [← integral_smul, ← integral_add (integrable_tensor h2 h2) h3]
      rfl
  have h4 : Tendsto (fun N : ℕ => (a + n + N + 1)⁻¹ •
      ∫ y, pathCovariance R n x Φ N y ∂continuation (R.future n) x) atTop (𝓝 0) := by
    have h5 : Tendsto (fun N : ℕ => (a + n + N + 1)⁻¹ * ∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x) atTop
        (𝓝 0) := by
      have h6 : Tendsto (fun N : ℕ => a + n + N + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      simpa using h6.inv_tendsto_atTop.mul_const (∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x)
    refine squeeze_zero_norm (fun N => ?_) h5
    obtain ⟨-, h7, -⟩ := gain_mem ha n N
    rw [norm_smul, Real.norm_of_nonneg h7]
    exact mul_le_mul_of_nonneg_left (norm_integral_pathCovariance_le R ha n x hΦ hi N) h7
  have h8 := (tendsto_integral_tensor_pathMeanOf R ha n x hΦ hi).add h4
  rw [add_zero] at h8
  exact h8.congr fun N => (h1 N).symm

theorem summable_norm_expected_deficit :
    Summable fun k : ℕ => ‖((a + n + k + 1) * (a + n + k + 2))⁻¹ •
      ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x‖ := by
  have h1 := (hasSum_weights (t := a + n + 1) (by positivity)).summable.mul_right
    (∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x)
  refine h1.of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
  have h2 : (a + n + 1 + k) * (a + n + 1 + k + 1) = (a + n + k + 1) * (a + n + k + 2) := by ring
  have h3 : 0 ≤ ((a + n + k + 1) * (a + n + k + 2))⁻¹ := by positivity
  rw [norm_smul, Real.norm_of_nonneg h3, h2]
  exact mul_le_mul_of_nonneg_left (norm_integral_pathDeficit_le R ha n x hΦ hi k) h3





theorem hasSum_expected_deficit :
    HasSum (fun k : ℕ => ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x)
      ((a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        covariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) := by
  rw [(summable_norm_expected_deficit R ha n x hΦ hi).of_norm.hasSum_iff_tendsto_nat]
  refine ((tendsto_integral_pathPotential R ha n x hΦ hi).const_sub
    ((a + n + 1)⁻¹ • covariance (R.opinion n x) Φ)).congr fun N => ?_
  rw [integral_pathPotential R ha n x hΦ hi, sub_sub_cancel]

 
theorem covariance_terminalFeature :
    covariance (continuation (R.future n) x) (R.terminalFeature Φ n x) =
      (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        ∑' k : ℕ, ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
          ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x := by
  rw [(hasSum_expected_deficit R ha n x hΦ hi).tsum_eq, sub_sub_cancel]

theorem ae_deficit_isPositive (k : ℕ) : ∀ᵐ y ∂continuation (R.future n) x,
    (pathDeficit R n x Φ k y : H →L[ℝ] H).IsPositive := by
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact deficit_isPositive ((R.harmonicSteps n).invariant k _) hy

 
theorem trace_integral_pathDeficit (k : ℕ) :
    trace (∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x) =
      ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂continuation (R.future n) x := by
  rw [trace_integral (integrable_pathDeficit R ha n x hΦ hi k)]
  refine integral_congr_ae ?_
  filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
  exact trace_deficit ((R.harmonicSteps n).invariant k _) hy




theorem norm_sub_covariance_terminalFeature :
    n * ‖(a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        covariance (continuation (R.future n) x) (R.terminalFeature Φ n x)‖ =
      R.featureLoss Φ n x := by
  have h1 := hasSum_expected_deficit R ha n x hΦ hi
  have h2 : ∀ k : ℕ, ((((a + n + k + 1) * (a + n + k + 2))⁻¹ •
      ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x : Operator H) :
        H →L[ℝ] H).IsPositive := fun k => by
    have h3 : 0 ≤ ((a + n + k + 1) * (a + n + k + 2))⁻¹ := by positivity
    rw [map_smul]
    exact (integral_isPositive (integrable_pathDeficit R ha n x hΦ hi k)
      (ae_deficit_isPositive R ha n x hΦ hi k)).smul_of_nonneg h3
  rw [norm_eq_trace (hasSum_isPositive h1 h2), HarmonicRule.featureLoss, pathLoss,
    ← (trace.hasSum h1).tsum_eq]
  congr 1
  refine tsum_congr fun k => ?_
  rw [map_smul, trace_integral_pathDeficit R ha n x hΦ hi, smul_eq_mul, div_eq_inv_mul]

end Terminal

end CovarianceLoss.TraceClass
