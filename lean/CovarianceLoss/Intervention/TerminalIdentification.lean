import CovarianceLoss.Intervention.LocalConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology CompactlySupported

universe u

section Tails

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a)

include ha

 
theorem martingale_future_real (n : ℕ) (x : Fin n → E) {S : Set E} (hS : MeasurableSet S) :
    Martingale (fun k ω => (R.future n k (withStart x k ω)).real S) (futureFiltration E x)
      (continuation (R.future n) x) := by
  constructor
  · intro k
    have h1 : Measurable fun z : History (Fin n → E) E k => (R.future n k z).real S :=
      ((R.future n k).measurable_coe hS).ennreal_toReal
    exact h1.stronglyMeasurable.comp_measurable
      (show Measurable[futureFiltration E x k] (withStart x k : (ℕ → E) → _) from
        Measurable.of_comap_le le_rfl)
  · intro i j hij
    exact (condExp_congr_ae (future_real_ae_eq_condExp R ha n x hS j)).trans
      ((condExp_condExp_of_le ((futureFiltration E x).mono hij) ((futureFiltration E x).le j)).trans
        (future_real_ae_eq_condExp R ha n x hS i).symm)

 
theorem measure_exists_future_le (n : ℕ) (x : Fin n → E) {S : Set E} (hS : MeasurableSet S)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (continuation (R.future n) x) {ω | ∃ k, (ε : ℝ) ≤ (R.future n k (withStart x k ω)).real S} ≤
      R.opinion n x S / ε := by
  set μ := continuation (R.future n) x with hμ
  set f : ℕ → (ℕ → E) → ℝ := fun k ω => (R.future n k (withStart x k ω)).real S with hf
  set A : ℕ → Set (ℕ → E) := fun N =>
    {ω | (ε : ℝ) ≤ (range (N + 1)).sup' nonempty_range_add_one fun k => f k ω} with hA
  have h1 := martingale_future_real R ha n x hS
  have h2 : {ω | ∃ k, (ε : ℝ) ≤ f k ω} = ⋃ N, A N := by
    ext ω
    simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  have h3 : Monotone A := fun i j hij ω hω => by
    simp only [hA, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range] at hω ⊢
    obtain ⟨k, hk, hk'⟩ := hω
    exact ⟨k, by omega, hk'⟩
  rw [h2, h3.measure_iUnion]
  refine iSup_le fun N => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hε.ne')) (Or.inl ENNReal.coe_ne_top),
    mul_comm]
  have h4 := maximal_ineq h1.submartingale (fun k ω => measureReal_nonneg) (ε := ε) N
  refine h4.trans ?_
  have h5 : ∫ ω in A N, f N ω ∂μ ≤ ∫ ω, f N ω ∂μ :=
    setIntegral_le_integral (h1.integrable N) (ae_of_all _ fun ω => measureReal_nonneg)
  refine (ENNReal.ofReal_le_ofReal h5).trans_eq ?_
  rw [integral_future_real R ha n x hS N, ofReal_measureReal]



theorem ae_exists_tail_lt (n : ℕ) (x : Fin n → E) {S : ℕ → Set E} (hS : ∀ m, MeasurableSet (S m))
    (hanti : Antitone S) (h0 : ⋂ m, S m = ∅) :
    ∀ᵐ ω ∂(continuation (R.future n) x), ∀ ε : ℝ, 0 < ε →
      ∃ m₀, ∀ m, m₀ ≤ m → ∀ k, (R.future n k (withStart x k ω)).real (S m) < ε := by
  set μ := continuation (R.future n) x with hμ
  have h1 (l : ℕ) : ∀ᵐ ω ∂μ, ∃ m, ∀ k,
      (R.future n k (withStart x k ω)).real (S m) < (((l : ℝ≥0) + 1)⁻¹ : ℝ≥0) := by
    have hl : (0 : ℝ≥0) < ((l : ℝ≥0) + 1)⁻¹ := by positivity
    rw [ae_iff]
    have h2 : Tendsto (fun m => R.opinion n x (S m) / (((l : ℝ≥0) + 1)⁻¹ : ℝ≥0)) atTop (𝓝 0) := by
      have h3 := tendsto_measure_iInter_atTop (μ := R.opinion n x)
        (fun m => (hS m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [h0, measure_empty] at h3
      have h4 := ENNReal.Tendsto.div_const h3 (b := ((((l : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞))
        (Or.inr (by exact_mod_cast hl.ne'))
      rwa [ENNReal.zero_div] at h4
    refine le_antisymm (ge_of_tendsto' h2 fun m => ?_) zero_le
    refine (measure_mono fun ω hω => ?_).trans (measure_exists_future_le R ha n x (hS m) hl)
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_lt] at hω ⊢
    exact hω m
  filter_upwards [ae_all_iff.2 h1] with ω hω ε hε
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  obtain ⟨m₀, hm⟩ := hω l
  refine ⟨m₀, fun m hm' k => ?_⟩
  refine (measureReal_mono (hanti hm')).trans_lt ((hm k).trans ?_)
  rw [one_div] at hl
  simpa using hl

end Tails

section Variation

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {f g : E → ℝ}

theorem integrable_of_withDensity (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    [IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (f y))] : Integrable f ν := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ]
  exact measure_lt_top _ _

theorem withDensity_real_apply (hf0 : ∀ y, 0 ≤ f y) (hi : Integrable f ν) {S : Set E}
    (hS : MeasurableSet S) :
    (ν.withDensity fun y => ENNReal.ofReal (f y)).real S = ∫ y in S, f y ∂ν := by
  rw [Measure.real, withDensity_apply _ hS, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0)
    hi.aestronglyMeasurable.restrict]



theorem half_tvDist_le_local (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ y, 0 ≤ f y)
    (hg0 : ∀ y, 0 ≤ g y) [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (g y))] {D : Set E}
    (hD : MeasurableSet D) :
    tvDist (ν.withDensity fun y => ENNReal.ofReal (f y))
        (ν.withDensity fun y => ENNReal.ofReal (g y)) / 2 ≤
      1 / 2 * ∫ y in D, |f y - g y| ∂ν +
        1 / 2 * (ν.withDensity fun y => ENNReal.ofReal (f y)).real Dᶜ +
        1 / 2 * (ν.withDensity fun y => ENNReal.ofReal (g y)).real Dᶜ := by
  set P := ν.withDensity fun y => ENNReal.ofReal (f y) with hP
  set Q := ν.withDensity fun y => ENNReal.ofReal (g y) with hQ
  have hfi : Integrable f ν := integrable_of_withDensity hf hf0
  have hgi : Integrable g ν := integrable_of_withDensity hg hg0
  have key (f g : E → ℝ) (hfi : Integrable f ν) (hgi : Integrable g ν) (hf0 : ∀ y, 0 ≤ f y)
      {A : Set E} (hA : MeasurableSet A) :
      ∫ y in A, g y ∂ν - ∫ y in A, f y ∂ν ≤
        ∫ y in A ∩ D, |f y - g y| ∂ν + ∫ y in A ∩ Dᶜ, g y ∂ν := by
    have h1 := integral_inter_add_sdiff hD (hgi.integrableOn (s := A))
    have h2 := integral_inter_add_sdiff hD (hfi.integrableOn (s := A))
    rw [Set.sdiff_eq] at h1 h2
    have h3 : 0 ≤ ∫ y in A ∩ Dᶜ, f y ∂ν := integral_nonneg fun y => hf0 y
    have h4 : ∫ y in A ∩ D, g y ∂ν - ∫ y in A ∩ D, f y ∂ν ≤ ∫ y in A ∩ D, |f y - g y| ∂ν := by
      rw [← integral_sub hgi.integrableOn hfi.integrableOn]
      refine integral_mono (hgi.integrableOn.sub hfi.integrableOn)
        (hfi.sub hgi).abs.integrableOn fun y => ?_
      beta_reduce
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have hsm := hs.measurableSet
  have h1 := key f g hfi hgi hf0 hsm
  have h2 := key g f hgi hfi hg0 hsm.compl
  have hPr (S : Set E) (hS : MeasurableSet S) : P.real S = ∫ y in S, f y ∂ν :=
    withDensity_real_apply hf0 hfi hS
  have hQr (S : Set E) (hS : MeasurableSet S) : Q.real S = ∫ y in S, g y ∂ν :=
    withDensity_real_apply hg0 hgi hS
  have h3 : tvDist P Q = (Q.real s - P.real s) + (P.real sᶜ - Q.real sᶜ) := hs.tvDist_eq
  have h4 : ∫ y in s ∩ D, |f y - g y| ∂ν + ∫ y in sᶜ ∩ D, |f y - g y| ∂ν =
      ∫ y in D, |f y - g y| ∂ν := by
    have h5 := integral_inter_add_sdiff hsm ((hfi.sub hgi).abs.integrableOn (s := D))
    rw [Set.sdiff_eq, Set.inter_comm D s, Set.inter_comm D sᶜ] at h5
    exact h5
  have h6 : ∫ y in sᶜ ∩ D, |g y - f y| ∂ν = ∫ y in sᶜ ∩ D, |f y - g y| ∂ν := by
    simp_rw [abs_sub_comm (g _) (f _)]
  rw [← hQr _ (hsm.inter hD.compl)] at h1
  rw [← hPr _ (hsm.compl.inter hD.compl), h6] at h2
  have h7 : Q.real (s ∩ Dᶜ) ≤ Q.real Dᶜ := measureReal_mono Set.inter_subset_right
  have h8 : P.real (sᶜ ∩ Dᶜ) ≤ P.real Dᶜ := measureReal_mono Set.inter_subset_right
  rw [h3, hPr s hsm, hQr s hsm, hPr _ hsm.compl, hQr _ hsm.compl]
  linarith

end Variation

section Identification

variable {ν : Measure ℝ} {g : ℕ → ℝ → ℝ} {g' : ℝ → ℝ}

theorem integrableOn_of_local {D : Set ℝ} (hi : ∀ k, Integrable (g k) ν)
    (hl : Tendsto (fun k => eLpNorm (fun y => g k y - g' y) 1 (ν.restrict D)) atTop (𝓝 0)) :
    IntegrableOn g' D ν := by
  obtain ⟨k, hk⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  have h1 : MemLp (fun y => g k y - g' y) 1 (ν.restrict D) :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hk.trans ENNReal.one_lt_top)
  have h2 := (hi k).integrableOn (s := D) |>.sub (memLp_one_iff_integrable.1 h1)
  refine h2.congr (ae_of_all _ fun y => ?_)
  rw [Pi.sub_apply, sub_sub_cancel]

 
theorem setIntegral_abs_eq {D : Set ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f D ν) :
    ∫ y in D, |f y| ∂ν = (eLpNorm f 1 (ν.restrict D)).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, ← integral_norm_eq_lintegral_eNorm
    hf.aestronglyMeasurable]
  rfl



theorem eq_withDensity_of_local (hg : ∀ k, Measurable (g k)) (hg0 : ∀ k y, 0 ≤ g k y)
    (hg' : Measurable g') (hg0' : ∀ y, 0 ≤ g' y) {p : ℕ → ProbabilityMeasure ℝ}
    {q : ProbabilityMeasure ℝ}
    (hp : ∀ k, (p k : Measure ℝ) = ν.withDensity fun y => ENNReal.ofReal (g k y))
    (hq : Tendsto p atTop (𝓝 q))
    (hl : ∀ m : ℕ, Tendsto (fun k => eLpNorm (fun y => g k y - g' y) 1
      (ν.restrict (Set.Icc (-(m : ℝ)) m))) atTop (𝓝 0)) :
    (q : Measure ℝ) = ν.withDensity fun y => ENNReal.ofReal (g' y) := by
  have hfin (k : ℕ) : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (g k y)) := by
    rw [← hp k]
    infer_instance
  have hi (k : ℕ) : Integrable (g k) ν := integrable_of_withDensity (hg k) (hg0 k)
  have hiD (m : ℕ) : IntegrableOn g' (Set.Icc (-(m : ℝ)) m) ν := integrableOn_of_local hi (hl m)
  have hbdd (S : Set ℝ) (hS : Bornology.IsBounded S) : ∃ m : ℕ, S ⊆ Set.Icc (-(m : ℝ)) m := by
    obtain ⟨r, hr⟩ := hS.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_ge r
    refine ⟨m, hr.trans fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
    exact abs_le.1 (hy.trans hm)
  have hcomp : IsFiniteMeasureOnCompacts (ν.withDensity fun y => ENNReal.ofReal (g' y)) := by
    refine ⟨fun S hS => ?_⟩
    obtain ⟨m, hm⟩ := hbdd S hS.isBounded
    refine (measure_mono hm).trans_lt ?_
    rw [withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (hiD m) (ae_of_all _ hg0')]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
  obtain ⟨m, hm⟩ := hbdd (tsupport φ) φ.hasCompactSupport.isCompact.isBounded
  set D := Set.Icc (-(m : ℝ)) m with hD
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hφ0 (y : ℝ) (hy : y ∉ D) : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hm h)
  have h1 : Tendsto (fun k => ∫ y, φ y ∂(p k : Measure ℝ)) atTop (𝓝 (∫ y, φ y ∂(q : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hq
      (BoundedContinuousFunction.ofNormedAddCommGroup φ φ.continuous C hC)
  have hdens (h : ℝ → ℝ) (hh : Measurable h) (hh0 : ∀ y, 0 ≤ h y) :
      ∫ y, φ y ∂(ν.withDensity fun y => ENNReal.ofReal (h y)) = ∫ y in D, h y * φ y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hh.ennreal_ofReal
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hh0 _), smul_eq_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [hφ0 y hy, mul_zero]
  have hφi (h : ℝ → ℝ) (hh : IntegrableOn h D ν) : IntegrableOn (fun y => h y * φ y) D ν :=
    hh.mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have h2 : Tendsto (fun k => ∫ y, φ y ∂(p k : Measure ℝ)) atTop
      (𝓝 (∫ y, φ y ∂(ν.withDensity fun y => ENNReal.ofReal (g' y)))) := by
    rw [hdens g' hg' hg0', tendsto_iff_norm_sub_tendsto_zero]
    have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hl m)).const_mul C
    rw [ENNReal.toReal_zero, mul_zero] at h3
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h3
    have h4 : IntegrableOn (fun y => g k y - g' y) D ν := (hi k).integrableOn.sub (hiD m)
    rw [hp k, hdens (g k) (hg k) (hg0 k), ← integral_sub (hφi _ (hi k).integrableOn)
      (hφi _ (hiD m)), Function.comp_apply, ← setIntegral_abs_eq h4, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (h4.abs.const_mul C) (ae_of_all _ fun y => ?_)
    rw [← sub_mul, norm_mul, mul_comm, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  exact tendsto_nhds_unique h1 h2

end Identification

section Grid

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}





theorem grid_terminal_density_of_local (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ)
    (x : Fin n → ℝ) :
    let 𝒜 := dyadicGrid hQ hJ
    let g : (ℕ → ℝ) → ℝ → ℝ := fun ω y => (𝒜.terminalDensity a n x ω y).toReal
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      (𝒜.rule ha).posteriorMean ha n x ω =
          Q₀.withDensity (fun y => ENNReal.ofReal (g ω y)) ∧
        ∫⁻ y, ENNReal.ofReal (g ω y) ∂Q₀ = 1 ∧
        (𝒜.rule ha).posteriorMean ha n x ω ≪ volume ∧
        Tendsto (fun k => tvDist ((𝒜.rule ha).future n k (withStart x k ω))
          ((𝒜.rule ha).posteriorMean ha n x ω) / 2) atTop (𝓝 0) := by
  intro 𝒜 g
  set μ := continuation ((𝒜.rule ha).future n) x with hμ
  have hloc : ∀ᵐ ω ∂μ, ∀ m : ℕ, Tendsto (fun k => eLpNorm (fun y =>
      𝒜.pathDensity a n x k ω y - g ω y) 1 (Q₀.restrict (Set.Icc (-(m : ℝ)) m))) atTop (𝓝 0) :=
    ae_all_iff.2 fun m => (grid_local_l2_convergence ha hQ hJ (Nat.cast_nonneg m) hs n x).2.1.mono
      fun ω hω => hω.2
  set S : ℕ → Set ℝ := fun m => (Set.Icc (-(m : ℝ)) m)ᶜ with hS
  have hSm (m : ℕ) : MeasurableSet (S m) := measurableSet_Icc.compl
  have hanti : Antitone S := fun i j hij => Set.compl_subset_compl.2
    (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij))
  have hS0 : ⋂ m, S m = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge |y|
    exact Set.mem_iInter.1 hy m (abs_le.1 hm)
  filter_upwards [hloc, (𝒜.rule ha).ae_weak_limits ha n x,
    ae_exists_tail_lt (𝒜.rule ha) ha n x hSm hanti hS0] with ω h1 h2 h3
  have hgm (k : ℕ) : Measurable fun y => 𝒜.pathDensity a n x k ω y :=
    (𝒜.measurable_pathDensity (a := a) n x k).comp
      (g := fun q : (ℕ → ℝ) × ℝ => 𝒜.pathDensity a n x k q.1 q.2) (f := fun y => (ω, y))
      measurable_prodMk_left
  have hg0 (k : ℕ) (y : ℝ) : 0 ≤ 𝒜.pathDensity a n x k ω y := (𝒜.pathDensity_pos ha n x k ω y).le
  have hgm' : Measurable (g ω) :=
    ((𝒜.measurable_terminalDensity (a := a) n x).comp
      (g := fun q : (ℕ → ℝ) × ℝ => 𝒜.terminalDensity a n x q.1 q.2) (f := fun y => (ω, y))
      measurable_prodMk_left).ennreal_toReal
  have hg0' (y : ℝ) : 0 ≤ g ω y := ENNReal.toReal_nonneg
  have h4 : (𝒜.rule ha).posteriorMean ha n x ω =
      Q₀.withDensity (fun y => ENNReal.ofReal (g ω y)) :=
    eq_withDensity_of_local (ν := Q₀) (p := fun k => (𝒜.rule ha).futureProbability n x k ω) hgm hg0
      hgm' hg0' (fun k => 𝒜.future_eq_withDensity ha n x k ω) h2.2 h1
  have hP : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (g ω y)) := by
    rw [← h4]
    infer_instance
  refine ⟨h4, ?_, ?_, ?_⟩
  · rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]
  · rw [h4]
    exact (withDensity_absolutelyContinuous _ _).trans hQ'
  have hPk (k : ℕ) : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.pathDensity a n x k ω y)) := by
    rw [← 𝒜.future_eq_withDensity ha]
    infer_instance
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₁, hm₁⟩ := h3 (ε / 2) (by positivity)
  have h5 : Tendsto (fun m => ((𝒜.rule ha).posteriorMean ha n x ω).real (S m)) atTop (𝓝 0) := by
    have h6 := tendsto_measure_iInter_atTop (μ := (𝒜.rule ha).posteriorMean ha n x ω)
      (fun m => (hSm m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hS0, measure_empty] at h6
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
  obtain ⟨m₂, hm₂⟩ := (h5.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).exists
  set m := max m₁ m₂ with hm
  have h7 : ((𝒜.rule ha).posteriorMean ha n x ω).real (S m) < ε / 2 :=
    (measureReal_mono (hanti (le_max_right _ _))).trans_lt hm₂
  have h8 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1 m)
  rw [ENNReal.toReal_zero] at h8
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
    (h8.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  refine ⟨k₀, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
  have h9 := half_tvDist_le_local (ν := Q₀) (hgm k) hgm' (hg0 k) hg0'
    (D := Set.Icc (-(m : ℝ)) m) measurableSet_Icc
  have h10 : IntegrableOn (fun y => 𝒜.pathDensity a n x k ω y - g ω y)
      (Set.Icc (-(m : ℝ)) m) Q₀ :=
    ((integrable_of_withDensity (hgm k) (hg0 k)).sub
      (integrable_of_withDensity hgm' hg0')).integrableOn
  rw [setIntegral_abs_eq h10, ← h4, ← 𝒜.future_eq_withDensity ha n x k ω] at h9
  have h11 := hk₀ k hk
  have h12 := hm₁ m (le_max_left _ _) k
  rw [Function.comp_apply] at h11
  refine h9.trans_lt ?_
  change 1 / 2 * _ + 1 / 2 * ((𝒜.rule ha).future n k (withStart x k ω)).real (S m) +
    1 / 2 * ((𝒜.rule ha).posteriorMean ha n x ω).real (S m) < ε
  linarith

end Grid

end CovarianceLoss.Intervention
