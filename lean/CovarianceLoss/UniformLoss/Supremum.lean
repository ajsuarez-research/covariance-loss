import CovarianceLoss.SpectralCollapse.EventLimsup
import CovarianceLoss.UniformLoss.Sampling












namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval CovarianceLoss.Intervention

open scoped ENNReal Topology unitInterval

section Functional

 
noncomputable def pathSup (p : ℝ → ℝ) : ℝ := ⨆ r : ℚ, |p r|

theorem measurable_pathSup : Measurable pathSup :=
  Measurable.iSup fun r : ℚ => (measurable_pi_apply (r : ℝ)).norm

 
theorem abs_pathSup_sub_le {p p' : ℝ → ℝ} {δ : ℝ} (h : ∀ t, |p t - p' t| ≤ δ) :
    |pathSup p - pathSup p'| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  have key {p p' : ℝ → ℝ} (h : ∀ t, |p t - p' t| ≤ δ)
      (hb : BddAbove (Set.range fun r : ℚ => |p' r|)) : pathSup p ≤ pathSup p' + δ :=
    ciSup_le fun r => by
      have h1 := abs_sub_abs_le_abs_sub (p r) (p' r)
      have h2 : |p' r| ≤ pathSup p' := le_ciSup (f := fun r : ℚ => |p' r|) hb r
      linarith [h r]
  have hbd {p p' : ℝ → ℝ} (h : ∀ t, |p t - p' t| ≤ δ)
      (hb : BddAbove (Set.range fun r : ℚ => |p' r|)) :
      BddAbove (Set.range fun r : ℚ => |p r|) := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨C + δ, ?_⟩
    rintro _ ⟨r, rfl⟩
    have h1 := abs_sub_abs_le_abs_sub (p r) (p' r)
    have h2 : |p' r| ≤ C := hC ⟨r, rfl⟩
    have h3 := h r
    change |p r| ≤ C + δ
    linarith
  have h' : ∀ t, |p' t - p t| ≤ δ := fun t => by
    rw [abs_sub_comm]
    exact h t
  by_cases hb : BddAbove (Set.range fun r : ℚ => |p' r|)
  · rw [abs_le]
    constructor <;> linarith [key h hb, key h' (hbd h hb)]
  · have hb' : ¬ BddAbove (Set.range fun r : ℚ => |p r|) := fun hp => hb (hbd h' hp)
    rw [pathSup, pathSup, Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb', sub_self,
      abs_zero]
    exact hδ

 
theorem isPathFunctional_pathSup {g : ℝ → ℝ} (hg : ∀ r, |g r| ≤ 1) (hl : LipschitzWith 1 g) :
    IsPathFunctional fun p : ℝ → ℝ => g (pathSup p) where
  measurable := hl.continuous.measurable.comp measurable_pathSup
  abs_le _ := hg _
  lipschitz p p' δ hp := by
    have h1 := hl.dist_le_mul (pathSup p) (pathSup p')
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (abs_pathSup_sub_le hp)

 
theorem PathsWithin.boundedLipschitz_pathSup_le {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] {P : Measure Ω} {Y : Ω → ℝ → ℝ} {μ : Measure A} {X : A → ℝ → ℝ} {ε : ℝ}
    (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X) (hY : Measurable Y) :
    boundedLipschitz (μ.map fun a => pathSup (X a)) (P.map fun ω => pathSup (Y ω)) ≤
      ENNReal.ofReal (3 * ε) := by
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hl => ENNReal.ofReal_le_ofReal ?_
  have hgm : Measurable g := hl.continuous.measurable
  have h1 := integral_map (μ := μ) (measurable_pathSup.comp hX).aemeasurable (f := g)
    hgm.aestronglyMeasurable
  have h2 := integral_map (μ := P) (measurable_pathSup.comp hY).aemeasurable (f := g)
    hgm.aestronglyMeasurable
  have h3 := h.abs_integral_sub_le hε hX hY (isPathFunctional_pathSup hg hl)
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2]
  exact h3

 
theorem pathSup_eq_iSup {p : ℝ → ℝ} (hc : ∀ t, Tendsto p (𝓝[>] t) (𝓝 (p t))) {C : ℝ}
    (hC : ∀ t, |p t| ≤ C) : pathSup p = ⨆ t : ℝ, |p t| := by
  have hb : BddAbove (Set.range fun r : ℚ => |p r|) :=
    ⟨C, by rintro _ ⟨r, rfl⟩; exact hC r⟩
  have hb' : BddAbove (Set.range fun t : ℝ => |p t|) := ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩
  refine le_antisymm (ciSup_le fun r => le_ciSup (f := fun t : ℝ => |p t|) hb' r)
    (ciSup_le fun t => ?_)
  by_contra h2
  rw [not_le] at h2
  obtain ⟨u, hu, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t)).1
    ((hc t).abs.eventually_const_lt h2)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hu)
  exact absurd (le_ciSup (f := fun r : ℚ => |p r|) hb r) (not_le.2 (h3 ⟨hr1, hr2⟩))

end Functional

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}
  {E : Type*} [MeasurableSpace E] {f : E → ℝ}

theorem exists_abs_bridge_le (hβ : IsBridge β Pβ) (ω : Ω) : ∃ C, ∀ u, |β u ω| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hβ.continuous ω).continuousOn
  exact ⟨C, fun u => hC u (Set.mem_univ u)⟩

 
theorem pathSup_bridge (hβ : IsBridge β Pβ) (hf : Measurable f) (P : Measure E)
    [IsProbabilityMeasure P] (ω : Ω) :
    pathSup (fun t => β (featureLevel P f t) ω) = ⨆ t : ℝ, |β (featureLevel P f t) ω| := by
  obtain ⟨C, hC⟩ := exists_abs_bridge_le hβ ω
  exact pathSup_eq_iSup (fun t => ((hβ.continuous ω).tendsto _).comp
    (tendsto_featureLevel_nhdsGT hf P t)) fun t => hC _



theorem iSup_abs_bridge_level (hβ : IsBridge β Pβ) (hf : Measurable f) (P : Measure E)
    [IsProbabilityMeasure P] (h0 : ∀ t, P {x | f x = t} = 0) (ω : Ω) :
    ⨆ t : ℝ, |β (featureLevel P f t) ω| = ⨆ u : I, |β u ω| := by
  obtain ⟨C, hC⟩ := exists_abs_bridge_le hβ ω
  have hb : BddAbove (Set.range fun u : I => |β u ω|) := ⟨C, by rintro _ ⟨u, rfl⟩; exact hC u⟩
  have hb' : BddAbove (Set.range fun t : ℝ => |β (featureLevel P f t) ω|) :=
    ⟨C, by rintro _ ⟨t, rfl⟩; exact hC _⟩
  refine le_antisymm (ciSup_le fun t => le_ciSup (f := fun u : I => |β u ω|) hb _)
    (ciSup_le fun u => ?_)
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : NullSingletonClass (P.map f) := ⟨fun t => by
    rw [Measure.map_apply hf (measurableSet_singleton t)]
    exact h0 t⟩
  have hF (t : ℝ) : cdf (P.map f) t = featureLevel P f t := by
    rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]
    rfl
  have h1 : Set.Ioo (0 : I) 1 ⊆ {u | |β u ω| ≤ ⨆ t : ℝ, |β (featureLevel P f t) ω|} := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu.1
    have hu1 : (u : ℝ) < 1 := hu.2
    obtain ⟨t, ht⟩ : (u : ℝ) ∈ Set.range (cdf (P.map f)) :=
      mem_range_of_exists_le_of_exists_ge
        (SpectralCollapse.continuous_cdf_of_nullSingletonClass (P.map f))
        ((tendsto_cdf_atBot (P.map f)).eventually_le_const hu0).exists
        ((tendsto_cdf_atTop (P.map f)).eventually_const_le hu1).exists
    rw [hF] at ht
    rw [Set.mem_ofPred_eq, ← Subtype.ext ht]
    exact le_ciSup (f := fun t : ℝ => |β (featureLevel P f t) ω|) hb' t
  have h2 : IsClosed {u | |β u ω| ≤ ⨆ t : ℝ, |β (featureLevel P f t) ω|} :=
    isClosed_le (hβ.continuous ω).abs continuous_const
  have h3 := closure_minimal h1 h2
  rw [closure_Ioo zero_ne_one] at h3
  exact h3 ⟨unitInterval.nonneg', unitInterval.le_one'⟩

end Bridge

end CovarianceLoss.UniformLoss

namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath
open CovarianceLoss.DistributionLimit CovarianceLoss.UniformLoss CovarianceLoss.Intervention

open scoped ENNReal Topology unitInterval

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}
  {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {P : Measure E} [IsProbabilityMeasure P]



theorem pathSup_limitPath (hf : Measurable f) (n : ℕ) (x : Fin n → E) (y : ℕ → E) :
    pathSup (R.limitPath ha n x f y) =
      √n * thresholdDist f (R.posteriorMean ha n x y) (R.opinion n x) := by
  rw [pathSup, thresholdDist_eq_iSup_rat hf, Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _)]
  refine iSup_congr fun r => ?_
  rw [limitPath, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]




theorem tendsto_supremumLaw [IsProbabilityMeasure Pβ] (hβ : IsBridge β Pβ) (hf : Measurable f)
    {n : ℕ → ℕ} {x : ∀ i, Fin (n i) → E}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω)
      (continuation (R.future (n i)) (x i)) (R.limitPath ha (n i) (x i) f) ε) :
    Tendsto (fun i => ((continuation (R.future (n i)) (x i)).map fun y => √(n i) *
        thresholdDist f (R.posteriorMean ha (n i) (x i) y)
          (R.opinion (n i) (x i))).toProbabilityMeasure) atTop
      (𝓝 (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|).toProbabilityMeasure) := by
  refine tendsto_weak_of_boundedLipschitz (ENNReal.tendsto_nhds_zero.2 fun r hr => ?_)
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (3 * ε) ≤ r := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨r.toReal / 3, div_pos (ENNReal.toReal_pos hr.ne' hr') (by norm_num), ?_⟩
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_toReal hr']
  filter_upwards [h ε hε] with i hi
  have h1 := hi.boundedLipschitz_pathSup_le hε.le (R.measurable_limitPath ha (n i) (x i) hf)
    (Measurable.of_eval fun t => hβ.measurable _)
  simp only [R.pathSup_limitPath ha hf, pathSup_bridge hβ hf] at h1
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  exact h1.trans hεr

end CovarianceLoss.GaussianInterval.HarmonicRule
