import CovarianceLoss.GaussianInterval.DirichletLimit
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.UrnLimit
import CovarianceLoss.Intervention.PolicyRule
import CovarianceLoss.TimeDependentUrn.ConvexOrder


























namespace CovarianceLoss.TimeDependentUrn

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Steps

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History H E k × E) E} [∀ k, IsMarkovKernel (r k)] {s : ℝ}
  {A : Set E} {u : ℕ → ℝ}



def RefreshesMass (q : (k : ℕ) → Kernel (History H E k) E)
    (r : (k : ℕ) → Kernel (History H E k × E) E) (A : Set E) (u : ℕ → ℝ) : Prop :=
  ∀ k (z : History H E k) (y : E),
    (r k (z, y)).real A = (1 - u k) * A.indicator 1 y + u k * (q k z).real A

omit [∀ k, IsMarkovKernel (q k)] in
theorem pathMean_indicator (hA : MeasurableSet A) (h : H) (k : ℕ) (x : ℕ → E) :
    pathMean q (A.indicator 1) h k x = (q k (withStart h k x)).real A := by
  rw [pathMean, integral_indicator_one hA]

omit [∀ k, IsMarkovKernel (q k)] in
theorem pathMean_indicator_zero (hA : MeasurableSet A) (h : H) (x : ℕ → E) :
    pathMean q (A.indicator 1) h 0 x = (q 0 (start h)).real A := by
  have h0 : withStart h 0 x = start h := Prod.ext rfl (Subsingleton.elim _ _)
  rw [pathMean_indicator hA, h0]

theorem refreshStep_mem (hs : 0 ≤ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (1 - t) * (s + k + 1)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) ≤ (s + k + 1)⁻¹ := by positivity
  have h2 : (s + k + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  exact ⟨mul_nonneg (sub_nonneg.2 ht.2) h1,
    (mul_le_of_le_one_left h1 (by linarith [ht.1])).trans h2⟩



theorem stepSize_refresh {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    stepSize ((1 - w) / (t + w)) = (1 - w) * (t + 1)⁻¹ := by
  have h1 : t + w ≠ 0 := by positivity
  have h2 : t + 1 ≠ 0 := by positivity
  have h3 : 1 + (1 - w) / (t + w) = (t + 1) / (t + w) := by
    field_simp
    ring
  rw [stepSize, h3]
  field_simp

variable [StandardBorelSpace E] [Nonempty E]

omit [∀ k, IsMarkovKernel (r k)] in


theorem isUrn_pathMean (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hA : MeasurableSet A)
    (hu : ∀ k, u k ∈ Icc (0 : ℝ) 1) (hr : RefreshesMass q r A u) (h : H) :
    IsUrn (continuation q h) (futureFiltration E h) (fun k => (1 - u k) * (s + k + 1)⁻¹)
      (pathMean q (A.indicator 1) h) (fun k x => A.indicator 1 (x k)) := by
  have hm : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  refine
    { step_mem := fun k => refreshStep_mem hs (hu k) k
      adapted := fun k => HarmonicSteps.stronglyMeasurable_pathMean hm h k
      mem := fun k x => ?_
      draw_measurable := fun k => hm.comp (measurable_pi_apply k)
      draw_mem := fun k x => ?_
      draw_mean := fun k => ?_
      step := fun k x => ?_ }
  · rw [pathMean_indicator hA]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · by_cases hx : x k ∈ A
    · exact Or.inr (by simp [hx])
    · exact Or.inl (by simp [hx])
  · have hi : Integrable (fun x : ℕ → E => A.indicator (1 : E → ℝ) (x k)) (continuation q h) :=
      integrable_of_abs_le (hm.comp (measurable_pi_apply k)) fun x => abs_indicator_one_le A (x k)
    exact condExp_of_hasCondDistrib (measurable_withStart h k) (measurable_pi_apply k)
      (continuation_draw q h k) (g := fun p => A.indicator (1 : E → ℝ) p.2)
      (hm.comp measurable_snd).stronglyMeasurable hi
  · have h1 := hq.pathMean_step hs hm (abs_indicator_one_le A) h k x
    have h2 : ∫ y, A.indicator (1 : E → ℝ) y ∂(r k (withStart h k x, x k)) =
        (1 - u k) * A.indicator 1 (x k) + u k * pathMean q (A.indicator 1) h k x := by
      rw [integral_indicator_one hA, hr k, pathMean_indicator hA]
    rw [h2] at h1
    linear_combination h1

end Steps

section Rule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {A : Set E} {u : ℕ → ℝ} {n : ℕ}

 
def IsRefreshFrom (R : HarmonicRule E a) (u : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i, n ≤ i → ∀ (x : Fin i → E) (y : E), R.smoothing i (x, y) =
    ENNReal.ofReal (1 - u i) • Measure.dirac y + ENNReal.ofReal (u i) • R.opinion i x



theorem isRefreshFrom_rule (w : ℕ → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] (ha : 0 ≤ a) (n : ℕ) :
    IsRefreshFrom ((Intervention.Policy.mix (Intervention.Weights.const w h0 h1)
      Intervention.Policy.refresh).rule Q₀ ha) w n := fun i _ x y => by
  rw [(Intervention.Policy.mixture (Intervention.Weights.const w h0 h1)
      Intervention.Policy.refresh Q₀ ha).smoothing_eq, Intervention.Policy.mixture_refresh_kernel,
    Intervention.Policy.mixture_weight]
  rfl

 
theorem isRefreshFrom_polyaRule [MeasurableSingletonClass E] (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] (ha : 0 < a) :
    IsRefreshFrom (HarmonicRule.polyaRule Q₀ ha) (fun _ => 0) 0 := fun i _ x y => by
  rw [HarmonicRule.polyaRule_smoothing, sub_zero, ENNReal.ofReal_one, one_smul,
    ENNReal.ofReal_zero, zero_smul, add_zero]

theorem real_dirac (hA : MeasurableSet A) (y : E) :
    (Measure.dirac y).real A = A.indicator 1 y := by
  rw [measureReal_def, Measure.dirac_apply' _ hA]
  by_cases hy : y ∈ A <;> simp [hy]

variable {R : HarmonicRule E a}

theorem IsRefreshFrom.refreshesMass (hR : IsRefreshFrom R u n) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hA : MeasurableSet A) :
    RefreshesMass (R.future n) (R.futureSmoothing n) A fun k => u (n + k) := fun k z y => by
  have h0 := (hu (n + k)).1
  have h1 := (hu (n + k)).2
  change (R.smoothing (n + k) (Fin.append z.1 z.2, y)).real A =
    (1 - u (n + k)) * A.indicator 1 y + u (n + k) * (R.opinion (n + k) (Fin.append z.1 z.2)).real A
  rw [hR (n + k) (Nat.le_add_right n k), measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0, ← measureReal_def,
    ← measureReal_def, real_dirac hA]

variable [StandardBorelSpace E] [Nonempty E]





theorem IsRefreshFrom.isUrn (hR : IsRefreshFrom R u n) (ha : 0 < a)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hA : MeasurableSet A) (x : Fin n → E) :
    IsUrn (continuation (R.future n) x) (futureFiltration E x)
      (fun k => stepSize ((1 - u (n + k)) / (a + n + k + u (n + k))))
      (pathMean (R.future n) (A.indicator 1) x) (fun k y => A.indicator 1 (y k)) := by
  have h := isUrn_pathMean (R.harmonicSteps n) (by positivity) hA (fun k => hu (n + k))
    (hR.refreshesMass hu hA) x
  have he : (fun k : ℕ => stepSize ((1 - u (n + k)) / (a + n + k + u (n + k)))) =
      fun k : ℕ => (1 - u (n + k)) * (a + n + k + 1)⁻¹ :=
    funext fun k => stepSize_refresh (by positivity) (hu (n + k)).1
  rw [he]
  exact h




theorem IsRefreshFrom.convexLE_beta (hR : IsRefreshFrom R u n) (ha : 0 < a)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hA : MeasurableSet A) (x : Fin n → E)
    (h0 : 0 < (R.opinion n x).real A) (h1 : (R.opinion n x).real A < 1) :
    ConvexLE (R.terminalLaw (A.indicator 1) n x)
      (betaMeasure ((a + n) * (R.opinion n x).real A)
        ((a + n) * (1 - (R.opinion n x).real A))) := by
  have hm : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  have ha' : 0 < a + n := by positivity
  obtain ⟨P, hP⟩ : ∃ P : HarmonicRule E (a + n), P = HarmonicRule.polyaRule (R.opinion n x) ha' :=
    ⟨_, rfl⟩
  have hP0 : P.opinion 0 Fin.elim0 = R.opinion n x := by
    rw [hP, HarmonicRule.polyaRule_opinion]
    simp [div_self ha'.ne']
  have hPR : IsRefreshFrom P (fun _ => 0) 0 := by
    rw [hP]
    exact isRefreshFrom_polyaRule _ ha'
  have U := hR.isUrn ha hu hA x
  have U' := hPR.isUrn ha' (fun _ => ⟨le_rfl, zero_le_one⟩) hA Fin.elim0
  have hbeta : P.terminalLaw (A.indicator 1) 0 Fin.elim0 =
      betaMeasure ((a + n) * (R.opinion n x).real A)
        ((a + n) * (1 - (R.opinion n x).real A)) := by
    have hc : Measurable fun y : E => y ∈ A := measurable_mem.2 hA
    have hcA : (fun y : E => y ∈ A) ⁻¹' {True} = A := by
      ext y
      simp
    have hK : P.Keeps fun y : E => y ∈ A := by
      rw [hP]
      exact HarmonicRule.keeps_polyaRule _ ha' _
    have h2 := HarmonicRule.terminalLaw_cell hK ha' hc 0 Fin.elim0 True (by rwa [hcA, hP0])
      (by rwa [hcA, hP0])
    rwa [hcA, hP0, Nat.cast_zero, add_zero] at h2
  rw [← hbeta, R.terminalLaw_apply hm, P.terminalLaw_apply hm]
  refine U'.convexLE_limit U ((eventually_gt_atTop 0).mono fun k hk => ?_)
    (measurable_pathTerminal_right _ hm Fin.elim0).aemeasurable
    (measurable_pathTerminal_right _ hm x).aemeasurable
    ((P.harmonicSteps 0).ae_tendsto_pathTerminal (by positivity) hm (abs_indicator_one_le A)
      Fin.elim0)
    ((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hm (abs_indicator_one_le A) x)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine proposition_one U' U (v₀ := (R.opinion n x).real A) (fun y => ?_) (fun y => ?_)
    (fun i => ?_) j
  · rw [pathMean_indicator_zero hA, P.future_zero, hP0]
  · rw [pathMean_indicator_zero hA, R.future_zero]
  · have ht : 0 < a + n + (i : ℝ) := by positivity
    have hu0 := (hu (n + i)).1
    have hu1 := (hu (n + i)).2
    refine ⟨div_nonneg (sub_nonneg.2 hu1) (by positivity), ?_⟩
    simp only [Nat.cast_zero, add_zero, sub_zero]
    rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith



theorem IsRefreshFrom.integral_le_beta (hR : IsRefreshFrom R u n) (ha : 0 < a)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (hA : MeasurableSet A) (x : Fin n → E)
    (h0 : 0 < (R.opinion n x).real A) (h1 : (R.opinion n x).real A < 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hc : ConvexOn ℝ (Icc 0 1) φ) :
    ∫ z, φ z ∂(R.terminalLaw (A.indicator 1) n x) ≤
      ∫ z, φ z ∂(betaMeasure ((a + n) * (R.opinion n x).real A)
        ((a + n) * (1 - (R.opinion n x).real A))) := by
  have hm : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
  refine (hR.convexLE_beta ha hu hA x h0 h1).integral_le ?_ ?_ hφ hc
  · have U := hR.isUrn ha hu hA x
    have hT := measurable_pathTerminal_right (R.future n) hm x
    rw [R.terminalLaw_apply hm, Measure.map_apply hT measurableSet_Icc.compl]
    refine ae_iff.1 ?_
    filter_upwards [(R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hm
      (abs_indicator_one_le A) x] with y hy
    exact isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall fun k => U.mem k y)
  · exact ae_iff.1 ((Dirichlet.beta_open_interval _ _).mono fun z hz => ⟨hz.1.le, hz.2.le⟩)

end Rule

end CovarianceLoss.TimeDependentUrn
