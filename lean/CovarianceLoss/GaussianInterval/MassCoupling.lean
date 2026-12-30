import CovarianceLoss.FixedKernel.RowDirichlet
import CovarianceLoss.GaussianInterval.DirichletRestriction
import CovarianceLoss.JointPath.Conditional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.FixedKernel
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] {θ : ℝ}

 
noncomputable def arc (θ : ℝ) (u : UnitAddCircle) : Set UnitAddCircle := Metric.closedBall u (θ / 2)

theorem volume_arc (h1 : θ ≤ 1) (u : UnitAddCircle) :
    volume (arc θ u) = ENNReal.ofReal θ := by
  rw [arc, AddCircle.volume_closedBall, mul_div_cancel₀ _ two_ne_zero, min_eq_right h1]

theorem mem_arc_comm {x u : UnitAddCircle} : x ∈ arc θ u ↔ u ∈ arc θ x :=
  Metric.mem_closedBall_comm

 
def marked (E : Type*) (θ : ℝ) : Set (UnitAddCircle × (E × UnitAddCircle)) :=
  {p | p.2.2 ∈ arc θ p.1}

theorem measurableSet_marked : MeasurableSet (marked E θ) :=
  measurableSet_le (measurable_snd.snd.dist measurable_fst) measurable_const

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

 
theorem lintegral_marked (h1 : θ ≤ 1) (m : Measure (E × UnitAddCircle)) [SFinite m]
    {B : Set (E × UnitAddCircle)} (hB : MeasurableSet B) :
    ∫⁻ u, m (Prod.mk u ⁻¹' marked E θ ∩ B) = ENNReal.ofReal θ * m B := by
  have hS : MeasurableSet (marked E θ ∩ Prod.snd ⁻¹' B) :=
    measurableSet_marked.inter (measurable_snd hB)
  have h2 := (Measure.prod_apply (μ := (volume : Measure UnitAddCircle)) (ν := m) hS).symm.trans
    (Measure.prod_apply_symm hS)
  refine h2.trans ?_
  have h3 (x : E × UnitAddCircle) : volume ((fun u => (u, x)) ⁻¹' (marked E θ ∩ Prod.snd ⁻¹' B)) =
      B.indicator (fun _ => ENNReal.ofReal θ) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ← volume_arc h1 x.2]
      congr 1
      ext u
      exact (and_iff_left hx).trans mem_arc_comm
    · rw [indicator_of_notMem hx]
      exact measure_mono_null (fun u hu => hx hu.2) measure_empty
  simp only [h3]
  rw [lintegral_indicator_const hB]

variable (q : Measure E)

theorem prod_marked (h1 : θ ≤ 1) (u : UnitAddCircle) (B : Set E) :
    (q.prod volume) (Prod.mk u ⁻¹' marked E θ ∩ Prod.fst ⁻¹' B) = ENNReal.ofReal θ * q B := by
  have h : Prod.mk u ⁻¹' marked E θ ∩ Prod.fst ⁻¹' B = B ×ˢ arc θ u := by
    ext x
    exact and_comm
  rw [h, Measure.prod_prod, volume_arc h1, mul_comm]

variable [IsProbabilityMeasure q]

 
theorem map_fst_cond_marked (h0 : 0 < θ) (h1 : θ ≤ 1) (u : UnitAddCircle) :
    ((q.prod volume)[|Prod.mk u ⁻¹' marked E θ]).map Prod.fst = q := by
  ext B hB
  have h2 := prod_marked q h1 u univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at h2
  rw [Measure.map_apply measurable_fst hB, cond_apply (measurable_prodMk_left measurableSet_marked),
    h2, prod_marked q h1, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h0).ne'
      ENNReal.ofReal_ne_top, one_mul]

 
noncomputable def arcPair (θ : ℝ) (p : UnitAddCircle × ProbabilityMeasure (E × UnitAddCircle)) :
    ProbabilityMeasure E × ProbabilityMeasure E :=
  (pushProbability measurable_fst p.2,
    pushProbability measurable_fst (condLaw (Prod.mk p.1 ⁻¹' marked E θ) p.2))

theorem measurable_arcPair : Measurable (arcPair (E := E) θ) :=
  ((measurable_pushProbability measurable_fst).comp measurable_snd).prodMk
    ((measurable_pushProbability measurable_fst).comp (measurable_condLaw measurableSet_marked))

theorem measurable_arcWeight : Measurable
    fun p : UnitAddCircle × ProbabilityMeasure (E × UnitAddCircle) =>
      (ENNReal.ofReal θ)⁻¹ * (p.2 : Measure (E × UnitAddCircle)) (Prod.mk p.1 ⁻¹' marked E θ) := by
  have h := measurable_section_apply (measurableSet_marked (E := E) (θ := θ)) (B := univ) .univ
  simp only [inter_univ] at h
  exact h.const_mul _



noncomputable def arcCoupling (θ : ℝ) (t : ℝ) (ht : 0 < t) (q : Measure E)
    [IsProbabilityMeasure q] : Measure (ProbabilityMeasure E × ProbabilityMeasure E) :=
  (((volume : Measure UnitAddCircle).prod (stickLaw t ht (q.prod volume))).withDensity
    fun p => (ENNReal.ofReal θ)⁻¹ * (p.2 : Measure (E × UnitAddCircle))
      (Prod.mk p.1 ⁻¹' marked E θ)).map (arcPair θ)

variable {t : ℝ} (ht : 0 < t)

theorem lintegral_arcCoupling {F : ProbabilityMeasure E × ProbabilityMeasure E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂(arcCoupling θ t ht q) =
      ∫⁻ p, (ENNReal.ofReal θ)⁻¹ * (p.2 : Measure (E × UnitAddCircle))
        (Prod.mk p.1 ⁻¹' marked E θ) * F (arcPair θ p)
          ∂((volume : Measure UnitAddCircle).prod (stickLaw t ht (q.prod volume))) := by
  rw [arcCoupling, lintegral_map hF measurable_arcPair]
  exact lintegral_withDensity_eq_lintegral_mul _ measurable_arcWeight (hF.comp measurable_arcPair)

variable [StandardBorelSpace E] [Nonempty E]

 
theorem lintegral_push_fst {h : ProbabilityMeasure E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ m, h (pushProbability measurable_fst m)
        ∂(stickLaw t ht (q.prod (volume : Measure UnitAddCircle))) =
      ∫⁻ M, h M ∂(stickLaw t ht q) := by
  have h1 := map_pushProbability_stickLaw ht (q.prod (volume : Measure UnitAddCircle))
    measurable_fst
  have h2 : (q.prod (volume : Measure UnitAddCircle)).map Prod.fst = q := Measure.fst_prod
  rw [← lintegral_map hh (measurable_pushProbability measurable_fst), h1]
  exact congrArg (fun ν : Measure (ProbabilityMeasure E) => ∫⁻ M, h M ∂ν)
    (stickLaw_congr rfl h2)

 
theorem lintegral_arcCoupling_snd (h0 : 0 < θ) (h1 : θ ≤ 1) {h : ProbabilityMeasure E → ℝ≥0∞}
    (hh : Measurable h) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ p, h p.1 * (p.2 : Measure E) A ∂(arcCoupling θ t ht q) =
      ∫⁻ M, h M * (M : Measure E) A ∂(stickLaw t ht q) := by
  have hm : Measurable fun M : ProbabilityMeasure E => (M : Measure E) A :=
    (Measure.measurable_coe hA).comp measurable_subtypeVal
  have hθ : (ENNReal.ofReal θ)⁻¹ * ENNReal.ofReal θ = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top
  have hF : Measurable fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      h p.1 * (p.2 : Measure E) A := (hh.comp measurable_fst).mul (hm.comp measurable_snd)
  rw [lintegral_arcCoupling q ht hF,
    ← lintegral_push_fst q ht (h := fun M => h M * (M : Measure E) A) (hh.mul hm)]
  refine (lintegral_prod_symm _
    (measurable_arcWeight.mul (hF.comp measurable_arcPair)).aemeasurable).trans
      (lintegral_congr fun m => ?_)
  have hB : MeasurableSet (Prod.fst ⁻¹' A : Set (E × UnitAddCircle)) := measurable_fst hA
  have h2 (u : UnitAddCircle) : (ENNReal.ofReal θ)⁻¹ * (m : Measure (E × UnitAddCircle))
      (Prod.mk u ⁻¹' marked E θ) *
        (h (arcPair θ (u, m)).1 * ((arcPair θ (u, m)).2 : Measure E) A) =
      (ENNReal.ofReal θ)⁻¹ * h (pushProbability measurable_fst m) *
        (m : Measure (E × UnitAddCircle)) (Prod.mk u ⁻¹' marked E θ ∩ Prod.fst ⁻¹' A) := by
    rw [← mul_condLaw (measurable_prodMk_left measurableSet_marked) m (Prod.fst ⁻¹' A)]
    have h3 : ((arcPair θ (u, m)).2 : Measure E) A =
        (condLaw (Prod.mk u ⁻¹' marked E θ) m : Measure (E × UnitAddCircle)) (Prod.fst ⁻¹' A) :=
      Measure.map_apply measurable_fst hA
    rw [h3]
    change _ * _ * (h (pushProbability measurable_fst m) * _) = _
    ring
  have h4 : Measurable fun u : UnitAddCircle => (m : Measure (E × UnitAddCircle))
      (Prod.mk u ⁻¹' marked E θ ∩ Prod.fst ⁻¹' A) :=
    (measurable_section_apply measurableSet_marked hB).comp (measurable_prodMk_right (y := m))
  calc _ = ∫⁻ u : UnitAddCircle, (ENNReal.ofReal θ)⁻¹ * h (pushProbability measurable_fst m) *
        (m : Measure (E × UnitAddCircle)) (Prod.mk u ⁻¹' marked E θ ∩ Prod.fst ⁻¹' A) :=
      lintegral_congr h2
    _ = h (pushProbability measurable_fst m) *
        (((ENNReal.ofReal θ)⁻¹ * ENNReal.ofReal θ) *
          (m : Measure (E × UnitAddCircle)) (Prod.fst ⁻¹' A)) := by
      rw [lintegral_const_mul _ h4, lintegral_marked h1 _ hB]
      ring
    _ = _ := by
      rw [hθ, one_mul]
      exact congrArg _ (Measure.map_apply measurable_fst hA).symm

theorem lintegral_arcCoupling_fst (h0 : 0 < θ) (h1 : θ ≤ 1) {h : ProbabilityMeasure E → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ p, h p.1 ∂(arcCoupling θ t ht q) = ∫⁻ M, h M ∂(stickLaw t ht q) := by
  simpa only [measure_univ, mul_one] using lintegral_arcCoupling_snd q ht h0 h1 hh (A := univ) .univ

 
theorem lintegral_arcCoupling_restrict (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < t * θ)
    {h : ProbabilityMeasure E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p.2 ∂(arcCoupling θ t ht q) = ∫⁻ M, h M ∂(stickLaw (t * θ) hs q) := by
  have hθ : (ENNReal.ofReal θ)⁻¹ * ENNReal.ofReal θ = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top
  have hF : Measurable fun p : ProbabilityMeasure E × ProbabilityMeasure E => h p.2 :=
    hh.comp measurable_snd
  have hp : Measurable (pushProbability (measurable_fst (α := E) (β := UnitAddCircle))) :=
    measurable_pushProbability measurable_fst
  rw [lintegral_arcCoupling q ht hF]
  refine (lintegral_prod _
    (measurable_arcWeight.mul (hF.comp measurable_arcPair)).aemeasurable).trans ?_
  have key (u : UnitAddCircle) : ∫⁻ m, (ENNReal.ofReal θ)⁻¹ *
      (m : Measure (E × UnitAddCircle)) (Prod.mk u ⁻¹' marked E θ) * h (arcPair θ (u, m)).2
        ∂(stickLaw t ht (q.prod (volume : Measure UnitAddCircle))) =
      ∫⁻ M, h M ∂(stickLaw (t * θ) hs q) := by
    set A : Set (E × UnitAddCircle) := Prod.mk u ⁻¹' marked E θ with hAdef
    have hA : MeasurableSet A := measurable_prodMk_left measurableSet_marked
    have h2 : (q.prod (volume : Measure UnitAddCircle)) A = ENNReal.ofReal θ := by
      have h3 := prod_marked q h1.le u univ
      rwa [preimage_univ, inter_univ, measure_univ, mul_one] at h3
    have h3 : (q.prod (volume : Measure UnitAddCircle)).real A = θ := by
      rw [Measure.real, h2, ENNReal.toReal_ofReal h0.le]
    have h4 : (q.prod (volume : Measure UnitAddCircle)).real Aᶜ = 1 - θ := by
      rw [probReal_compl_eq_one_sub hA, h3]
    have : IsProbabilityMeasure (q.prod (volume : Measure UnitAddCircle))[|A] :=
      cond_isProbabilityMeasure (by rw [h2]; exact (ENNReal.ofReal_pos.2 h0).ne')
    have h5 : 0 < t * (q.prod (volume : Measure UnitAddCircle)).real A := by rwa [h3]
    have h6 : 0 < t * (q.prod (volume : Measure UnitAddCircle)).real Aᶜ := by
      rw [h4]
      exact mul_pos ht (sub_pos.2 h1)
    have h7 := lintegral_condLaw_stickLaw ht (q.prod (volume : Measure UnitAddCircle)) hA h5 h6
      (hh.comp hp)
    have h8 : Measurable fun m : ProbabilityMeasure (E × UnitAddCircle) =>
        (m : Measure (E × UnitAddCircle)) A * (h ∘ pushProbability measurable_fst) (condLaw A m) :=
      ((Measure.measurable_coe hA).comp measurable_subtypeVal).mul ((hh.comp hp).comp
        ((measurable_condLaw measurableSet_marked).comp (measurable_prodMk_left (x := u))))
    calc _ = ∫⁻ m, (ENNReal.ofReal θ)⁻¹ * ((m : Measure (E × UnitAddCircle)) A *
          (h ∘ pushProbability measurable_fst) (condLaw A m))
            ∂(stickLaw t ht (q.prod (volume : Measure UnitAddCircle))) :=
        lintegral_congr fun m => mul_assoc _ _ _
      _ = ∫⁻ m, h (pushProbability measurable_fst m) ∂(stickLaw _ h5
            (q.prod (volume : Measure UnitAddCircle))[|A]) := by
        rw [lintegral_const_mul _ h8, h7, h2, ← mul_assoc, hθ, one_mul]
        rfl
      _ = ∫⁻ M, h M ∂(stickLaw _ h5
            ((q.prod (volume : Measure UnitAddCircle))[|A].map Prod.fst)) := by
        rw [← lintegral_map hh hp, map_pushProbability_stickLaw h5 _ measurable_fst]
      _ = _ := congrArg (fun ν : Measure (ProbabilityMeasure E) => ∫⁻ M, h M ∂ν)
        (stickLaw_congr (by rw [h3]) (map_fst_cond_marked q h0 h1.le u))
  calc _ = ∫⁻ _ : UnitAddCircle, ∫⁻ M, h M ∂(stickLaw (t * θ) hs q) := lintegral_congr key
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]



theorem exists_mass_coupling {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∃ π : Measure (ProbabilityMeasure E × ProbabilityMeasure E), IsProbabilityMeasure π ∧
      π.map Prod.fst = stickLaw t (hs.trans_le hst) q ∧ π.map Prod.snd = stickLaw s hs q ∧
      ∀ A, MeasurableSet A → Projects π Prod.fst (fun p => (p.2 : Measure E) A)
        (fun p => (p.1 : Measure E) A) := by
  have ht : 0 < t := hs.trans_le hst
  rcases hst.eq_or_lt with rfl | hlt
  · have hd : Measurable fun M : ProbabilityMeasure E => (M, M) :=
      measurable_id.prodMk measurable_id
    refine ⟨(stickLaw s hs q).map fun M => (M, M), ⟨?_⟩,
      ?_, ?_, fun A hA f hf => ?_⟩
    · rw [Measure.map_apply hd .univ, preimage_univ, measure_univ]
    · rw [Measure.map_map measurable_fst hd]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hd]
      exact Measure.map_id
    · have hm : Measurable fun M : ProbabilityMeasure E => (M : Measure E) A :=
        (Measure.measurable_coe hA).comp measurable_subtypeVal
      exact (lintegral_map ((hf.comp measurable_fst).mul (hm.comp measurable_snd)) hd).trans
        (lintegral_map ((hf.comp measurable_fst).mul (hm.comp measurable_fst)) hd).symm
  · have h0 : 0 < s / t := div_pos hs ht
    have h1 : s / t < 1 := (div_lt_one ht).2 hlt
    have h2 : t * (s / t) = s := mul_div_cancel₀ s ht.ne'
    have h3 {h : ProbabilityMeasure E → ℝ≥0∞} (hh : Measurable h) :=
      lintegral_arcCoupling_fst q ht h0 h1.le hh
    have h4 : (arcCoupling (s / t) t ht q).map Prod.fst = stickLaw t ht q := by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf measurable_fst, h3 hf]
    refine ⟨arcCoupling (s / t) t ht q, ?_, h4, ?_, fun A hA f hf => ?_⟩
    · constructor
      rw [← lintegral_one, h3 (h := fun _ => 1) measurable_const, lintegral_one, measure_univ]
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf measurable_snd,
        lintegral_arcCoupling_restrict q ht h0 h1 (h2.symm ▸ hs) hf]
      exact congrArg (fun ν : Measure (ProbabilityMeasure E) => ∫⁻ M, f M ∂ν)
        (stickLaw_congr h2 rfl)
    · have hm : Measurable fun M : ProbabilityMeasure E => (M : Measure E) A :=
        (Measure.measurable_coe hA).comp measurable_subtypeVal
      rw [lintegral_arcCoupling_snd q ht h0 h1.le hf hA]
      exact (h3 (hf.mul hm)).symm

end CovarianceLoss.GaussianInterval
