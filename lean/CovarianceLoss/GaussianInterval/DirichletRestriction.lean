import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.StickConjugacy
import CovarianceLoss.GaussianInterval.UrnState
import CovarianceLoss.Intervention.UniformPath










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] {A : Set E}

open scoped Classical in
 
noncomputable def condLaw (A : Set E) (m : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨if (m : Measure E) A = 0 then (m : Measure E) else (m : Measure E)[|A], by
    split
    · infer_instance
    · exact cond_isProbabilityMeasure ‹_›⟩

theorem mul_condLaw (hA : MeasurableSet A) (m : ProbabilityMeasure E) (B : Set E) :
    (m : Measure E) A * (condLaw A m : Measure E) B = (m : Measure E) (A ∩ B) := by
  by_cases h : (m : Measure E) A = 0
  · rw [h, zero_mul, measure_mono_null inter_subset_left h]
  · have h1 : (condLaw A m : Measure E) = (m : Measure E)[|A] := ite_eq_right h
    rw [h1, mul_comm, cond_mul_eq_inter hA]

 
theorem measurable_section_apply {U : Type*} [MeasurableSpace U] {S : Set (U × E)}
    (hS : MeasurableSet S) {B : Set E} (hB : MeasurableSet B) :
    Measurable fun p : U × ProbabilityMeasure E =>
      (p.2 : Measure E) (Prod.mk p.1 ⁻¹' S ∩ B) := by
  let κ : Kernel (U × ProbabilityMeasure E) E := (evaluation E).comap Prod.snd measurable_snd
  have h : MeasurableSet {z : (U × ProbabilityMeasure E) × E | (z.1.1, z.2) ∈ S ∧ z.2 ∈ B} :=
    ((measurable_fst.fst.prodMk measurable_snd) hS).inter (measurable_snd hB)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) h

theorem measurable_condLaw {U : Type*} [MeasurableSpace U] {S : Set (U × E)}
    (hS : MeasurableSet S) :
    Measurable fun p : U × ProbabilityMeasure E => condLaw (Prod.mk p.1 ⁻¹' S) p.2 := by
  classical
  have h0 : Measurable fun p : U × ProbabilityMeasure E =>
      (p.2 : Measure E) (Prod.mk p.1 ⁻¹' S) := by
    simpa only [inter_univ] using measurable_section_apply hS (B := univ) .univ
  have h1 : Measurable fun p : U × ProbabilityMeasure E =>
      (p.2 : Measure E)[|Prod.mk p.1 ⁻¹' S] := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h2 (p : U × ProbabilityMeasure E) : (p.2 : Measure E)[|Prod.mk p.1 ⁻¹' S] B =
        ((p.2 : Measure E) (Prod.mk p.1 ⁻¹' S))⁻¹ * (p.2 : Measure E) (Prod.mk p.1 ⁻¹' S ∩ B) :=
      cond_apply (measurable_prodMk_left hS) _ _
    simp only [h2]
    exact h0.inv.mul (measurable_section_apply hS hB)
  exact (Measurable.ite (measurableSet_eq_fun h0 measurable_const)
    (measurable_subtypeVal.comp measurable_snd) h1).subtype_mk



theorem condLaw_combine (hA : MeasurableSet A) {w : ℝ} (hw : 0 < w ∧ w < 1)
    {m n : ProbabilityMeasure E} (hm : ∀ᵐ x ∂(m : Measure E), x ∈ A)
    (hn : ∀ᵐ x ∂(n : Measure E), x ∈ Aᶜ) :
    (combine w m n : Measure E) A = ENNReal.ofReal w ∧ condLaw A (combine w m n) = m := by
  have h1 : retained w = ENNReal.ofReal w := min_eq_left (ENNReal.ofReal_lt_one.mpr hw.2).le
  have h2 (B : Set E) : (combine w m n : Measure E) (A ∩ B) =
      ENNReal.ofReal w * (m : Measure E) B := by
    have h3 : (n : Measure E) (A ∩ B) = 0 :=
      measure_mono_null inter_subset_left (by simpa [ae_iff] using hn)
    have h4 : (m : Measure E) (A ∩ B) = (m : Measure E) B :=
      measure_congr (by filter_upwards [hm] with x hx using by simp [hx])
    change ((1 - retained w) • (n : Measure E) + retained w • (m : Measure E)) (A ∩ B) = _
    rw [add_apply, smul_apply, smul_apply, h3, h4, h1, smul_zero, zero_add, smul_eq_mul]
  have h5 : (combine w m n : Measure E) A = ENNReal.ofReal w := by
    simpa only [inter_univ, measure_univ, mul_one] using h2 univ
  refine ⟨h5, Subtype.ext (Measure.ext fun B _ => ?_)⟩
  have h6 := mul_condLaw hA (combine w m n) B
  rw [h5, h2] at h6
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hw.1).ne' ENNReal.ofReal_ne_top).1 h6

variable [StandardBorelSpace E] [Nonempty E] {t : ℝ} (ht : 0 < t) (q : Measure E)
  [IsProbabilityMeasure q]




theorem map_condLaw_stickLaw (hA : MeasurableSet A) [IsProbabilityMeasure q[|A]]
    [IsProbabilityMeasure q[|Aᶜ]] (h0 : 0 < t * q.real A) (h1 : 0 < t * q.real Aᶜ) :
    (stickLaw t ht q).map (fun m : ProbabilityMeasure E => ((m : Measure E).real A, condLaw A m)) =
      (betaMeasure (t * q.real A) (t * q.real Aᶜ)).prod (stickLaw (t * q.real A) h0 q[|A]) := by
  have := isProbabilityMeasureBeta h0 h1
  have hsum : t * q.real A + t * q.real Aᶜ = t := by
    rw [← mul_add, probReal_add_probReal_compl hA, mul_one]
  have hadd := stickLaw_add h0 h1 q[|A] q[|Aᶜ] q (by
    rw [hsum]
    exact smul_eq_add_cond q hA ht.le)
  have hmc : Measurable fun z : ℝ × ProbabilityMeasure E × ProbabilityMeasure E =>
      combine z.1 z.2.1 z.2.2 :=
    measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd
  have hcond : Measurable (condLaw A) :=
    (measurable_condLaw (U := Unit) (S := Prod.snd ⁻¹' A) (measurable_snd hA)).comp
      (measurable_prodMk_left (x := ()))
  have hreal : Measurable fun m : ProbabilityMeasure E => (m : Measure E).real A :=
    ((Measure.measurable_coe hA).comp measurable_subtypeVal).ennreal_toReal
  have hae : (fun m : ProbabilityMeasure E => ((m : Measure E).real A, condLaw A m)) ∘
      (fun z : ℝ × ProbabilityMeasure E × ProbabilityMeasure E => combine z.1 z.2.1 z.2.2)
      =ᵐ[(betaMeasure (t * q.real A) (t * q.real Aᶜ)).prod
        ((stickLaw (t * q.real A) h0 q[|A]).prod (stickLaw (t * q.real Aᶜ) h1 q[|Aᶜ]))]
      Prod.map id Prod.fst := by
    have h2 : ∀ᵐ z ∂((betaMeasure (t * q.real A) (t * q.real Aᶜ)).prod
        ((stickLaw (t * q.real A) h0 q[|A]).prod (stickLaw (t * q.real Aᶜ) h1 q[|Aᶜ]))),
        0 < z.1 ∧ z.1 < 1 := Measure.quasiMeasurePreserving_fst.ae (beta_open_interval _ _)
    have h3 : ∀ᵐ z ∂((betaMeasure (t * q.real A) (t * q.real Aᶜ)).prod
        ((stickLaw (t * q.real A) h0 q[|A]).prod (stickLaw (t * q.real Aᶜ) h1 q[|Aᶜ]))),
        ∀ᵐ x ∂(z.2.1 : Measure E), x ∈ A :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_stickLaw_ae h0 q[|A] (ae_cond_mem hA)))
    have h4 : ∀ᵐ z ∂((betaMeasure (t * q.real A) (t * q.real Aᶜ)).prod
        ((stickLaw (t * q.real A) h0 q[|A]).prod (stickLaw (t * q.real Aᶜ) h1 q[|Aᶜ]))),
        ∀ᵐ x ∂(z.2.2 : Measure E), x ∈ Aᶜ :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (ae_stickLaw_ae h1 q[|Aᶜ] (ae_cond_mem hA.compl)))
    filter_upwards [h2, h3, h4] with z hz hm hn
    obtain ⟨h5, h6⟩ := condLaw_combine hA hz hm hn
    refine Prod.ext ?_ h6
    change ((combine z.1 z.2.1 z.2.2 : Measure E) A).toReal = z.1
    rw [h5, ENNReal.toReal_ofReal hz.1.le]
  rw [← stickLaw_congr (hs := add_pos h0 h1) (hr := ht) hsum rfl, ← hadd,
    Measure.map_map (hreal.prodMk hcond) hmc, Measure.map_congr hae,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod,
    measure_univ, one_smul]

 
theorem lintegral_condLaw_stickLaw (hA : MeasurableSet A) (h0 : 0 < t * q.real A)
    (h1 : 0 < t * q.real Aᶜ) [IsProbabilityMeasure q[|A]] {g : ProbabilityMeasure E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ m, (m : Measure E) A * g (condLaw A m) ∂(stickLaw t ht q) =
      q A * ∫⁻ m, g m ∂(stickLaw (t * q.real A) h0 q[|A]) := by
  have := isProbabilityMeasureBeta h0 h1
  have : IsProbabilityMeasure q[|Aᶜ] := cond_isProbabilityMeasure fun h => by
    rw [Measure.real, h, ENNReal.toReal_zero, mul_zero] at h1
    exact lt_irrefl _ h1
  have hcond : Measurable (condLaw A) :=
    (measurable_condLaw (U := Unit) (S := Prod.snd ⁻¹' A) (measurable_snd hA)).comp
      (measurable_prodMk_left (x := ()))
  have hreal : Measurable fun m : ProbabilityMeasure E => (m : Measure E).real A :=
    ((Measure.measurable_coe hA).comp measurable_subtypeVal).ennreal_toReal
  have key {f : ProbabilityMeasure E → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ m, (m : Measure E) A * f (condLaw A m) ∂(stickLaw t ht q) =
        (∫⁻ b, ENNReal.ofReal b ∂(betaMeasure (t * q.real A) (t * q.real Aᶜ))) *
          ∫⁻ m, f m ∂(stickLaw (t * q.real A) h0 q[|A]) := by
    rw [← lintegral_prod_mul ENNReal.measurable_ofReal.aemeasurable hf.aemeasurable,
      ← map_condLaw_stickLaw ht q hA h0 h1,
      lintegral_map (f := fun z : ℝ × ProbabilityMeasure E => ENNReal.ofReal z.1 * f z.2)
        ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp measurable_snd))
        (hreal.prodMk hcond)]
    exact lintegral_congr fun m => by rw [ofReal_measureReal]
  have h2 := key (f := fun _ => 1) measurable_const
  have h3 : ∫⁻ m, (m : Measure E) A ∂(stickLaw t ht q) = q A := by
    have h4 : evaluation E ∘ₘ stickLaw t ht q = q :=
      mixture_eq_of_mean q fun _ hB => cell_mean ht q hB
    conv_rhs => rw [← h4, Measure.bind_apply hA (evaluation E).aemeasurable]
    rfl
  simp only [mul_one, lintegral_one, measure_univ] at h2
  rw [key hg, ← h2, h3]

end CovarianceLoss.GaussianInterval
