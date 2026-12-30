import CovarianceLoss.GaussianInterval.CellKernel
import CovarianceLoss.TraceClass.Covariance
import Mathlib.Probability.Kernel.CondDistrib




















open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {q : Measure E}
  [IsProbabilityMeasure q]




theorem ae_ae_condDistrib_eq {β : Type*} [MeasurableSpace β] [MeasurableEq β] {T : E → β}
    (hT : Measurable T) : ∀ᵐ p ∂q.map T, ∀ᵐ y ∂condDistrib id T q p, T y = p := by
  have hS : MeasurableSet {z : β × E | T z.2 = z.1} :=
    measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst
  have h : ∀ᵐ z ∂(q.map T) ⊗ₘ condDistrib id T q, T z.2 = z.1 := by
    rw [compProd_map_condDistrib hT.aemeasurable aemeasurable_id]
    exact (ae_map_iff (hT.prodMk measurable_id).aemeasurable hS).2
      (Eventually.of_forall fun _ ↦ rfl)
  exact Measure.ae_ae_of_ae_compProd h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Z T : E → H}





theorem exists_isCellKernel_of_condExp_eq (hZ : StronglyMeasurable Z) (hi : MemLp Z 2 q)
    (hT : Measurable T) (hreg : q[Z | MeasurableSpace.comap T inferInstance] =ᵐ[q] T) :
    ∃ κ : Kernel E E, IsMarkovKernel κ ∧ IsCellKernel q κ ∧ (∀ e, MemLp Z 2 (κ e)) ∧
      ∀ e, ∀ᵐ y ∂κ e, T y = ∫ z, Z z ∂κ e := by
  obtain ⟨c, hc⟩ : ∃ c : Kernel H E, c = condDistrib id T q := ⟨_, rfl⟩
  have hcm : IsMarkovKernel c := by
    rw [hc]
    infer_instance
  have hmap : IsProbabilityMeasure (q.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hcomp : c ∘ₘ q.map T = q := by
    rw [hc, condDistrib_comp_map hT.aemeasurable aemeasurable_id, Measure.map_id]
  have h1 : ∀ᵐ p ∂q.map T, ∀ᵐ y ∂c p, T y = p := by
    rw [hc]
    exact ae_ae_condDistrib_eq hT
  have h2 : ∀ᵐ p ∂q.map T, MemLp Z 2 (c p) := TraceClass.ae_memLp hZ (by rwa [hcomp])
  have h3 : ∀ᵐ p ∂q.map T, ∫ y, Z y ∂c p = p := by
    have hm : MeasurableSet {p : H | ∫ y, Z y ∂c p = p} :=
      measurableSet_eq_fun (hZ.integral_kernel (κ := c)).measurable measurable_id
    rw [ae_map_iff hT.aemeasurable hm]
    filter_upwards [condExp_ae_eq_integral_condDistrib_id hT (hi.integrable (by norm_num)),
      hreg] with e he hr
    rw [hc, ← he, hr]
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (h1.and (h2.and h3)))
  have hgood (p : H) (hp : p ∉ N) :
      (∀ᵐ y ∂c p, T y = p) ∧ MemLp Z 2 (c p) ∧ ∫ y, Z y ∂c p = p := by
    by_contra hcon
    exact hp (hsub hcon)
  have hNae : ∀ᵐ p ∂q.map T, p ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨p₀, hp₀⟩ := hNae.exists
  classical
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : H → H, ρ = fun p ↦ if p ∈ N then p₀ else p := ⟨_, rfl⟩
  have hρ : Measurable ρ := by
    rw [hρdef]
    exact Measurable.ite hN measurable_const measurable_id
  have hρid {p : H} (h : p ∉ N) : ρ p = p := by
    rw [hρdef]
    exact ite_eq_right h
  have hρN (p : H) : ρ p ∉ N := by
    by_cases h : p ∈ N
    · have hp : ρ p = p₀ := by
        rw [hρdef]
        exact ite_eq_left h
      rw [hp]
      exact hp₀
    · rw [hρid h]
      exact h
  have hf : Measurable fun e ↦ ρ (T e) := hρ.comp hT
  have hκ (e : E) : c.comap (fun e ↦ ρ (T e)) hf e = c (ρ (T e)) := rfl
  refine ⟨c.comap (fun e ↦ ρ (T e)) hf, inferInstance, ⟨?_, fun x ↦ ?_⟩, fun e ↦ ?_, fun e ↦ ?_⟩
  · have hae : ∀ᵐ e ∂q, ρ (T e) = T e := by
      filter_upwards [ae_of_ae_map hT.aemeasurable hNae] with e he using hρid he
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_congr_ae (hae.mono fun e he ↦ show c.comap (fun e ↦ ρ (T e)) hf e s = c (T e) s by
        rw [hκ, he]),
      ← lintegral_map (c.measurable_coe hs) hT, ← Measure.bind_apply hs c.aemeasurable, hcomp]
  · rw [hκ]
    filter_upwards [(hgood _ (hρN (T x))).1] with y hy
    rw [hκ, hy, hρid (hρN (T x))]
  · rw [hκ]
    exact (hgood _ (hρN (T e))).2.1
  · rw [hκ]
    filter_upwards [(hgood _ (hρN (T e))).1] with y hy
    rw [hy, (hgood _ (hρN (T e))).2.2]

end CovarianceLoss.TransportRegion
