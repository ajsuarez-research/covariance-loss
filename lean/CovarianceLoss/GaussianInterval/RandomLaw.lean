import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.GaussianInterval.Uniqueness










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

theorem normalQuantile_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    normalQuantile (1 - p) = -normalQuantile p := by
  rw [← normalQuantile_stdCDF (-normalQuantile p), stdCDF_neg, stdCDF_normalQuantile hp0 hp1]

theorem map_normalQuantile :
    (volume.restrict (Ioo (0 : ℝ) 1)).map normalQuantile = gaussianReal 0 1 := by
  rw [← lawQuantile_gaussianReal]
  exact map_lawQuantile (gaussianReal 0 1)



theorem eq_gaussianReal_of_ae_interval (ν : Measure ℝ) [IsProbabilityMeasure ν] {y t : ℝ}
    (h : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      y + lawMidpoint ν u = t ∧ lawHalfWidth ν u = normalQuantile ((1 + u) / 2)) :
    ν = gaussianReal (t - y) 1 := by
  have hs : MeasurableSet {p : ℝ | lawQuantile ν p = (t - y) + normalQuantile p} :=
    measurableSet_eq_fun (measurable_lawQuantile_right ν)
      (measurable_const.add measurable_normalQuantile)
  have hpair : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (1 + u) / 2 ∈ {p : ℝ | lawQuantile ν p = (t - y) + normalQuantile p} ∧
        (1 - u) / 2 ∈ {p : ℝ | lawQuantile ν p = (t - y) + normalQuantile p} := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with u hu hu01
    have hsym : normalQuantile ((1 - u) / 2) = -normalQuantile ((1 + u) / 2) := by
      rw [← normalQuantile_one_sub (by linarith [hu01.1]) (by linarith [hu01.2])]
      congr 1
      ring
    have h1 := lawMidpoint_add_lawHalfWidth ν u
    have h2 := lawMidpoint_sub_lawHalfWidth ν u
    constructor
    · linarith [hu.1, hu.2]
    · linarith [hu.1, hu.2]
  have hae := (ae_pairing_iff hs).mp hpair
  calc ν = (volume.restrict (Ioo (0 : ℝ) 1)).map (lawQuantile ν) := (map_lawQuantile ν).symm
    _ = (volume.restrict (Ioo (0 : ℝ) 1)).map (fun p => (t - y) + normalQuantile p) :=
        Measure.map_congr hae
    _ = ((volume.restrict (Ioo (0 : ℝ) 1)).map normalQuantile).map (fun x => (t - y) + x) :=
        (Measure.map_map (measurable_const_add (t - y)) measurable_normalQuantile).symm
    _ = gaussianReal (t - y) 1 := by
        rw [map_normalQuantile, gaussianReal_map_const_add, zero_add]

section RandomLaw

variable {Ω : Type*} [MeasurableSpace Ω] {R : ℝ → Measure Ω} {T Y : Ω → ℝ}
  {μ : Ω → ProbabilityMeasure ℝ}



theorem random_law_eq_gaussianReal_sub (hT : Measurable T) (hY : Measurable Y) (hμ : Measurable μ)
    (hlaw : (R 0).map T = gaussianReal 0 1)
    (hdens : ∀ h, R h = (R 0).withDensity fun ω => ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)))
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      u ≤ (R h).real {ω | |Y ω + lawMidpoint (μ ω) u - h| ≤ lawHalfWidth (μ ω) u})
    (hwidth : ∀ h,
      ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (lawHalfWidth (μ ω) u ^ 2)) ∂(R h) ≤ 1) :
    ∀ h, ∀ᵐ ω ∂(R h), (μ ω : Measure ℝ) = gaussianReal (T ω - Y ω) 1 := by
  have hx : Measurable fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ => (x.1.2.2, x.2) :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hy : Measurable fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ => x.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hm : Measurable fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ =>
      lawMidpoint (x.1.2.2 : Measure ℝ) x.2 :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2)
      (f := fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ => (x.1.2.2, x.2))
      measurable_lawMidpoint hx
  have hC : Measurable fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ =>
      x.1.2.1 + lawMidpoint (x.1.2.2 : Measure ℝ) x.2 := hy.add hm
  have hr : Measurable fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ =>
      lawHalfWidth (x.1.2.2 : Measure ℝ) x.2 :=
    Measurable.comp (g := fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2)
      (f := fun x : (ℝ × (ℝ × ProbabilityMeasure ℝ)) × ℝ => (x.1.2.2, x.2))
      measurable_lawHalfWidth hx
  have h := gaussian_interval_uniqueness (U := fun ω => (Y ω, μ ω))
    (C := fun x u => x.2.1 + lawMidpoint (x.2.2 : Measure ℝ) u)
    (r := fun x u => lawHalfWidth (x.2.2 : Measure ℝ) u) hT (hY.prodMk hμ) hlaw hdens
    hC hr (fun x u hu => lawHalfWidth_nonneg (x.2.2 : Measure ℝ) hu) hcov hwidth
  intro s
  filter_upwards [h s] with ω hω
  exact eq_gaussianReal_of_ae_interval (μ ω : Measure ℝ) hω



theorem shifted_random_law_eq_gaussianReal (hT : Measurable T) (hY : Measurable Y)
    (hμ : Measurable μ) (hlaw : (R 0).map T = gaussianReal 0 1)
    (hdens : ∀ h, R h = (R 0).withDensity fun ω => ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)))
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      u ≤ (R h).real {ω | |Y ω + lawMidpoint (μ ω) u - h| ≤ lawHalfWidth (μ ω) u})
    (hwidth : ∀ h,
      ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (lawHalfWidth (μ ω) u ^ 2)) ∂(R h) ≤ 1) :
    ∀ h, ∀ᵐ ω ∂(R h), (μ ω : Measure ℝ).map (fun x => Y ω + x) = gaussianReal (T ω) 1 := by
  intro s
  filter_upwards [random_law_eq_gaussianReal_sub hT hY hμ hlaw hdens hcov hwidth s] with ω hω
  rw [hω, gaussianReal_map_const_add, sub_add_cancel]

 
theorem random_law_uniqueness (hT : Measurable T) (hY : Measurable Y) (hμ : Measurable μ)
    (hlaw : (R 0).map T = gaussianReal 0 1)
    (hdens : ∀ h, R h = (R 0).withDensity fun ω => ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)))
    (hcov : ∀ h, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      u ≤ (R h).real {ω | |Y ω + lawMidpoint (μ ω) u - h| ≤ lawHalfWidth (μ ω) u})
    (hwidth : ∀ h,
      ∫⁻ ω, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (lawHalfWidth (μ ω) u ^ 2)) ∂(R h) ≤ 1)
    (hmean : ∀ᵐ ω ∂(R 0), ∫ x, x ∂(μ ω : Measure ℝ) = 0) :
    ∀ h, ∀ᵐ ω ∂(R h), Y ω = T ω ∧ (μ ω : Measure ℝ) = gaussianReal 0 1 := by
  intro s
  have hac : R s ≪ R 0 := by
    rw [hdens s]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [random_law_eq_gaussianReal_sub hT hY hμ hlaw hdens hcov hwidth s,
    hac.ae_le hmean] with ω hω hm
  rw [hω, integral_id_gaussianReal] at hm
  exact ⟨by linarith, by rw [hω, hm]⟩

end RandomLaw

end CovarianceLoss.GaussianInterval
