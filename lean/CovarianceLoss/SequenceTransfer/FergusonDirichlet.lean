import CovarianceLoss.SequenceTransfer.CountMartingale



















namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u

variable {S : Type u} [MeasurableSpace S]

section OneStep

variable {P : Measure (ℕ → S)} [IsProbabilityMeasure P]

 
theorem isCid_of_condExp_succ (h : ∀ B : Set S, MeasurableSet B → ∀ n,
    P[hit B (n + 1) | prefixFiltration S n] =ᵐ[P] prediction P B n) : IsCid P := by
  refine isCid_iff_condExp.2 fun B hB n k hnk => ?_
  induction k, hnk using Nat.le_induction with
  | base => exact EventuallyEq.rfl
  | succ k hnk ih =>
    exact ((prefixFiltration S).condExp_condExp (hit B (k + 1)) hnk).symm.trans
      ((condExp_congr_ae (h B hB k)).trans
        (((prefixFiltration S).condExp_condExp (hit B k) hnk).trans ih))

end OneStep

section Urn

variable {Q₀ : Measure (ℕ → S)} [IsProbabilityMeasure Q₀] {ν₀ : Measure S} [IsProbabilityMeasure ν₀]
  {α : ℝ} {B : Set S} {D D₀ : Set (Set S)}

 
theorem real_cellOpinion_id (hα : 0 < α) (hB : MeasurableSet B) (n : ℕ) (ω : ℕ → S) :
    (cellOpinion ν₀ Kernel.id α n (samplePrefix n ω)).real B =
      (α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω) / (α + n) := by
  have hφ : Measurable (B.indicator (1 : S → ℝ)) := measurable_one.indicator hB
  have hb (x : S) : |B.indicator (1 : S → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ B <;> simp [hx]
  have h := integral_cellOpinion (Q₀ := ν₀) (K := Kernel.id) hα hφ hb n (samplePrefix n ω)
  have h2 (i : Fin n) :
      cellMean Kernel.id (B.indicator (1 : S → ℝ)) (samplePrefix n ω i) = hit B i ω := by
    rw [cellMean, Kernel.id_apply, integral_dirac' _ _ hφ.stronglyMeasurable]
    rfl
  simp only [h2] at h
  rw [integral_indicator_one hB, integral_indicator_one hB,
    Fin.sum_univ_eq_sum_range (fun i => hit B i ω) n] at h
  rw [h, add_div, div_mul_eq_mul_div, inv_mul_eq_div]

theorem prediction_urn (h : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α) (hB : MeasurableSet B)
    (n : ℕ) : prediction Q₀ B n =ᵐ[Q₀] fun ω =>
      (α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω) / (α + n) := by
  have := isMarkovKernel_cellOpinion (Q₀ := ν₀) (K := Kernel.id) hα n
  exact (prediction_ae_eq (h n) hB).trans (ae_of_all _ fun ω => real_cellOpinion_id hα hB n ω)



theorem isCid_urn (h : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α) : IsCid Q₀ := by
  refine isCid_of_condExp_succ fun B hB n => ?_
  have hc : (0 : ℝ) < α + n := by positivity
  have hc1 : (0 : ℝ) < α + n + 1 := by positivity
  have hs : StronglyMeasurable[prefixFiltration S n]
      fun ω => α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω :=
    stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      stronglyMeasurable_hit hB (Finset.mem_range.1 hi))
  have hsum : Integrable (fun ω => ∑ i ∈ Finset.range n, hit B i ω) Q₀ :=
    integrable_finsetSum _ fun i _ => integrable_hit hB i
  have hsi : Integrable (fun ω => α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω) Q₀ :=
    (integrable_const (α * ν₀.real B)).add hsum
  have h2 : prediction Q₀ B (n + 1) =ᵐ[Q₀] (α + n + 1)⁻¹ •
      ((fun ω => α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω) + hit B n) := by
    filter_upwards [prediction_urn h hα hB (n + 1)] with ω hω
    rw [hω, Pi.smul_apply, Pi.add_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      smul_eq_mul, div_eq_inv_mul, ← add_assoc, ← add_assoc]
  refine ((prefixFiltration S).condExp_condExp (hit B (n + 1)) n.le_succ).symm.trans
    ((condExp_congr_ae h2).trans ?_)
  filter_upwards [condExp_smul (μ := Q₀) (α + n + 1)⁻¹
      ((fun ω => α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω) + hit B n) (prefixFiltration S n),
    condExp_add hsi (integrable_hit hB n) (prefixFiltration S n), prediction_urn h hα hB n]
    with ω h3 h4 h5
  rw [h3, Pi.smul_apply, h4, Pi.add_apply,
    condExp_of_stronglyMeasurable ((prefixFiltration S).le n) hs hsi, smul_eq_mul]
  change (α + n + 1)⁻¹ * (α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω +
    prediction Q₀ B n ω) = prediction Q₀ B n ω
  have h6 : α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω = (α + n) * prediction Q₀ B n ω := by
    rw [h5, mul_div_cancel₀ _ hc.ne']
  rw [h6, inv_mul_eq_iff_eq_mul₀ hc1.ne']
  ring

 
theorem sqrt_mul_meanErrorNorm_le (h : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α)
    (hD : Determines D₀ D) (n : ℕ) : ∀ᵐ ω ∂Q₀, √n * meanErrorNorm Q₀ D₀ n ω ≤ α := by
  have := hD.countable.to_subtype
  have hB (B : D₀) : MeasurableSet B.1 := hD.measurableSet B (hD.subset B.2)
  have h1 : ∀ᵐ ω ∂Q₀, ∀ B : D₀, (Q₀[samplingError B.1 n | prefixFiltration S n]) ω =
      √n * (frequency B.1 n ω - prediction Q₀ B.1 n ω) :=
    ae_all_iff.2 fun B => condExp_samplingError_of_isCid (isCid_urn h hα) (hB B) n
  have h2 : ∀ᵐ ω ∂Q₀, ∀ B : D₀, prediction Q₀ B.1 n ω =
      (α * ν₀.real B.1 + ∑ i ∈ Finset.range n, hit B.1 i ω) / (α + n) :=
    ae_all_iff.2 fun B => prediction_urn h hα (hB B) n
  filter_upwards [h1, h2] with ω h3 h4
  rw [meanErrorNorm, mul_classNorm (Real.sqrt_nonneg _)]
  refine classNorm_le hα.le fun B hB => ?_
  rw [h3 ⟨B, hB⟩, h4 ⟨B, hB⟩, ← mul_assoc, Real.mul_self_sqrt n.cast_nonneg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hα.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < α + n := by positivity
  have h5 : ∑ i ∈ Finset.range n, hit B i ω = n * frequency B n ω := by
    rw [frequency_eq, mul_inv_cancel_left₀ hn0.ne']
  have h6 : (n : ℝ) * (frequency B n ω - (α * ν₀.real B + n * frequency B n ω) / (α + n)) =
      n / (α + n) * (α * (frequency B n ω - ν₀.real B)) := by
    field_simp
    ring
  have h7 : |frequency B n ω - ν₀.real B| ≤ 1 := abs_le.2
    ⟨by linarith [frequency_nonneg (B := B) n ω, measureReal_le_one (μ := ν₀) (s := B)],
      by linarith [frequency_le_one (B := B) n ω, measureReal_nonneg (μ := ν₀) (s := B)]⟩
  have h8 : (n : ℝ) / (α + n) ≤ 1 := (div_le_one hc).2 (by linarith)
  change |(n : ℝ) * (frequency B n ω - (α * ν₀.real B + ∑ i ∈ Finset.range n, hit B i ω) /
    (α + n))| ≤ α
  rw [h5, h6, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hn0.le hc.le), abs_of_pos hα]
  calc (n : ℝ) / (α + n) * (α * |frequency B n ω - ν₀.real B|) ≤ 1 * (α * 1) := by gcongr
    _ = α := by ring

 
theorem tendstoInMeasure_meanErrorNorm_urn (h : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α)
    (hD : Determines D₀ D) : TendstoInMeasure Q₀ (meanErrorNorm Q₀ D₀) atTop fun _ => 0 := by
  have h1 : Tendsto (fun n : ℕ => α * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_natCast.const_mul α
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_meanErrorNorm Q₀ hD.countable n).aestronglyMeasurable) ?_
  filter_upwards [ae_all_iff.2 fun n => sqrt_mul_meanErrorNorm_le h hα hD n] with ω hω
  refine squeeze_zero' (Eventually.of_forall fun n => classNorm_nonneg _ _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
  exact hω n

end Urn

section Transfer

variable {P Q₀ : Measure (ℕ → S)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q₀]
  {ν₀ : Measure S} [IsProbabilityMeasure ν₀] {α : ℝ} {D D₀ : Set (Set S)}
  {a : ∀ n, Kernel (Fin n → S) S} [∀ n, IsMarkovKernel (a n)]



theorem tendstoInMeasure_predictiveError_of_urn (hQ : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α)
    (hP : IsCid P) (hPQ : P ≪ Q₀) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hWP : UniformIntegrable (errorNorm D₀) 1 P) (hWQ : UniformIntegrable (errorNorm D₀) 1 Q₀) :
    TendstoInMeasure P (predictiveError a D) atTop fun _ => 0 :=
  tendstoInMeasure_predictiveError hP hPQ hD ha hWP hWQ
    (tendstoInMeasure_meanErrorNorm_urn hQ hα hD)






theorem ae_exists_tendsto_of_urn (hQ : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α)
    (hP : IsCid P) (hPQ : P ≪ Q₀) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hW : BddAbove (Set.range fun n => ∫ ω, errorNorm D₀ n ω ^ 2 ∂Q₀))
    (hf : MemLp (density P Q₀) 2 Q₀)
    (hr : (fun n : ℕ => ∫ ω, density P Q₀ ω ^ 2 ∂Q₀ -
      ∫ ω, (Q₀[density P Q₀ | prefixFiltration S n]) ω ^ 2 ∂Q₀) =O[atTop] fun n : ℕ => (n : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n : ℕ => n * classNorm D fun B =>
      (empiricalLaw (samplePrefix n ω)).real B - (a n (samplePrefix n ω)).real B) atTop (𝓝 l) := by
  obtain ⟨c₁, hc₁⟩ := hW
  obtain ⟨c₂, hc₂0, hc₂⟩ := Asymptotics.bound_of_isBigO_nat_atTop hr
  refine ae_exists_tendsto_mul_classNorm (α := α) (c₁ := c₁) (c₂ := c₂) hP hPQ hD ha
    (fun n => sqrt_mul_meanErrorNorm_le hQ hα hD n) (fun n => hc₁ ⟨n, rfl⟩) hf fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hc₂0.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hc₂ (x := n) (inv_ne_zero hn0.ne')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0)] at h1
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hn0.le
  rwa [mul_comm c₂, mul_inv_cancel_left₀ hn0.ne'] at h2




theorem ae_exists_tendsto_of_urn_withDensity (hQ : IsUrnLaw ν₀ Kernel.id α Q₀) (hα : 0 < α)
    (hP : IsCid P) (hD : Determines D₀ D)
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) P)
    (hW : BddAbove (Set.range fun n => ∫ ω, errorNorm D₀ n ω ^ 2 ∂Q₀)) {f : (ℕ → S) → ℝ}
    (hf : MemLp f 2 Q₀) (hf0 : 0 ≤ᵐ[Q₀] f)
    (hPf : P = Q₀.withDensity fun ω => ENNReal.ofReal (f ω))
    (hr : (fun n : ℕ => ∫ ω, f ω ^ 2 ∂Q₀ - ∫ ω, (Q₀[f | prefixFiltration S n]) ω ^ 2 ∂Q₀)
      =O[atTop] fun n : ℕ => (n : ℝ)⁻¹) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n : ℕ => n * classNorm D fun B =>
      (empiricalLaw (samplePrefix n ω)).real B - (a n (samplePrefix n ω)).real B) atTop (𝓝 l) := by
  have hfd : f =ᵐ[Q₀] density P Q₀ := by
    have h1 := Measure.rnDeriv_withDensity₀ Q₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← hPf] at h1
    filter_upwards [h1, hf0] with ω h2 h3
    rw [density, h2, ENNReal.toReal_ofReal h3]
  have hPQ : P ≪ Q₀ := hPf ▸ withDensity_absolutelyContinuous _ _
  have hsq {g h : (ℕ → S) → ℝ} (hgh : g =ᵐ[Q₀] h) : ∫ ω, g ω ^ 2 ∂Q₀ = ∫ ω, h ω ^ 2 ∂Q₀ :=
    integral_congr_ae (hgh.mono fun ω hω => congrArg (fun x : ℝ => x ^ 2) hω)
  exact ae_exists_tendsto_of_urn hQ hα hP hPQ hD ha hW (hf.ae_eq hfd) (hr.congr_left fun n =>
    congrArg₂ (fun x y : ℝ => x - y) (hsq hfd) (hsq (condExp_congr_ae hfd)))

end Transfer

section Dirichlet

variable [StandardBorelSpace S] [Nonempty S] {ν₀ : Measure S} [IsProbabilityMeasure ν₀] {α : ℝ}

 
theorem isUrnLaw_polyaRule (hα : 0 < α) :
    IsUrnLaw ν₀ Kernel.id α (HarmonicRule.polyaRule ν₀ hα).workingLaw := by
  intro n
  have h1 : (HarmonicRule.polyaRule ν₀ hα).opinion n = cellOpinion ν₀ Kernel.id α n :=
    Kernel.ext fun x => by rw [HarmonicRule.polyaRule, HarmonicRule.ofCellKernel_opinion]
  exact h1 ▸ (HarmonicRule.polyaRule ν₀ hα).workingLaw_predicts n



theorem isUrnLaw_dirichletMixture (hα : 0 < α) :
    IsUrnLaw ν₀ Kernel.id α (drawSequence S ∘ₘ stickLaw α hα ν₀) := by
  rw [← HarmonicRule.workingLaw_polyaRule]
  exact isUrnLaw_polyaRule hα

end Dirichlet

end CovarianceLoss.SequenceTransfer
