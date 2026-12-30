import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.PersistentCoverage.RefreshFamily












namespace CovarianceLoss.ModelClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval.HarmonicRule CovarianceLoss.GaussianInterval.PersistentSmoother
open CovarianceLoss.PersistentCoverage

universe u

section Mixture

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem map_pair_infinitePi (μ : Measure E) [IsProbabilityMeasure μ] {i j : ℕ} (hij : i ≠ j) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun ω => (ω i, ω j)) = μ.prod μ := by
  have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => ω i) (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) fun _ => measurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 (h1.indepFun hij)
  rw [h2]
  congr 1
  · exact Measure.infinitePi_map_eval (fun _ : ℕ => μ) i
  · exact Measure.infinitePi_map_eval (fun _ : ℕ => μ) j

 
theorem map_pair_mixture (π : Measure (ProbabilityMeasure E)) {i j i' j' : ℕ} (hij : i ≠ j)
    (hij' : i' ≠ j') : (drawSequence E ∘ₘ π).map (fun ω => (ω i, ω j)) =
      (drawSequence E ∘ₘ π).map fun ω => (ω i', ω j') := by
  have hm (i j : ℕ) : Measurable fun ω : ℕ → E => (ω i, ω j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [Measure.map_comp _ _ (hm i j), Measure.map_comp _ _ (hm i' j')]
  congr 1
  ext1 m
  rw [Kernel.map_apply _ (hm i j), Kernel.map_apply _ (hm i' j'), drawSequence_apply,
    map_pair_infinitePi _ hij, map_pair_infinitePi _ hij']

end Mixture

theorem integral_quadratic {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (h1 : Integrable U μ)
    (h2 : Integrable (fun ω => U ω ^ 2) μ) (α β γ : ℝ) : ∫ ω, (α + β * U ω + γ * U ω ^ 2) ∂μ =
      α + β * ∫ ω, U ω ∂μ + γ * ∫ ω, U ω ^ 2 ∂μ := by
  have h3 : Integrable (fun ω => α + β * U ω) μ := (integrable_const α).add (h1.const_mul β)
  rw [integral_add h3 (h2.const_mul γ), integral_add (integrable_const α) (h1.const_mul β),
    integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

section Refresh

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [Nonempty E] {a c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : 0 < a) (q₀ : openSimplex E) (f : E → ℝ)

 
noncomputable def refreshMean (k : ℕ) (ω : ℕ → E) : ℝ :=
  ∫ y, f y ∂(((refresh c h0 h1).rule ha q₀).opinion k (samplePrefix k ω))

omit [Nonempty E] in
theorem refreshMean_zero (ω : ℕ → E) :
    refreshMean h0 h1 ha q₀ f 0 ω = ∫ y, f y ∂(vecLaw (q₀ : EuclideanSpace ℝ E)) := by
  rw [refreshMean, opinion_refresh]
  rfl

omit [Nonempty E] in
theorem refreshMean_succ (k : ℕ) (ω : ℕ → E) : refreshMean h0 h1 ha q₀ f (k + 1) ω =
    (1 - c / (a + k + 1)) * refreshMean h0 h1 ha q₀ f k ω + c / (a + k + 1) * f (ω k) := by
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  rw [refreshMean, refreshMean, opinion_refresh, opinion_refresh, samplePrefix_succ,
    StepWeights.opinion_snoc, integral_mixDirac ((refreshSteps h0 h1 ha).nonneg k)
      ((refreshSteps h0 h1 ha).le_one k) hf Integrable.of_finite, refreshSteps_apply, smul_eq_mul,
    smul_eq_mul]

 
theorem integral_mul_next (k : ℕ) (h : (Fin k → E) → ℝ) :
    ∫ ω, h (samplePrefix k ω) * f (ω k) ∂((refresh c h0 h1).rule ha q₀).workingLaw =
      ∫ ω, h (samplePrefix k ω) * refreshMean h0 h1 ha q₀ f k ω
        ∂((refresh c h0 h1).rule ha q₀).workingLaw := by
  set R := (refresh c h0 h1).rule ha q₀ with hR
  have hm : Measurable fun ω : ℕ → E => (samplePrefix k ω, ω k) :=
    (measurable_samplePrefix k).prodMk (measurable_pi_apply k)
  have h2 := integral_map (μ := R.workingLaw) hm.aemeasurable
    (f := fun z : (Fin k → E) × E => h z.1 * f z.2)
    (measurable_of_countable _).aestronglyMeasurable
  have h3 := integral_map (μ := R.workingLaw) (measurable_samplePrefix k).aemeasurable
    (f := fun x : Fin k → E => h x * ∫ y, f y ∂(R.opinion k x))
    (measurable_of_countable _).aestronglyMeasurable
  have : IsProbabilityMeasure (R.workingLaw.map (samplePrefix k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_samplePrefix k).aemeasurable).2 inferInstance
  refine h2.symm.trans (Eq.trans ?_ h3)
  rw [(R.workingLaw_predicts k).map_eq, Measure.integral_compProd Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ∫ y, h x * f y ∂(R.opinion k x) = h x * ∫ y, f y ∂(R.opinion k x)
  exact integral_const_mul _ _

theorem integrable_prefix (k : ℕ) (h : (Fin k → E) → ℝ) :
    Integrable (fun ω => h (samplePrefix k ω)) ((refresh c h0 h1).rule ha q₀).workingLaw := by
  have : IsProbabilityMeasure (((refresh c h0 h1).rule ha q₀).workingLaw.map (samplePrefix k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_samplePrefix k).aemeasurable).2 inferInstance
  have h2 : Integrable h (((refresh c h0 h1).rule ha q₀).workingLaw.map (samplePrefix k)) :=
    Integrable.of_finite
  exact h2.comp_measurable (measurable_samplePrefix k)

 
theorem integral_draw (k : ℕ) : ∫ ω, f (ω k) ∂((refresh c h0 h1).rule ha q₀).workingLaw =
    ∫ y, f y ∂(vecLaw (q₀ : EuclideanSpace ℝ E)) := by
  have h2 (k : ℕ) : ∫ ω, f (ω k) ∂((refresh c h0 h1).rule ha q₀).workingLaw =
      ∫ ω, refreshMean h0 h1 ha q₀ f k ω ∂((refresh c h0 h1).rule ha q₀).workingLaw := by
    simpa only [one_mul] using integral_mul_next h0 h1 ha q₀ f k fun _ => 1
  rw [h2]
  induction k with
  | zero => simp only [refreshMean_zero, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    have h3 : Integrable (fun ω => refreshMean h0 h1 ha q₀ f k ω)
        ((refresh c h0 h1).rule ha q₀).workingLaw :=
      integrable_prefix h0 h1 ha q₀ k fun x =>
        ∫ y, f y ∂(((refresh c h0 h1).rule ha q₀).opinion k x)
    have h4 : Integrable (fun ω : ℕ → E => f (ω k)) ((refresh c h0 h1).rule ha q₀).workingLaw :=
      integrable_prefix h0 h1 ha q₀ (k + 1) fun x => f (x (Fin.last k))
    simp only [refreshMean_succ]
    rw [integral_add (h3.const_mul _) (h4.const_mul _), integral_const_mul, integral_const_mul, h2,
      ih]
    ring



theorem refresh_map_pair_ne [Nontrivial E] (hc0 : 0 < c) (hc1 : c < 1) :
    ((refresh c hc0.le hc1.le).rule ha q₀).workingLaw.map (fun ω => (ω 0, ω 1)) ≠
      ((refresh c hc0.le hc1.le).rule ha q₀).workingLaw.map fun ω => (ω 1, ω 2) := by
  intro hπ
  obtain ⟨i, j, hij⟩ := exists_pair_ne E
  set f : E → ℝ := fun y => if y = i then 1 else 0 with hf
  set W := ((refresh c hc0.le hc1.le).rule ha q₀).workingLaw with hW
  set m := ∫ y, f y ∂(vecLaw (q₀ : EuclideanSpace ℝ E)) with hm
  set s := ∫ y, f y ^ 2 ∂(vecLaw (q₀ : EuclideanSpace ℝ E)) with hs
  have hv : m ^ 2 < s := by
    have h2 := variance_vecLaw_pos q₀ (u := f) ⟨i, j, by simp [hf, hij.symm]⟩
    rw [variance_eq_sub (MemLp.of_discrete)] at h2
    have h3 : ∫ y, (f ^ 2) y ∂(vecLaw (q₀ : EuclideanSpace ℝ E)) = s := rfl
    linarith
  have hint (k : ℕ) (g : E → ℝ) : Integrable (fun ω : ℕ → E => g (ω k)) W :=
    integrable_prefix hc0.le hc1.le ha q₀ (k + 1) fun x => g (x (Fin.last k))
  have hmean (k : ℕ) (g : E → ℝ) :
      ∫ ω, g (ω k) ∂W = ∫ y, g y ∂(vecLaw (q₀ : EuclideanSpace ℝ E)) :=
    integral_draw hc0.le hc1.le ha q₀ g k
  set g₀ := c / (a + (0 : ℕ) + 1) with hg0
  set g₁ := c / (a + (1 : ℕ) + 1) with hg1
  have hM1 (ω : ℕ → E) : refreshMean hc0.le hc1.le ha q₀ f 1 ω = (1 - g₀) * m + g₀ * f (ω 0) := by
    rw [refreshMean_succ, refreshMean_zero]
  have hM2 (ω : ℕ → E) : refreshMean hc0.le hc1.le ha q₀ f 2 ω =
      (1 - g₁) * refreshMean hc0.le hc1.le ha q₀ f 1 ω + g₁ * f (ω 1) :=
    refreshMean_succ hc0.le hc1.le ha q₀ f 1 ω
  have hq (k : ℕ) (α β γ : ℝ) : ∫ ω, (α + β * f (ω k) + γ * f (ω k) ^ 2) ∂W =
      α + β * m + γ * s := by
    rw [integral_quadratic (hint k f) (hint k fun y => f y ^ 2), hmean k f,
      hmean k fun y => f y ^ 2]
  have hA : ∫ ω, f (ω 0) * f (ω 1) ∂W = (1 - g₀) * m * m + g₀ * s := by
    have h2 := integral_mul_next hc0.le hc1.le ha q₀ f 1 fun z => f (z 0)
    refine h2.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      ((hq 0 0 ((1 - g₀) * m) g₀).trans (by ring)))
    change f (ω 0) * refreshMean hc0.le hc1.le ha q₀ f 1 ω = _
    rw [hM1]
    ring
  have hC : ∫ ω, refreshMean hc0.le hc1.le ha q₀ f 1 ω * f (ω 1) ∂W =
      ((1 - g₀) * m) ^ 2 + 2 * ((1 - g₀) * m) * g₀ * m + g₀ ^ 2 * s := by
    have h2 := integral_mul_next hc0.le hc1.le ha q₀ f 1 fun z => (1 - g₀) * m + g₀ * f (z 0)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h2.trans (Eq.trans
      (integral_congr_ae (ae_of_all _ fun ω => ?_))
      (hq 0 (((1 - g₀) * m) ^ 2) (2 * ((1 - g₀) * m) * g₀) (g₀ ^ 2))))
    · change refreshMean hc0.le hc1.le ha q₀ f 1 ω * f (ω 1) = _
      rw [hM1]
      rfl
    · change ((1 - g₀) * m + g₀ * f (ω 0)) * refreshMean hc0.le hc1.le ha q₀ f 1 ω = _
      rw [hM1]
      ring
  have hB : ∫ ω, f (ω 1) * f (ω 2) ∂W = (1 - g₁) *
      (((1 - g₀) * m) ^ 2 + 2 * ((1 - g₀) * m) * g₀ * m + g₀ ^ 2 * s) + g₁ * s := by
    have h2 := integral_mul_next hc0.le hc1.le ha q₀ f 2 fun z => f (z 1)
    have h3 : Integrable (fun ω => refreshMean hc0.le hc1.le ha q₀ f 1 ω * f (ω 1)) W := by
      simp only [hM1]
      exact integrable_prefix hc0.le hc1.le ha q₀ 2 fun z =>
        ((1 - g₀) * m + g₀ * f (z 0)) * f (z 1)
    refine h2.trans (Eq.trans (integral_congr_ae (g := fun ω =>
      (1 - g₁) * (refreshMean hc0.le hc1.le ha q₀ f 1 ω * f (ω 1)) + g₁ * f (ω 1) ^ 2)
      (ae_of_all _ fun ω => ?_)) ?_)
    · change f (ω 1) * refreshMean hc0.le hc1.le ha q₀ f 2 ω = _
      rw [hM2]
      ring
    · rw [integral_add (h3.const_mul _) ((hint 1 fun y => f y ^ 2).const_mul _),
        integral_const_mul, integral_const_mul, hC, hmean 1 fun y => f y ^ 2]
  have hE : ∫ ω, f (ω 0) * f (ω 1) ∂W = ∫ ω, f (ω 1) * f (ω 2) ∂W := by
    have h2 (i j : ℕ) := integral_map (μ := W) (φ := fun ω : ℕ → E => (ω i, ω j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      (f := fun p : E × E => f p.1 * f p.2) (measurable_of_countable _).aestronglyMeasurable
    rw [← h2 0 1, ← h2 1 2, hπ]
  rw [hA, hB] at hE
  have hg : g₀ - g₀ ^ 2 - g₁ * (1 - g₀ ^ 2) = 0 := by
    have h2 : (s - m ^ 2) * (g₀ - g₀ ^ 2 - g₁ * (1 - g₀ ^ 2)) = 0 := by linear_combination hE
    exact (mul_eq_zero.1 h2).resolve_left (by linarith)
  have h3 : g₀ - g₀ ^ 2 - g₁ * (1 - g₀ ^ 2) =
      (a + 1 - c) * (c * (1 - c)) / ((a + 1) ^ 2 * (a + 2)) := by
    rw [hg0, hg1]
    push_cast
    field_simp
    ring
  rw [h3] at hg
  have h4 : 0 < (a + 1 - c) * (c * (1 - c)) / ((a + 1) ^ 2 * (a + 2)) := by
    have h5 : 0 < 1 - c := by linarith
    have h6 : 0 < a + 1 - c := by linarith
    positivity
  exact h4.ne' hg




theorem refresh_workingLaw_ne_mixture [Nontrivial E] (hc0 : 0 < c) (hc1 : c < 1)
    (π : Measure (ProbabilityMeasure E)) :
    ((refresh c hc0.le hc1.le).rule ha q₀).workingLaw ≠ drawSequence E ∘ₘ π := by
  intro hπ
  refine refresh_map_pair_ne ha q₀ hc0 hc1 ?_
  rw [hπ]
  exact map_pair_mixture π zero_ne_one (by norm_num)

end Refresh

end CovarianceLoss.ModelClass
