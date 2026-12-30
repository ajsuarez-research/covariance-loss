import Probability.Integrability
import CovarianceLoss.HarmonicProjection
import CovarianceLoss.JointPath.Continuation
import CovarianceLoss.GaussianInterval.HarmonicConverse










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

section ConditionalLaw

variable {Ω H E : Type*} {m₀ : MeasurableSpace Ω} [mH : MeasurableSpace H] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] {μ : Measure Ω} [IsFiniteMeasure μ]

 
theorem condExp_of_hasCondDistrib {X : Ω → H} {Y : Ω → E} {q : Kernel H E} [IsMarkovKernel q]
    (hX : Measurable X) (hY : Measurable Y) (h : HasCondDistrib Y X q μ) {g : H × E → ℝ}
    (hg : StronglyMeasurable g) (hi : Integrable (fun ω => g (X ω, Y ω)) μ) :
    μ[fun ω => g (X ω, Y ω) | mH.comap X] =ᵐ[μ] fun ω => ∫ y, g (X ω, y) ∂(q (X ω)) := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hg hi
  have h2 := ae_of_ae_map hX.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hX.aemeasurable hY.aemeasurable).mp h)
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, h4]

end ConditionalLaw

section Feature

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {g : E → ℝ}
  {C : ℝ}

theorem integrable_of_abs_le (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) : Integrable g q :=
  Agreement.Probability.integrable_of_abs_le hg hC

theorem memLp_two_of_abs_le (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) : MemLp g 2 q :=
  MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

theorem abs_integral_le_of_abs_le (hC : ∀ x, |g x| ≤ C) : |∫ x, g x ∂q| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := g) (C := C)
    (ae_of_all _ fun x => (Real.norm_eq_abs (g x)).trans_le (hC x))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1

theorem featureVariance_eq_variance (hg : MemLp g 2 q) : featureVariance q g = Var[g; q] := by
  rw [variance_eq_sub hg, featureVariance]
  simp only [Real.norm_eq_abs, sq_abs, Pi.pow_apply]

end Feature

section Terminal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}

 
theorem HarmonicPath.ae_tendsto_limsup (h : HarmonicPath μ ℱ X Y D s B c w) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (limsup (fun k => X k ω) atTop)) := by
  obtain ⟨T, hT⟩ := h.meanMartingale.exists_limit (C := 2 * B) fun k => by
    filter_upwards [h.mean_bound k] with ω hω
    rw [Real.norm_eq_abs]
    linarith [abs_sub (X k ω) c, h.abs_center_le]
  filter_upwards [hT] with ω hω
  have h1 : Tendsto (fun k => X k ω) atTop (𝓝 (T ω + c)) := by simpa using hω.add_const c
  rwa [h1.limsup_eq]

end Terminal

universe u

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]




structure HarmonicSteps (q : (k : ℕ) → Kernel (History H E k) E)
    (r : (k : ℕ) → Kernel (History H E k × E) E) (s : ℝ) : Prop where
  invariant : ∀ k z, (r k).sectR z ∘ₘ q k z = q k z
  update : ∀ k z x, q (k + 1) (append (z, x)) =
    ENNReal.ofReal (1 - (s + k + 1)⁻¹) • q k z + ENNReal.ofReal (s + k + 1)⁻¹ • r k (z, x)

 
noncomputable def pathMean (q : (k : ℕ) → Kernel (History H E k) E) (g : E → ℝ) (h : H) (k : ℕ)
    (x : ℕ → E) : ℝ :=
  ∫ y, g y ∂(q k (withStart h k x))



noncomputable def pathStepLoss (q : (k : ℕ) → Kernel (History H E k) E)
    (r : (k : ℕ) → Kernel (History H E k × E) E) (f : E → ℝ) (h : H) (k : ℕ) (x : ℕ → E) : ℝ :=
  ∫ y, Var[f; r k (withStart h k x, y)] ∂(q k (withStart h k x))

 
noncomputable def pathTerminal (q : (k : ℕ) → Kernel (History H E k) E) (f : E → ℝ) (h : H)
    (x : ℕ → E) : ℝ :=
  limsup (fun k => pathMean q f h k x) atTop

 
def futureFiltration (E : Type u) [MeasurableSpace E] (h : H) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) where
  seq k := MeasurableSpace.comap (withStart (E := E) h k) inferInstance
  le' k := (measurable_withStart h k).comap_le
  mono' := by
    refine monotone_nat_of_le_succ fun k => ?_
    let g : History H E (k + 1) → History H E k := fun z => (z.1, fun i => z.2 i.castSucc)
    have hg : Measurable g := measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_snd)
    exact (hg.comp (show Measurable[MeasurableSpace.comap (withStart h (k + 1)) inferInstance]
      (withStart h (k + 1) : (ℕ → E) → _) from Measurable.of_comap_le le_rfl)).comap_le

namespace HarmonicSteps

variable {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History H E k × E) E} [∀ k, IsMarkovKernel (r k)] {s : ℝ}
  {f g : E → ℝ} {B C : ℝ}

omit [∀ k, IsMarkovKernel (r k)] in
 
theorem pathMean_step (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hg : Measurable g)
    (hC : ∀ x, |g x| ≤ C) (h : H) (k : ℕ) (x : ℕ → E) :
    pathMean q g h (k + 1) x - pathMean q g h k x =
      (s + k + 1)⁻¹ * (∫ y, g y ∂(r k (withStart h k x, x k)) - pathMean q g h k x) := by
  have h1 : 1 ≤ s + k + 1 := le_add_of_nonneg_left (by positivity)
  have h2 := harmonic_feature_step (Φ := g) (g := (s + k + 1)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ h1) (hq.update k (withStart h k x) (x k))
    (integrable_of_abs_le hg hC) (integrable_of_abs_le hg hC)
  rwa [← withStart_succ, smul_eq_mul] at h2

omit [∀ k, IsMarkovKernel (q k)] [∀ k, IsMarkovKernel (r k)] in
theorem stronglyMeasurable_pathMean (hg : Measurable g) (h : H) (k : ℕ) :
    StronglyMeasurable[futureFiltration E h k] (pathMean q g h k) :=
  (hg.stronglyMeasurable.integral_kernel (κ := q k)).comp_measurable
    (show Measurable[futureFiltration E h k] (withStart h k : (ℕ → E) → _) from
      Measurable.of_comap_le le_rfl)

omit [∀ k, IsMarkovKernel (q k)] [∀ k, IsMarkovKernel (r k)] in
 
theorem stronglyMeasurable_innovation (hg : Measurable g) (k : ℕ) :
    StronglyMeasurable fun p : History H E k × E =>
      (s + k + 1)⁻¹ * (∫ y, g y ∂(r k p) - ∫ y, g y ∂(q k p.1)) :=
  ((hg.stronglyMeasurable.integral_kernel (κ := r k)).sub
    ((hg.stronglyMeasurable.integral_kernel (κ := q k)).comp_measurable measurable_fst)).const_mul _

variable [StandardBorelSpace E] [Nonempty E]

omit [∀ k, IsMarkovKernel (r k)] in
 
theorem condExp_innovation (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hg : Measurable g)
    (hC : ∀ x, |g x| ≤ C) (h : H) (k : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (continuation q h)[fun x => φ (pathMean q g h (k + 1) x - pathMean q g h k x) |
        futureFiltration E h k] =ᵐ[continuation q h]
      fun x => ∫ y, φ ((s + k + 1)⁻¹ * (∫ z, g z ∂(r k (withStart h k x, y)) -
        pathMean q g h k x)) ∂(q k (withStart h k x)) := by
  have h1 : ∀ x : ℕ → E, |pathMean q g h (k + 1) x - pathMean q g h k x| ≤ 2 * C := fun x => by
    have h2 : |pathMean q g h (k + 1) x| ≤ C := abs_integral_le_of_abs_le hC
    have h3 : |pathMean q g h k x| ≤ C := abs_integral_le_of_abs_le hC
    linarith [abs_sub (pathMean q g h (k + 1) x) (pathMean q g h k x)]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(2 * C)) (b := 2 * C)).exists_bound_of_continuousOn
    hφ.continuousOn
  obtain ⟨G, hG⟩ : ∃ G : History H E k × E → ℝ, G = fun p =>
    φ ((s + k + 1)⁻¹ * (∫ y, g y ∂(r k p) - ∫ y, g y ∂(q k p.1))) := ⟨_, rfl⟩
  have hm : StronglyMeasurable G := by
    rw [hG]
    exact hφ.comp_stronglyMeasurable
      (stronglyMeasurable_innovation (q := q) (r := r) (s := s) hg k)
  have he : ∀ x : ℕ → E, φ (pathMean q g h (k + 1) x - pathMean q g h k x) =
      G (withStart h k x, x k) := fun x => by
    rw [hq.pathMean_step hs hg hC h k x, hG, pathMean]
  have hi : Integrable (fun x : ℕ → E => G (withStart h k x, x k)) (continuation q h) := by
    refine Integrable.of_bound (hm.comp_measurable
      ((measurable_withStart h k).prodMk (measurable_pi_apply k))).aestronglyMeasurable M
        (ae_of_all _ fun x => ?_)
    rw [← he x]
    exact hM _ (abs_le.1 (h1 x))
  refine (condExp_congr_ae (ae_of_all _ he)).trans ((condExp_of_hasCondDistrib
    (measurable_withStart h k) (measurable_pi_apply k) (continuation_draw q h k) hm hi).trans
      (ae_of_all _ fun x => ?_))
  simp only [hG, pathMean]

 
theorem condExp_pathMean_step (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hg : Measurable g)
    (hC : ∀ x, |g x| ≤ C) (h : H) (k : ℕ) :
    (continuation q h)[fun x => pathMean q g h (k + 1) x - pathMean q g h k x |
        futureFiltration E h k] =ᵐ[continuation q h] 0 := by
  refine (hq.condExp_innovation hs hg hC h k (φ := fun t => t) continuous_id).trans
    (ae_of_all _ fun x => ?_)
  have h1 := invariant_average (hq.invariant k (withStart h k x)) (integrable_of_abs_le hg hC)
  have h2 : Integrable (fun y => ∫ z, g z ∂(r k (withStart h k x, y))) (q k (withStart h k x)) :=
    integrable_of_abs_le ((hg.stronglyMeasurable.integral_kernel (κ := r k)).measurable.comp
      measurable_prodMk_left) fun y => abs_integral_le_of_abs_le hC
  simp only [Kernel.sectR_apply] at h1
  simp only [Pi.zero_apply]
  rw [integral_const_mul, integral_sub h2 (integrable_const _), h1, integral_const, probReal_univ,
    one_smul, pathMean, sub_self, mul_zero]

 
theorem condExp_pathMean_step_sq (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (h : H) (k : ℕ) :
    (continuation q h)[fun x => (pathMean q f h (k + 1) x - pathMean q f h k x) ^ 2 |
        futureFiltration E h k] =ᵐ[continuation q h]
      fun x => (pathMean q (fun y => f y ^ 2) h k x - pathMean q f h k x ^ 2 -
        pathStepLoss q r f h k x) / (s + k + 1) ^ 2 := by
  refine (hq.condExp_innovation hs hf hB h k (φ := fun t => t ^ 2) (by fun_prop)).trans
    (ae_of_all _ fun x => ?_)
  have h1 := invariant_step_variance (hq.invariant k (withStart h k x))
    (memLp_two_of_abs_le hf hB) (s + k + 1)
  have h2 : kernelLoss (q k (withStart h k x)) ((r k).sectR (withStart h k x)) f =
      pathStepLoss q r f h k x := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact featureVariance_eq_variance (memLp_two_of_abs_le hf hB)
  rw [h2, featureVariance] at h1
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, Kernel.sectR_apply] at h1
  exact h1

 
theorem harmonicPath (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (h : H) :
    HarmonicPath (continuation q h) (futureFiltration E h) (pathMean q f h)
      (pathMean q (fun x => f x ^ 2) h) (pathStepLoss q r f h) s B (∫ y, f y ∂(q 0 (start h)))
      (∫ y, f y ^ 2 ∂(q 0 (start h))) := by
  have h0 : ∀ x : ℕ → E, withStart h 0 x = start h := fun x =>
    Prod.ext rfl (Subsingleton.elim _ _)
  have hf2 : Measurable fun x => f x ^ 2 := hf.pow_const 2
  have hB2 : ∀ x, |f x ^ 2| ≤ B ^ 2 := fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have hY0 : ∀ (p : Measure E), 0 ≤ ∫ y, f y ^ 2 ∂p := fun p => integral_nonneg fun y => sq_nonneg _
  have hY1 : ∀ (p : Measure E) [IsProbabilityMeasure p], ∫ y, f y ^ 2 ∂p ≤ B ^ 2 := fun p _ =>
    (le_abs_self _).trans (abs_integral_le_of_abs_le hB2)
  refine
    { mean_start := ae_of_all _ fun x => by rw [pathMean, h0]
      square_start := ae_of_all _ fun x => by rw [pathMean, h0]
      mean_adapted := stronglyMeasurable_pathMean hf h
      square_adapted := stronglyMeasurable_pathMean hf2 h
      mean_bound := fun k => ae_of_all _ fun x => abs_integral_le_of_abs_le hB
      square_nonneg := fun k => ae_of_all _ fun x => hY0 _
      square_bound := fun k => ae_of_all _ fun x => hY1 _
      loss_nonneg := fun k => ae_of_all _ fun x => integral_nonneg fun y => variance_nonneg _ _
      mean_step := fun k => ae_of_all _ fun x => ?_
      square_step := fun k => ae_of_all _ fun x => ?_
      mean_centred := hq.condExp_pathMean_step hs hf hB h
      square_centred := hq.condExp_pathMean_step hs hf2 hB2 h
      variance := hq.condExp_pathMean_step_sq hs hf hB h }
  · have h1 : 0 < s + k + 1 := by positivity
    have h2 : |∫ y, f y ∂(r k (withStart h k x, x k))| ≤ B := abs_integral_le_of_abs_le hB
    have h3 : |pathMean q f h k x| ≤ B := abs_integral_le_of_abs_le hB
    rw [hq.pathMean_step hs hf hB h k x, abs_mul, abs_of_pos (inv_pos.2 h1), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1).le
    linarith [abs_sub (∫ y, f y ∂(r k (withStart h k x, x k))) (pathMean q f h k x)]
  · have h1 : 0 < s + k + 1 := by positivity
    rw [hq.pathMean_step hs hf2 hB2 h k x, abs_mul, abs_of_pos (inv_pos.2 h1), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1).le
    have h2 := hY0 (r k (withStart h k x, x k))
    have h3 := hY1 (r k (withStart h k x, x k))
    have h4 : 0 ≤ pathMean q (fun x => f x ^ 2) h k x := hY0 _
    have h5 : pathMean q (fun x => f x ^ 2) h k x ≤ B ^ 2 := hY1 _
    rw [abs_le]
    constructor <;> linarith

 
theorem ae_tendsto_pathTerminal (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (h : H) :
    ∀ᵐ x ∂(continuation q h),
      Tendsto (fun k => pathMean q f h k x) atTop (𝓝 (pathTerminal q f h x)) :=
  (hq.harmonicPath hs hf hB h).ae_tendsto_limsup

 
theorem integral_pathTerminal (hq : HarmonicSteps q r s) (hs : 0 ≤ s) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (h : H) :
    ∫ x, pathTerminal q f h x ∂(continuation q h) = ∫ y, f y ∂(q 0 (start h)) :=
  (hq.harmonicPath hs hf hB h).integral_terminal (hq.ae_tendsto_pathTerminal hs hf hB h)



theorem terminalBounds (hq : HarmonicSteps q r s) (hs : 0 < s) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (h : H) {n : ℕ} (hn : (n : ℝ) ≤ s) :
    TerminalBounds ((continuation q h).map (pathTerminal q f h)) s B Var[f; q 0 (start h)]
      (pathLoss (continuation q h) (pathStepLoss q r f h) s n) n := by
  have h2 := (hq.harmonicPath hs.le hf hB h).terminalBounds hs
    (hq.ae_tendsto_pathTerminal hs.le hf hB h) hn
  have h3 : Var[f; q 0 (start h)] =
      ∫ y, f y ^ 2 ∂(q 0 (start h)) - (∫ y, f y ∂(q 0 (start h))) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    simp only [Pi.pow_apply]
  rw [h3]
  exact h2

end HarmonicSteps

end CovarianceLoss.GaussianInterval
