import CovarianceLoss.GaussianInterval.BootstrapLimit
import CovarianceLoss.GaussianInterval.UniformCoverage
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

section Kernel

variable {f : E → ℝ}

 
noncomputable def bootstrapMean (f : E → ℝ) {n : ℕ} (x : Fin n → E) (e : Fin n → ℝ) : ℝ :=
  (∑ j, e j * f (x j)) / ∑ j, e j

theorem measurable_bootstrapMean (hf : Measurable f) (n : ℕ) :
    Measurable fun z : (Fin n → E) × (Fin n → ℝ) => bootstrapMean f z.1 z.2 := by
  have h1 : Measurable fun z : (Fin n → E) × (Fin n → ℝ) => ∑ j, z.2 j * f (z.1 j) :=
    Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul
      (hf.comp ((measurable_pi_apply j).comp measurable_fst))
  have h2 : Measurable fun z : (Fin n → E) × (Fin n → ℝ) => ∑ j, z.2 j :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd
  exact h1.div h2

 
noncomputable def bootstrapKernel (hf : Measurable f) (n : ℕ) : Kernel (Fin n → E) ℝ where
  toFun x := (unitExponentials n).map (bootstrapMean f x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have he : (fun x : Fin n → E => (unitExponentials n).map (bootstrapMean f x) s) = fun x =>
        unitExponentials n (Prod.mk x ⁻¹'
          ((fun z : (Fin n → E) × (Fin n → ℝ) => bootstrapMean f z.1 z.2) ⁻¹' s)) := by
      funext x
      have hm : Measurable (bootstrapMean f x) :=
        (measurable_bootstrapMean hf n).comp measurable_prodMk_left
      rw [Measure.map_apply hm hs]
      rfl
    rw [he]
    exact measurable_measure_prodMk_left ((measurable_bootstrapMean hf n) hs)

theorem bootstrapKernel_apply (hf : Measurable f) (n : ℕ) (x : Fin n → E) :
    bootstrapKernel hf n x = (unitExponentials n).map (bootstrapMean f x) := rfl

instance isMarkovKernel_bootstrapKernel (hf : Measurable f) (n : ℕ) :
    IsMarkovKernel (bootstrapKernel hf n) :=
  ⟨fun x => by
    rw [bootstrapKernel_apply]
    infer_instance⟩

omit [MeasurableSpace E] in
theorem sum_sub_empMean {n : ℕ} (f : E → ℝ) (x : Fin n → E) :
    ∑ j, (f (x j) - empMean f n x) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      empMean, mul_inv_cancel_left₀ hn0, sub_self]

 
theorem empiricalErrorLaw_bootstrapKernel (hf : Measurable f) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    empiricalErrorLaw (bootstrapKernel hf) f n x =
      (unitExponentials n).map (scaledAverage fun j => f (x j) - empMean f n x) := by
  have hm : Measurable (bootstrapMean f x) :=
    (measurable_bootstrapMean hf n).comp measurable_prodMk_left
  rw [empiricalErrorLaw, bootstrapKernel_apply, Measure.map_map (by fun_prop) hm]
  refine Measure.map_congr ?_
  filter_upwards [ae_sum_pos hn] with e he
  rw [Function.comp_apply, bootstrapMean, scaledAverage]
  congr 1
  have h1 : ∑ j, (f (x j) - empMean f n x) * e j =
      ∑ j, e j * f (x j) - empMean f n x * ∑ j, e j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, sub_div, mul_div_assoc, div_self he.ne', mul_one]

 
theorem lintegral_sq_empiricalErrorLaw_bootstrapKernel (hf : Measurable f) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(empiricalErrorLaw (bootstrapKernel hf) f n x) =
      ENNReal.ofReal ((n : ℝ) / (n + 1) *
        ((n : ℝ)⁻¹ * ∑ j, (f (x j) - empMean f n x) ^ 2)) := by
  rw [empiricalErrorLaw_bootstrapKernel hf hn, lintegral_map (by fun_prop)
    (measurable_scaledAverage _), lintegral_sq_scaled_weighted hn (sum_sub_empMean f x)]

end Kernel

section StrongLaw

variable {P : Measure E} [IsProbabilityMeasure P] {f φ : E → ℝ} {B : ℝ}

 
theorem ae_tendsto_empMean (hφ : Measurable φ) (hi : Integrable φ P) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => empMean φ n (samplePrefix n ω)) atTop (𝓝 (∫ y, φ y ∂P)) := by
  have hev : ∀ i : ℕ, MeasurePreserving (fun ω : ℕ → E => ω i)
      (Measure.infinitePi fun _ : ℕ => P) P := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => φ) fun _ => hφ
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => P) (fun i ω => φ (ω i))
    ((hev 0).integrable_comp_of_integrable hi) (fun i j hij => hind.indepFun hij) fun i =>
      ⟨(hφ.comp (measurable_pi_apply i)).aemeasurable,
        (hφ.comp (measurable_pi_apply 0)).aemeasurable, by
          have h1 : ∀ k : ℕ, (Measure.infinitePi fun _ : ℕ => P).map (fun ω => φ (ω k)) =
              P.map φ := fun k => by
            rw [← (hev k).map_eq, Measure.map_map hφ (measurable_pi_apply k), (hev k).map_eq]
            rfl
          rw [h1, h1]⟩
  have hmean : ∫ ω, φ (ω 0) ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ y, φ y ∂P := by
    rw [← (hev 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      hφ.aestronglyMeasurable, (hev 0).map_eq]
  rw [hmean] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  rw [empMean, Finset.sum_range, div_eq_inv_mul]
  rfl

 
theorem ae_tendsto_empirical_variance (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, (f (samplePrefix n ω j) -
        empMean f n (samplePrefix n ω)) ^ 2) atTop (𝓝 Var[f; P]) := by
  have hL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  filter_upwards [ae_tendsto_empMean (P := P) hf (hL.integrable (by norm_num)),
    ae_tendsto_empMean (P := P) (φ := fun x => f x ^ 2) (hf.pow_const 2) hL.integrable_sq]
    with ω h1 h2
  have h3 := h2.sub (h1.pow 2)
  have h4 : Var[f; P] = ∫ y, f y ^ 2 ∂P - (∫ y, f y ∂P) ^ 2 := by
    rw [variance_eq_sub hL]
    rfl
  rw [← h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h5 : ∀ j, (f (samplePrefix n ω j) - empMean f n (samplePrefix n ω)) ^ 2 =
      f (samplePrefix n ω j) ^ 2 - 2 * empMean f n (samplePrefix n ω) * f (samplePrefix n ω j) +
        empMean f n (samplePrefix n ω) ^ 2 := fun j => by ring
  have h6 : ∑ j, f (samplePrefix n ω j) = n * empMean f n (samplePrefix n ω) := by
    rw [empMean, mul_inv_cancel_left₀ hn0]
  have h7 : empMean (fun x => f x ^ 2) n (samplePrefix n ω) =
      (n : ℝ)⁻¹ * ∑ j, f (samplePrefix n ω j) ^ 2 := rfl
  simp only [h5]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h6, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h7]
  field_simp
  ring



theorem ae_tendsto_wassersteinTwo_bootstrap (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => wassersteinTwo
        (empiricalErrorLaw (bootstrapKernel hf) f n (samplePrefix n ω))
        (gaussianReal 0 Var[f; P].toNNReal)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_empirical_variance (P := P) hf hB] with ω hω
  have hmean : ∀ n, |empMean f n (samplePrefix n ω)| ≤ |B| := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empMean]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [empMean, abs_mul, abs_of_pos (inv_pos.mpr hn0), inv_mul_le_iff₀ hn0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∑ j : Fin n, |f (samplePrefix n ω j)| ≤ ∑ _j : Fin n, |B| :=
        Finset.sum_le_sum fun j _ => (hB _).trans (le_abs_self B)
      simpa using h1
  have hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, (f (samplePrefix n ω j) -
      empMean f n (samplePrefix n ω)) ^ 2) atTop (𝓝 ((Var[f; P].toNNReal : ℝ≥0) : ℝ)) := by
    rwa [Real.coe_toNNReal _ (variance_nonneg f P)]
  have h := tendsto_wassersteinTwo_weighted (C := |B| + |B|)
    (a := fun n j => f (samplePrefix n ω j) - empMean f n (samplePrefix n ω))
    (fun n j => (abs_sub _ _).trans (add_le_add ((hB _).trans (le_abs_self B)) (hmean n)))
    (fun n => sum_sub_empMean f _) hv
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [empiricalErrorLaw_bootstrapKernel hf hn]

 
theorem vanishesInProbability_of_ae {X : ∀ n, (Fin n → E) → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => X n (samplePrefix n ω)) atTop (𝓝 0)) : VanishesInProbability P X :=
  vanishesInProbability_of_ae_prefix hX h

 
theorem vanishes_bootstrap (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (bootstrapKernel hf) f n x) (gaussianReal 0 Var[f; P].toNNReal) :=
  vanishesInProbability_of_ae
    (fun n => measurable_empiricalErrorLaw_dist (bootstrapKernel hf) hf Var[f; P].toNNReal n)
    (ae_tendsto_wassersteinTwo_bootstrap hf hB)

omit [IsProbabilityMeasure P] in
 
theorem VanishesInProbability.of_le_add {X Y Z : ∀ n, (Fin n → E) → ℝ≥0∞}
    (hY : VanishesInProbability P Y) (hZ : VanishesInProbability P Z)
    (h : ∀ᶠ n in atTop, ∀ x, X n x ≤ Y n x + Z n x) : VanishesInProbability P X := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h1 := (hY _ hε2).add (hZ _ hε2)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_le, not_le] at hcon
  have h2 := (hn (samplePrefix n ω)).trans_lt (ENNReal.add_lt_add hcon.1 hcon.2)
  rw [ENNReal.add_halves] at h2
  exact absurd hω (not_le.mpr h2)

end StrongLaw

section PartA

variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]



theorem vanishes_iff_bootstrap (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    (VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) ↔
    VanishesInProbability P fun n x => wassersteinTwo (empiricalErrorLaw κ f n x)
      (empiricalErrorLaw (bootstrapKernel hf) f n x) := by
  have hb := vanishes_bootstrap (P := P) hf hB
  have hp : ∀ (κ' : ∀ n, Kernel (Fin n → E) ℝ) [∀ n, IsMarkovKernel (κ' n)] (n : ℕ)
      (x : Fin n → E), IsProbabilityMeasure (empiricalErrorLaw κ' f n x) := fun κ' _ n x => by
    rw [empiricalErrorLaw]
    infer_instance
  constructor
  · intro h
    refine h.of_le_add hb (Eventually.of_forall fun n x => ?_)
    have := hp κ n x
    have := hp (bootstrapKernel hf) n x
    rw [wassersteinTwo_comm (empiricalErrorLaw (bootstrapKernel hf) f n x)]
    exact wassersteinTwo_triangle _ _ _
  · intro h
    refine h.of_le_add hb (Eventually.of_forall fun n x => ?_)
    have := hp κ n x
    have := hp (bootstrapKernel hf) n x
    exact wassersteinTwo_triangle _ _ _





theorem local_coverage_converse_tfae {K : ℝ≥0}
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1)
    (hdense : Ioo 0 1 ⊆ closure D) :
    List.TFAE [
      LocalCoverage P f κ D ∧ VanishesInProbability P fun n x =>
        ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1),
      VanishesInProbability P fun n x =>
        wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo (empiricalErrorLaw κ f n x)
        (empiricalErrorLaw (bootstrapKernel hf) f n x)] := by
  tfae_have 1 ↔ 2 := localCoverage_and_width_iff hK hf hB hv hD hdense
  tfae_have 2 ↔ 3 := vanishes_iff_bootstrap hf hB
  tfae_finish

end PartA

end CovarianceLoss.GaussianInterval
