import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.GaussianInterval.PolyaExit
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.GaussianInterval.StickConjugacy











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u

theorem stickLaw_congr {E : Type*} [MeasurableSpace E] {s r : ℝ} {hs : 0 < s} {hr : 0 < r}
    {q p : Measure E} [IsProbabilityMeasure q] [IsProbabilityMeasure p] (h : s = r) (hq : q = p) :
    stickLaw s hs q = stickLaw r hr p := by
  subst h
  subst hq
  rfl

 
theorem eq_of_map_samplePrefix {E : Type*} [MeasurableSpace E] {μ ν : Measure (ℕ → E)}
    [IsFiniteMeasure ν] (h : ∀ n, μ.map (samplePrefix n) = ν.map (samplePrefix n)) : μ = ν := by
  let P := fun I : Finset ℕ => ν.map I.restrict
  have hP (I : Finset ℕ) : IsFiniteMeasure (P I) := by unfold P; infer_instance
  have hν : IsProjectiveLimit (α := fun _ : ℕ => E) ν P := fun _ => rfl
  refine IsProjectiveLimit.unique (fun I => ?_) hν
  let g : (Fin (I.sup id + 1) → E) → I → E := fun z i =>
    z ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have h1 := congrArg (Measure.map g) (h (I.sup id + 1))
  rw [Measure.map_map hg (measurable_samplePrefix _),
    Measure.map_map hg (measurable_samplePrefix _)] at h1
  exact h1

 
noncomputable def drawSequence (E : Type*) [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] : Kernel (ProbabilityMeasure E) (ℕ → E) :=
  ⟨fun m => Measure.infinitePi fun _ : ℕ => (m : Measure E), measurable_iid (evaluation E)⟩

theorem drawSequence_apply {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (m : ProbabilityMeasure E) :
    drawSequence E m = Measure.infinitePi fun _ : ℕ => (m : Measure E) := rfl

instance isMarkovKernel_drawSequence (E : Type*) [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] : IsMarkovKernel (drawSequence E) :=
  ⟨fun m => by rw [drawSequence_apply]; infer_instance⟩

namespace HarmonicRule

section Identity

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a)

theorem keeps_polyaRule {J : Type*} (c : E → J) : (polyaRule Q₀ ha).Keeps c := by
  intro n x y
  rw [polyaRule_smoothing, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

 
theorem scaled_opinion_polyaRule (n : ℕ) (x : Fin n → E) (y : E) :
    ENNReal.ofReal (a + n + 1) •
        (polyaRule Q₀ ha).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (a + n) • (polyaRule Q₀ ha).opinion n x + Measure.dirac y := by
  have h : 0 < a + n + 1 := by positivity
  have h1 : (a + n + 1) * (1 - (a + n + 1)⁻¹) = a + n := by field_simp; ring
  rw [(polyaRule Q₀ ha).update, polyaRule_smoothing, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul h.le, ← ENNReal.ofReal_mul h.le, h1, mul_inv_cancel₀ h.ne',
    ENNReal.ofReal_one, one_smul]

end Identity

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}

section Occupation

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E] (R : HarmonicRule E a)



theorem ae_cellVector_occupation (ha : 0 < a) {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {c : E → J} (hc : Measurable c) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂(continuation (R.future n) x),
      cellVector c (R.occupation (joinedPath x y)) = cellLimit (R.future n) c x y := by
  filter_upwards [R.occupation_eq_posteriorMean ha n x, ae_all_iff.2 fun j =>
    R.ae_posteriorMean_mass ha n x (hc (measurableSet_singleton j))] with y h1 h2
  funext j
  have h3 (k : ℕ) : pathMean (R.future n) ((c ⁻¹' {j}).indicator 1) x k y =
      (R.future n k (withStart x k y)).real (c ⁻¹' {j}) :=
    integral_indicator_one (hc (measurableSet_singleton j))
  rw [cellVector, cell, h1, cellLimit, pathTerminal]
  simp only [h3]
  exact (h2 j).1.limsup_eq.symm



theorem occupationPosterior_of_keeps (ha : 0 < a)
    (hR : ∀ (I : Finset ℚ) (c : E → I → Bool), Measurable c → R.Keeps c) (n : ℕ) (x : Fin n → E) :
    R.occupationPosterior n x = stickLaw (a + n) (by positivity) (R.opinion n x) := by
  refine law_eq_of_partitions fun I c hc => ?_
  classical
  have hm : Measurable (R.occupation ∘ joinedPath x) :=
    R.measurable_occupation.comp ((measurable_joinedPath n).comp measurable_prodMk_left)
  have h : cellVector c ∘ R.occupation ∘ joinedPath x =ᵐ[continuation (R.future n) x]
      cellLimit (R.future n) c x := R.ae_cellVector_occupation ha hc n x
  rw [occupationPosterior_apply, Measure.map_map (measurable_cellVector hc) hm,
    Measure.map_congr h,
    map_cellLimit (R.harmonicSteps n) (by positivity) hc ((hR I c hc).keepsCells n) x,
    map_cellVector_stickLaw _ _ hc, R.future_zero]

end Occupation

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)



theorem occupationPosterior_polyaRule [TopologicalSpace E] [PolishSpace E] [BorelSpace E] (n : ℕ)
    (x : Fin n → E) : (polyaRule Q₀ ha).occupationPosterior n x =
      stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x) :=
  (polyaRule Q₀ ha).occupationPosterior_of_keeps ha (fun _ c _ => keeps_polyaRule Q₀ ha c) n x

 
theorem lintegral_drawSequence (n : ℕ) {f : (Fin n → E) → ProbabilityMeasure E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ m, ∫⁻ ω, f (samplePrefix n ω) m ∂(drawSequence E m) ∂(stickLaw a ha Q₀) =
      ∫⁻ x, ∫⁻ m, f x m ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n x))
        ∂((polyaRule Q₀ ha).workingLaw.map (samplePrefix n)) := by
  set R := polyaRule Q₀ ha with hR
  induction n with
  | zero =>
    have h1 (ω : ℕ → E) : samplePrefix 0 ω = Fin.elim0 := Subsingleton.elim _ _
    have h2 : R.workingLaw.map (samplePrefix 0) = Measure.dirac Fin.elim0 := by
      rw [show (samplePrefix 0 : (ℕ → E) → Fin 0 → E) = fun _ => Fin.elim0 from funext h1,
        Measure.map_const, measure_univ, one_smul]
    have h3 : R.opinion 0 Fin.elim0 = Q₀ := by
      rw [hR, polyaRule_opinion, Nat.cast_zero, add_zero, div_self ha.ne', ENNReal.ofReal_one,
        one_smul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h4 : stickLaw (a + (0 : ℕ)) (by positivity) (R.opinion 0 Fin.elim0) = stickLaw a ha Q₀ :=
      stickLaw_congr (by rw [Nat.cast_zero, add_zero]) h3
    have h5 : Measurable fun x => ∫⁻ m, f x m ∂(stickLaw (a + (0 : ℕ)) (by positivity)
        (R.opinion 0 x)) := Subsingleton.measurable
    rw [h2, lintegral_dirac' _ h5, h4]
    simp only [h1, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    have hn : 0 < a + n := by positivity
    have hstep : Measurable fun p : ((Fin n → E) × ProbabilityMeasure E) × E =>
        f (prefixStep n (p.1.1, p.2)) p.1.2 :=
      hf.comp (((measurable_prefixStep n).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
        measurable_fst.snd)
    have hg : Measurable (Function.uncurry fun (x : Fin n → E) (m : ProbabilityMeasure E) =>
        ∫⁻ y, f (prefixStep n (x, y)) m ∂(m : Measure E)) :=
      hstep.lintegral_kernel_prod_right' (κ := (evaluation E).comap Prod.snd measurable_snd)
    have h1 (m : ProbabilityMeasure E) :
        ∫⁻ ω, f (samplePrefix (n + 1) ω) m ∂(drawSequence E m) =
          ∫⁻ ω, ∫⁻ y, f (prefixStep n (samplePrefix n ω, y)) m ∂(m : Measure E)
            ∂(drawSequence E m) := by
      have h2 : Measurable fun p : (Fin n → E) × E => f (prefixStep n p) m :=
        hstep.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      have h3 : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
        (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
      have h4 := congrArg (fun μ => ∫⁻ p, f (prefixStep n p) m ∂μ)
        (map_prefix_next (m : Measure E) n)
      rw [lintegral_map h2 h3, lintegral_prod _ h2.aemeasurable, ← map_samplePrefix,
        lintegral_map h2.lintegral_prod_right' (measurable_samplePrefix n)] at h4
      simp only [samplePrefix_succ]
      exact h4
    have h5 (x : Fin n → E) : ∫⁻ m, ∫⁻ y, f (prefixStep n (x, y)) m ∂(m : Measure E)
        ∂(stickLaw (a + n) hn (R.opinion n x)) = ∫⁻ y, ∫⁻ m, f (prefixStep n (x, y)) m
          ∂(stickLaw (a + (n + 1 : ℕ)) (by positivity) (R.opinion (n + 1) (prefixStep n (x, y))))
            ∂(R.opinion n x) := by
      have h6 : Measurable fun y : E => prefixStep n (x, y) :=
        (measurable_prefixStep n).comp measurable_prodMk_left
      have h7 := lintegral_conjugacy hn (R.opinion n x)
        (U := (R.opinion (n + 1)).comap (fun y => prefixStep n (x, y)) h6)
        (scaled_opinion_polyaRule Q₀ ha n x) (f := fun y m => f (prefixStep n (x, y)) m)
        (hstep.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
      rw [h7]
      refine lintegral_congr fun y => ?_
      have h9 : stickLaw (a + n + 1) (by positivity) (R.opinion (n + 1) (prefixStep n (x, y))) =
          stickLaw (a + (n + 1 : ℕ)) (by positivity) (R.opinion (n + 1) (prefixStep n (x, y))) :=
        stickLaw_congr (by push_cast; ring) rfl
      exact congrArg (fun μ => ∫⁻ m, f (prefixStep n (x, y)) m ∂μ) h9
    have h8 : Measurable fun x => ∫⁻ m, f x m ∂(stickLaw (a + (n + 1 : ℕ)) (by positivity)
        (R.opinion (n + 1) x)) :=
      hf.lintegral_kernel_prod_right' (κ := stickKernel (a + (n + 1 : ℕ)) (by positivity)
        (R.opinion (n + 1)))
    simp only [h1]
    rw [ih hg]
    simp only [h5]
    rw [R.workingPrefix_step n, Measure.lintegral_bind (Kernel.aemeasurable _) h8.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [opinionStep, Kernel.map_apply _ (measurable_prefixStep n),
      lintegral_map h8 (measurable_prefixStep n), Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod]
    exact (lintegral_map (h8.comp (measurable_prefixStep n)) measurable_prodMk_left).symm




theorem drawSequence_posterior (n : ℕ) :
    (stickLaw a ha Q₀ ⊗ₘ drawSequence E).map (fun p => (samplePrefix n p.2, p.1)) =
      (polyaRule Q₀ ha).workingLaw.map (samplePrefix n) ⊗ₘ
        stickKernel (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun p : ProbabilityMeasure E × (ℕ → E) => (samplePrefix n p.2, p.1) :=
    ((measurable_samplePrefix n).comp measurable_snd).prodMk measurable_fst
  have h1 : ∫⁻ p, f (samplePrefix n p.2, p.1) ∂(stickLaw a ha Q₀ ⊗ₘ drawSequence E) =
      ∫⁻ m, ∫⁻ ω, f (samplePrefix n ω, m) ∂(drawSequence E m) ∂(stickLaw a ha Q₀) :=
    Measure.lintegral_compProd (f := fun p => f (samplePrefix n p.2, p.1)) (hf.comp hm)
  rw [lintegral_map hf hm, h1, Measure.lintegral_compProd hf]
  exact lintegral_drawSequence Q₀ ha n (f := fun x m => f (x, m)) hf



theorem workingLaw_polyaRule :
    (polyaRule Q₀ ha).workingLaw = drawSequence E ∘ₘ stickLaw a ha Q₀ := by
  refine eq_of_map_samplePrefix fun n => ?_
  have h2 := congrArg (Measure.map Prod.fst) (drawSequence_posterior Q₀ ha n)
  have hm : Measurable fun p : ProbabilityMeasure E × (ℕ → E) => (samplePrefix n p.2, p.1) :=
    ((measurable_samplePrefix n).comp measurable_snd).prodMk measurable_fst
  have h3 : ((polyaRule Q₀ ha).workingLaw.map (samplePrefix n) ⊗ₘ stickKernel (a + n)
      (by positivity) ((polyaRule Q₀ ha).opinion n)).map Prod.fst =
        (polyaRule Q₀ ha).workingLaw.map (samplePrefix n) := Measure.fst_compProd _ _
  rw [Measure.map_map measurable_fst hm, h3] at h2
  rw [← h2, ← Measure.snd_compProd, Measure.snd,
    Measure.map_map (measurable_samplePrefix n) measurable_snd]
  rfl

end HarmonicRule

end CovarianceLoss.GaussianInterval
