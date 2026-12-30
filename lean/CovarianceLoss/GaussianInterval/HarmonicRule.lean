import CovarianceLoss.GaussianInterval.HarmonicContinuation










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

section ContinuationKernel

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  (q : (k : ℕ) → Kernel (History H E k) E)

 
noncomputable def trivialStep (k : ℕ) : Kernel (History H E k) (Unit × E × Unit) :=
  (q k).map fun x => ((), x, ())

theorem trivialStep_apply (k : ℕ) (z : History H E k) :
    trivialStep q k z = (q k z).map fun x => ((), x, ()) :=
  Kernel.map_apply _ (by fun_prop) _

theorem measurable_pathTerminal {f : E → ℝ} (hf : Measurable f) :
    Measurable fun p : H × (ℕ → E) => pathTerminal q f p.1 p.2 := by
  refine Measurable.limsup fun k => ?_
  have h1 : Measurable fun p : H × (ℕ → E) => withStart p.1 k p.2 :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (i : ℕ)).comp measurable_snd)
  exact (hf.stronglyMeasurable.integral_kernel (κ := q k)).measurable.comp h1

theorem measurable_pathTerminal_right {f : E → ℝ} (hf : Measurable f) (h : H) :
    Measurable (pathTerminal q f h) := by
  have h1 := (measurable_pathTerminal q hf).comp (measurable_prodMk_left (x := h))
  simpa only [Function.comp_def] using h1

variable [∀ k, IsMarkovKernel (q k)]

instance trivialStep_markov (k : ℕ) : IsMarkovKernel (trivialStep q k) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem trivialStep_fst (k : ℕ) :
    (trivialStep q k).fst = Kernel.const (History H E k) (Measure.dirac ()) := by
  ext1 z
  rw [Kernel.fst_apply, trivialStep_apply, Measure.map_map measurable_fst (by fun_prop),
    Kernel.const_apply]
  change (q k z).map (fun _ => ()) = _
  rw [Measure.map_const, measure_univ, one_smul]

theorem trivialStep_snd (k : ℕ) :
    (trivialStep q k).snd = q k ⊗ₖ
      (Kernel.const (History H E (k + 1)) (Measure.dirac ())).comap append measurable_append := by
  ext z s hs
  have hm : Measurable fun x : E => (x, ()) := by fun_prop
  rw [Kernel.snd_apply, trivialStep_apply, Measure.map_map measurable_snd (by fun_prop),
    Kernel.compProd_apply hs]
  change (q k z).map (fun x => (x, ())) s = _
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
  refine lintegral_congr fun x => ?_
  rw [Kernel.comap_apply, Kernel.const_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  rfl

variable [StandardBorelSpace E] [Nonempty E]

 
noncomputable def continuationKernel : Kernel H (ℕ → E) :=
  (pathLaw (trivialStep q) (Kernel.const _ (Measure.dirac ()))).map observations

 
theorem continuationKernel_apply (h : H) : continuationKernel q h = continuation q h := by
  rw [continuationKernel, Kernel.map_apply _ measurable_observations]
  exact continuation_marginal (ν := fun k => Kernel.const (History H E k) (Measure.dirac ()))
    (trivialStep_fst q) (trivialStep_snd q) h

instance continuationKernel_markov : IsMarkovKernel (continuationKernel q) :=
  ⟨fun h => by rw [continuationKernel_apply]; infer_instance⟩

end ContinuationKernel





structure HarmonicRule (E : Type u) [MeasurableSpace E] (a : ℝ) where
   
  opinion : ∀ n, Kernel (Fin n → E) E
   
  smoothing : ∀ n, Kernel ((Fin n → E) × E) E
  markov_opinion : ∀ n, IsMarkovKernel (opinion n)
  markov_smoothing : ∀ n, IsMarkovKernel (smoothing n)
  invariant : ∀ n x, (smoothing n).sectR x ∘ₘ opinion n x = opinion n x
  update : ∀ n (x : Fin n → E) (y : E), opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
    ENNReal.ofReal (1 - (a + n + 1)⁻¹) • opinion n x +
      ENNReal.ofReal (a + n + 1)⁻¹ • smoothing n (x, y)

attribute [instance] HarmonicRule.markov_opinion HarmonicRule.markov_smoothing

section Append

variable {E : Type u} [MeasurableSpace E]

theorem measurable_fin_append (n k : ℕ) :
    Measurable fun z : (Fin n → E) × (Fin k → E) => Fin.append z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_snd

end Append

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
noncomputable def future (n k : ℕ) : Kernel (History (Fin n → E) E k) E :=
  (R.opinion (n + k)).comap (fun z => Fin.append z.1 z.2) (measurable_fin_append n k)

 
noncomputable def futureSmoothing (n k : ℕ) : Kernel (History (Fin n → E) E k × E) E :=
  (R.smoothing (n + k)).comap (fun p => (Fin.append p.1.1 p.1.2, p.2))
    (((measurable_fin_append n k).comp measurable_fst).prodMk measurable_snd)

instance future_markov (n k : ℕ) : IsMarkovKernel (R.future n k) := by
  unfold future
  infer_instance

instance futureSmoothing_markov (n k : ℕ) : IsMarkovKernel (R.futureSmoothing n k) := by
  unfold futureSmoothing
  infer_instance

 
theorem harmonicSteps (n : ℕ) : HarmonicSteps (R.future n) (R.futureSmoothing n) (a + n) where
  invariant k z := R.invariant (n + k) (Fin.append z.1 z.2)
  update k z x := by
    have h := R.update (n + k) (Fin.append z.1 z.2) x
    rw [← Fin.append_snoc, Nat.cast_add, ← add_assoc] at h
    exact h

theorem future_zero (n : ℕ) (x : Fin n → E) : R.future n 0 (start x) = R.opinion n x := by
  change R.opinion n (Fin.append x Fin.elim0) = _
  rw [Fin.append_elim0]
  rfl




noncomputable def futureLoss (f : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  pathLoss (continuation (R.future n) x) (pathStepLoss (R.future n) (R.futureSmoothing n) f x)
    (a + n) n

variable [StandardBorelSpace E] [Nonempty E] {f : E → ℝ} {B : ℝ}



noncomputable def terminalLaw (f : E → ℝ) (n : ℕ) : Kernel (Fin n → E) ℝ :=
  (Kernel.id ×ₖ continuationKernel (R.future n)).map fun p => pathTerminal (R.future n) f p.1 p.2

theorem terminalLaw_apply (hf : Measurable f) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw f n x = (continuation (R.future n) x).map (pathTerminal (R.future n) f x) := by
  have hm := measurable_pathTerminal (R.future n) hf
  rw [terminalLaw, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    continuationKernel_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

theorem isMarkovKernel_terminalLaw (hf : Measurable f) (n : ℕ) :
    IsMarkovKernel (R.terminalLaw f n) :=
  Kernel.IsMarkovKernel.map _ (measurable_pathTerminal (R.future n) hf)



theorem terminalBounds (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    TerminalBounds (R.terminalLaw f n x) (a + n) B Var[f; R.opinion n x] (R.futureLoss f n x)
      n := by
  have h1 := (R.harmonicSteps n).terminalBounds (by positivity) hf hB x (n := n) (by linarith)
  rwa [← R.terminalLaw_apply hf, R.future_zero] at h1

 
theorem integral_terminalLaw (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) : ∫ z, z ∂(R.terminalLaw f n x) = ∫ y, f y ∂(R.opinion n x) := by
  rw [R.terminalLaw_apply hf,
    integral_map (measurable_pathTerminal_right _ hf x).aemeasurable (by fun_prop),
    (R.harmonicSteps n).integral_pathTerminal (by positivity) hf hB x, R.future_zero]

end HarmonicRule

end CovarianceLoss.GaussianInterval
