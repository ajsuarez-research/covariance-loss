import CovarianceLoss.FixedKernel.RowDirichlet
import CovarianceLoss.FixedKernel.WorkingPath












namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.CellStreams
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

section Restart

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {K : Kernel E E}

 
theorem UsesKernel.scaled_opinion (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (y : E) : ENNReal.ofReal (a + n + 1) • R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (a + n) • R.opinion n x + K y := by
  have h0 : 0 < a + n + 1 := by positivity
  have h1 : (a + n + 1) * (1 - (a + n + 1)⁻¹) = a + n := by field_simp; ring
  rw [R.update, h, smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul h0.le,
    ← ENNReal.ofReal_mul h0.le, h1, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_smul]

variable [IsMarkovKernel K]



noncomputable def UsesKernel.restart (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    HarmonicRule E (a + n) :=
  ofFixedKernel (K := K) (Q₀ := R.opinion n x) (by positivity) (h.comp_opinion n x) (h.comp_row ha)

theorem UsesKernel.usesKernel_restart (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) : UsesKernel (h.restart ha n x) K := usesKernel_ofFixedKernel _ _ _

theorem UsesKernel.restart_opinion (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (k : ℕ) (z : Fin k → E) : (h.restart ha n x).opinion k z = R.future n k (x, z) := by
  have hn : 0 < a + n := by positivity
  change cellOpinion (R.opinion n x) K (a + n) k z = _
  induction k with
  | zero =>
    have h1 : z = Fin.elim0 := Subsingleton.elim _ _
    subst h1
    rw [show R.future n 0 (x, Fin.elim0) = R.opinion n x from R.future_zero n x, cellOpinion_apply,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, add_zero,
      div_self hn.ne', ENNReal.ofReal_one, one_smul]
  | succ k ih =>
    rw [← Fin.snoc_init_self z, cellOpinion_snoc hn, ih]
    refine Eq.trans ?_ ((R.harmonicSteps n).update k (x, Fin.init z) (z (Fin.last k))).symm
    rw [futureSmoothing, Kernel.comap_apply, h]

variable [StandardBorelSpace E] [Nonempty E]

 
theorem UsesKernel.workingLaw_restart (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) : (h.restart ha n x).workingLaw = continuation (R.future n) x := by
  refine eq_continuation fun k => ?_
  have h1 := (h.restart ha n x).workingLaw_predicts k
  have h2 : (h.restart ha n x).opinion k =
      (R.future n k).comap (fun z => (x, z)) measurable_prodMk_left := by
    ext z : 1
    rw [h.restart_opinion ha, Kernel.comap_apply]
  rw [h2] at h1
  exact h1.comp_right

end Restart

section Mixture

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {K : Kernel E E} [IsMarkovKernel K]

 
theorem UsesKernel.lintegral_drawSequence (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    {f : (Fin n → E) → ProbabilityMeasure E → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ m, ∫⁻ ω, f (samplePrefix n ω) m ∂(drawSequence E m)
        ∂(rowStickLaw K a ha (R.opinion 0 Fin.elim0)) =
      ∫⁻ x, ∫⁻ m, f x m ∂(rowStickLaw K (a + n) (by positivity) (R.opinion n x))
        ∂(R.workingLaw.map (samplePrefix n)) := by
  induction n with
  | zero =>
    have h1 (ω : ℕ → E) : samplePrefix 0 ω = Fin.elim0 := Subsingleton.elim _ _
    have h2 : R.workingLaw.map (samplePrefix 0) = Measure.dirac Fin.elim0 := by
      rw [show (samplePrefix 0 : (ℕ → E) → Fin 0 → E) = fun _ => Fin.elim0 from funext h1,
        Measure.map_const, measure_univ, one_smul]
    have h4 : rowStickLaw K (a + (0 : ℕ)) (by positivity) (R.opinion 0 Fin.elim0) =
        rowStickLaw K a ha (R.opinion 0 Fin.elim0) :=
      rowStickLaw_congr K (by rw [Nat.cast_zero, add_zero]) rfl
    have h5 : Measurable fun x => ∫⁻ m, f x m ∂(rowStickLaw K (a + (0 : ℕ)) (by positivity)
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
        ∂(rowStickLaw K (a + n) hn (R.opinion n x)) = ∫⁻ y, ∫⁻ m, f (prefixStep n (x, y)) m
          ∂(rowStickLaw K (a + (n + 1 : ℕ)) (by positivity)
            (R.opinion (n + 1) (prefixStep n (x, y)))) ∂(R.opinion n x) := by
      have h6 : Measurable fun y : E => prefixStep n (x, y) :=
        (measurable_prefixStep n).comp measurable_prodMk_left
      have h7 := lintegral_row_conjugacy hn (R.opinion n x) (h.comp_opinion n x) (h.comp_row ha)
        (U := (R.opinion (n + 1)).comap (fun y => prefixStep n (x, y)) h6)
        (h.scaled_opinion ha n x) (f := fun y m => f (prefixStep n (x, y)) m)
        (hstep.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
      rw [h7]
      refine lintegral_congr fun y => ?_
      have h9 : rowStickLaw K (a + n + 1) (by positivity)
          (R.opinion (n + 1) (prefixStep n (x, y))) =
            rowStickLaw K (a + (n + 1 : ℕ)) (by positivity)
              (R.opinion (n + 1) (prefixStep n (x, y))) :=
        rowStickLaw_congr K (by push_cast; ring) rfl
      exact congrArg (fun μ => ∫⁻ m, f (prefixStep n (x, y)) m ∂μ) h9
    have h8 : Measurable fun x => ∫⁻ m, f x m ∂(rowStickLaw K (a + (n + 1 : ℕ)) (by positivity)
        (R.opinion (n + 1) x)) := by
      have h9 : Measurable fun x => ∫⁻ m, f x m ∂(rowStickKernel K (a + (n + 1 : ℕ))
          (by positivity) (R.opinion (n + 1)) x) :=
        hf.lintegral_kernel_prod_right' (κ := rowStickKernel K (a + (n + 1 : ℕ)) (by positivity)
          (R.opinion (n + 1)))
      simpa only [rowStickKernel_apply] using h9
    simp only [h1]
    rw [ih hg]
    simp only [h5]
    rw [R.workingPrefix_step n, Measure.lintegral_bind (Kernel.aemeasurable _) h8.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [opinionStep, Kernel.map_apply _ (measurable_prefixStep n),
      lintegral_map h8 (measurable_prefixStep n), Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod]
    exact (lintegral_map (h8.comp (measurable_prefixStep n)) measurable_prodMk_left).symm



theorem UsesKernel.workingLaw_eq_mixture (h : UsesKernel R K) (ha : 0 < a) :
    R.workingLaw = drawSequence E ∘ₘ rowStickLaw K a ha (R.opinion 0 Fin.elim0) := by
  refine eq_of_map_samplePrefix fun n => ?_
  ext A hA
  have h1 := h.lintegral_drawSequence ha n (f := fun x _ => A.indicator 1 x)
    ((measurable_one.indicator hA).comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [lintegral_indicator_one hA] at h1
  have hm := measurable_samplePrefix (E := E) n
  rw [← h1, Measure.map_apply hm hA, Measure.bind_apply (hm hA) (Kernel.aemeasurable _)]
  refine lintegral_congr fun m => ?_
  rw [← lintegral_indicator_one (hm hA)]
  rfl



theorem UsesKernel.continuation_eq_mixture (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) : continuation (R.future n) x =
      drawSequence E ∘ₘ rowStickLaw K (a + n) (by positivity) (R.opinion n x) := by
  have hn : 0 < a + n := by positivity
  rw [← h.workingLaw_restart ha n x, (h.usesKernel_restart ha n x).workingLaw_eq_mixture hn]
  refine congrArg (fun μ => drawSequence E ∘ₘ μ) (rowStickLaw_congr K rfl ?_)
  rw [h.restart_opinion ha]
  exact R.future_zero n x



theorem UsesKernel.map_reindex_continuation (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    (continuation (R.future n) x).map (fun y i => y (σ i)) = continuation (R.future n) x := by
  have hm : Measurable fun (y : ℕ → E) (i : ℕ) => y (σ i) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have h1 : (drawSequence E).map (fun y i => y (σ i)) = drawSequence E := by
    ext m : 1
    rw [Kernel.map_apply _ hm, drawSequence_apply]
    have h2 : iIndepFun (fun (i : ℕ) (y : ℕ → E) => y i)
        (Measure.infinitePi fun _ : ℕ => (m : Measure E)) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => (m : Measure E)) (X := fun _ => id)
        fun _ => measurable_id
    have h3 := (h2.precomp hσ).map_fun_eq_infinitePi_map fun i => measurable_pi_apply (σ i)
    refine h3.trans (congrArg _ (funext fun i => ?_))
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (m : Measure E)) (σ i)).map_eq
  rw [h.continuation_eq_mixture ha, Measure.map_comp _ _ hm, h1]

 
theorem UsesKernel.map_reindex_workingLaw (h : UsesKernel R K) (ha : 0 < a) {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) : R.workingLaw.map (fun ω i => ω (σ i)) = R.workingLaw := by
  rw [workingLaw_eq_continuation]
  exact h.map_reindex_continuation ha 0 Fin.elim0 hσ

section Terminal

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem UsesKernel.occupationPosterior_eq (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) : R.occupationPosterior n x =
      rowStickLaw K (a + n) (by positivity) (R.opinion n x) := by
  have hm : Measurable (R.occupation ∘ joinedPath x) :=
    R.measurable_occupation.comp ((measurable_joinedPath n).comp measurable_prodMk_left)
  have h1 : (drawSequence E).map (R.occupation ∘ joinedPath x) = Kernel.id := by
    ext m : 1
    have h2 : R.occupation ∘ joinedPath x =ᵐ[drawSequence E m] fun _ => m :=
      ae_occupation_joinedPath R x m
    rw [Kernel.map_apply _ hm, Measure.map_congr h2, Measure.map_const, measure_univ, one_smul,
      Kernel.id_apply]
  rw [occupationPosterior_apply, h.continuation_eq_mixture ha, Measure.map_comp _ _ hm, h1,
    Measure.id_comp]




theorem UsesKernel.map_occupation_future (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) :
    (continuation (R.future n) x).map (fun y => (R.occupation (joinedPath x y), y)) =
      rowStickLaw K (a + n) (by positivity) (R.opinion n x) ⊗ₘ drawSequence E := by
  have hm : Measurable fun y : ℕ → E => (R.occupation (joinedPath x y), y) :=
    (R.measurable_occupation.comp ((measurable_joinedPath n).comp
      measurable_prodMk_left)).prodMk measurable_id
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have h1 : Measurable fun y : ℕ → E => g (R.occupation (joinedPath x y), y) := hg.comp hm
  rw [lintegral_map hg hm, h.continuation_eq_mixture ha,
    Measure.lintegral_bind (Kernel.aemeasurable _) h1.aemeasurable,
    Measure.lintegral_compProd hg]
  refine lintegral_congr fun m => lintegral_congr_ae ?_
  filter_upwards [ae_occupation_joinedPath R x m] with y hy
  rw [hy]



theorem UsesKernel.hasCondDistrib_drawSequence (h : UsesKernel R K) (ha : 0 < a) :
    HasCondDistrib id R.occupation (drawSequence E) R.workingLaw := by
  have h1 := h.map_occupation_future ha 0 Fin.elim0
  simp only [joinedPath_elim0] at h1
  have hm : Measurable fun y : ℕ → E => (R.occupation y, y) :=
    R.measurable_occupation.prodMk measurable_id
  refine ⟨hm.aemeasurable, ?_⟩
  rw [workingLaw_eq_continuation]
  have h2 := congrArg (Measure.map Prod.fst) h1
  rw [Measure.map_map measurable_fst hm] at h2
  have h3 : (rowStickLaw K (a + (0 : ℕ)) (by positivity) (R.opinion 0 Fin.elim0) ⊗ₘ
      drawSequence E).map Prod.fst =
        rowStickLaw K (a + (0 : ℕ)) (by positivity) (R.opinion 0 Fin.elim0) :=
    Measure.fst_compProd _ _
  rw [h3] at h2
  refine h1.trans ?_
  rw [← h2]
  rfl

end Terminal

end Mixture

end CovarianceLoss.FixedKernel
