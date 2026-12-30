import CovarianceLoss.FixedKernel.IndependentDraws




















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

section Law

variable {E : Type u} [MeasurableSpace E] {P P' : Measure (ℕ → E)} [IsProbabilityMeasure P]
  [IsProbabilityMeasure P'] {Q : ∀ n, Kernel (Fin n → E) E}

 
theorem eq_of_predictions [∀ n, IsMarkovKernel (Q n)]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (h' : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P') : P = P' := by
  refine eq_of_map_samplePrefix fun n => ?_
  induction n with
  | zero =>
    have h0 : (samplePrefix 0 : (ℕ → E) → Fin 0 → E) = fun _ => Fin.elim0 :=
      funext fun _ => Subsingleton.elim _ _
    rw [h0, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ n ih =>
    have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
      (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
    have hf : (samplePrefix (n + 1) : (ℕ → E) → _) =
        prefixStep n ∘ fun ω => (samplePrefix n ω, ω n) := funext (samplePrefix_succ n)
    rw [hf, ← Measure.map_map (measurable_prefixStep n) hm,
      ← Measure.map_map (measurable_prefixStep n) hm, (h n).map_eq, (h' n).map_eq, ih]

omit [IsProbabilityMeasure P] in
 
theorem lintegral_next {n : ℕ} [IsSFiniteKernel (Q n)] [SFinite P]
    (h : HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    {f : (Fin n → E) → E → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (samplePrefix n ω) (ω n) ∂P =
      ∫⁻ ω, ∫⁻ y, f (samplePrefix n ω) y ∂(Q n (samplePrefix n ω)) ∂P := by
  have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
  have h1 : ∫⁻ ω, f (samplePrefix n ω) (ω n) ∂P =
      ∫⁻ p, Function.uncurry f p ∂(P.map fun ω => (samplePrefix n ω, ω n)) :=
    (lintegral_map hf hm).symm
  rw [h1, h.map_eq, Measure.lintegral_compProd hf]
  exact lintegral_map hf.lintegral_kernel_prod_right (measurable_samplePrefix n)



def IsCid (P : Measure (ℕ → E)) : Prop :=
  ∀ n k, n ≤ k → P.map (fun ω => (samplePrefix n ω, ω k)) = P.map fun ω => (samplePrefix n ω, ω n)

omit [IsProbabilityMeasure P] in
 
theorem isCid_of_swap (h : ∀ i j : ℕ, P.map (fun ω k => ω (Equiv.swap i j k)) = P) : IsCid P := by
  intro n k hnk
  have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω n) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
  have hs : Measurable fun (ω : ℕ → E) (i : ℕ) => ω (Equiv.swap n k i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h1 : (fun ω : ℕ → E => (samplePrefix n ω, ω k)) =
      (fun ω => (samplePrefix n ω, ω n)) ∘ fun ω i => ω (Equiv.swap n k i) := by
    funext ω
    refine Prod.ext (funext fun i => ?_) ?_
    · change ω i = ω (Equiv.swap n k i)
      rw [Equiv.swap_apply_of_ne_of_ne i.isLt.ne (i.isLt.trans_le hnk).ne]
    · change ω k = ω (Equiv.swap n k n)
      rw [Equiv.swap_apply_left]
  rw [h1, ← Measure.map_map hm hs, h n k]

end Law

section Urn

variable {E : Type u} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {P : Measure (ℕ → E)} [IsProbabilityMeasure P]



def IsUrnLaw (q : Measure E) (K : Kernel E E) (a : ℝ) (P : Measure (ℕ → E)) : Prop :=
  ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (cellOpinion q K a n) P

 
theorem exists_isUrnLaw (ha : 0 < a) :
    ∃ P : Measure (ℕ → E), IsProbabilityMeasure P ∧ IsUrnLaw q K a P := by
  have hQ := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha
  let F : (k : ℕ) → Kernel (History PUnit.{u + 1} E k) E := fun k =>
    (cellOpinion q K a k).comap Prod.snd measurable_snd
  have hF (k : ℕ) : IsMarkovKernel (F k) := by unfold F; infer_instance
  exact ⟨continuation F PUnit.unit, inferInstance, fun n =>
    (continuation_draw F PUnit.unit n).comp_right⟩

variable [StandardBorelSpace E]



theorem IsUrnLaw.ae_comp_opinion (h : IsUrnLaw q K a P) (ha : 0 < a) (hc : IsCid P) (n : ℕ) :
    ∀ᵐ ω ∂P, K ∘ₘ cellOpinion q K a n (samplePrefix n ω) =
      cellOpinion q K a n (samplePrefix n ω) := by
  have hQ := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha
  have hn : (0 : ℝ) < a + n + 1 := by positivity
  have hpre := measurable_samplePrefix (E := E) n
  have hstep (A : Set E) (hA : MeasurableSet A) :
      ∀ᵐ ω ∂P, (K ∘ₘ cellOpinion q K a n (samplePrefix n ω)) A =
        cellOpinion q K a n (samplePrefix n ω) A := by
    have hA1 : Measurable fun z : Fin n → E => cellOpinion q K a n z A :=
      (cellOpinion q K a n).measurable_coe hA
    have hA2 : Measurable fun z : Fin n → E => (K ∘ₘ cellOpinion q K a n z) A :=
      (K ∘ₖ cellOpinion q K a n).measurable_coe hA
    have hA3 : Measurable fun y : E => K y A := K.measurable_coe hA
    have hA4 (c : ℝ≥0∞) : Measurable fun y : E => c + ENNReal.ofReal (a + n + 1)⁻¹ * K y A :=
      measurable_const.add (hA3.const_mul _)
    have hA5 : Measurable fun z : Fin n → E =>
        ENNReal.ofReal (1 - (a + n + 1)⁻¹) * cellOpinion q K a n z A +
          ENNReal.ofReal (a + n + 1)⁻¹ * (K ∘ₘ cellOpinion q K a n z) A :=
      (hA1.const_mul _).add (hA2.const_mul _)
    have h1 (S : Set (Fin n → E)) (hS : MeasurableSet S) :
        ∫⁻ z in S, cellOpinion q K a n z A ∂(P.map (samplePrefix n)) =
          ∫⁻ z in S, (ENNReal.ofReal (1 - (a + n + 1)⁻¹) * cellOpinion q K a n z A +
            ENNReal.ofReal (a + n + 1)⁻¹ * (K ∘ₘ cellOpinion q K a n z) A)
              ∂(P.map (samplePrefix n)) := by
      have hSA : MeasurableSet (S ×ˢ A) := hS.prod hA
      have e1 : P.map (fun ω => (samplePrefix n ω, ω n)) (S ×ˢ A) =
          ∫⁻ z in S, cellOpinion q K a n z A ∂(P.map (samplePrefix n)) := by
        rw [(h n).map_eq, Measure.compProd_apply_prod hS hA]
      have e2 : P.map (fun ω => (samplePrefix n ω, ω (n + 1))) (S ×ˢ A) =
          ∫⁻ z in S, (ENNReal.ofReal (1 - (a + n + 1)⁻¹) * cellOpinion q K a n z A +
            ENNReal.ofReal (a + n + 1)⁻¹ * (K ∘ₘ cellOpinion q K a n z) A)
              ∂(P.map (samplePrefix n)) := by
        have hm : Measurable fun ω : ℕ → E => (samplePrefix n ω, ω (n + 1)) :=
          hpre.prodMk (measurable_pi_apply (n + 1))
        have f1 : P.map (fun ω => (samplePrefix n ω, ω (n + 1))) (S ×ˢ A) =
            ∫⁻ ω, S.indicator 1 (fun i : Fin n => samplePrefix (n + 1) ω i.castSucc) *
              A.indicator 1 (ω (n + 1)) ∂P := by
          rw [← lintegral_indicator_one hSA, lintegral_map (measurable_one.indicator hSA) hm]
          refine lintegral_congr fun ω => ?_
          have g1 : (fun i : Fin n => samplePrefix (n + 1) ω i.castSucc) = samplePrefix n ω := rfl
          rw [g1]
          by_cases g2 : samplePrefix n ω ∈ S <;> by_cases g3 : ω (n + 1) ∈ A <;>
            simp [g2, g3]
        have hS1 : Measurable fun z : Fin n → E => S.indicator (1 : (Fin n → E) → ℝ≥0∞) z :=
          measurable_one.indicator hS
        have hcs : Measurable fun (z : Fin (n + 1) → E) (i : Fin n) => z i.castSucc :=
          Measurable.of_eval fun i => measurable_pi_apply _
        have f2 := lintegral_next (h (n + 1))
          (f := fun z y => S.indicator 1 (fun i : Fin n => z i.castSucc) * A.indicator 1 y)
          ((hS1.comp (hcs.comp measurable_fst)).mul ((measurable_one.indicator hA).comp
            measurable_snd))
        have f3 (ω : ℕ → E) : ∫⁻ y, S.indicator 1
            (fun i : Fin n => samplePrefix (n + 1) ω i.castSucc) * A.indicator 1 y
              ∂(cellOpinion q K a (n + 1) (samplePrefix (n + 1) ω)) =
            S.indicator 1 (samplePrefix n ω) *
              (ENNReal.ofReal (1 - (a + n + 1)⁻¹) * cellOpinion q K a n (samplePrefix n ω) A +
                ENNReal.ofReal (a + n + 1)⁻¹ * K (ω n) A) := by
          have g1 : (fun i : Fin n => samplePrefix (n + 1) ω i.castSucc) = samplePrefix n ω := rfl
          rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA, g1,
            samplePrefix_succ, cellOpinion_snoc ha]
          rfl
        have f4 := lintegral_next (h n)
          (f := fun z y => S.indicator 1 z * (ENNReal.ofReal (1 - (a + n + 1)⁻¹) *
            cellOpinion q K a n z A + ENNReal.ofReal (a + n + 1)⁻¹ * K y A))
          ((hS1.comp measurable_fst).mul (((hA1.comp measurable_fst).const_mul _).add
            ((hA3.comp measurable_snd).const_mul _)))
        rw [f1, f2]
        simp_rw [f3]
        rw [f4, ← lintegral_indicator hS, lintegral_map _ hpre]
        · refine lintegral_congr fun ω => ?_
          have g2 : ∫⁻ y, (ENNReal.ofReal (1 - (a + n + 1)⁻¹) *
              cellOpinion q K a n (samplePrefix n ω) A + ENNReal.ofReal (a + n + 1)⁻¹ * K y A)
                ∂(cellOpinion q K a n (samplePrefix n ω)) =
              ENNReal.ofReal (1 - (a + n + 1)⁻¹) * cellOpinion q K a n (samplePrefix n ω) A +
                ENNReal.ofReal (a + n + 1)⁻¹ * (K ∘ₘ cellOpinion q K a n (samplePrefix n ω)) A := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ hA3, Measure.bind_apply hA K.aemeasurable]
          rw [lintegral_const_mul _ (hA4 _), g2]
          by_cases g3 : samplePrefix n ω ∈ S <;> simp [g3]
        · exact hA5.indicator hS
      rw [← e1, ← e2, hc n (n + 1) n.le_succ]
    have h2 := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P.map (samplePrefix n)) hA1
      hA5 fun S hS _ => h1 S hS
    filter_upwards [ae_of_ae_map hpre.aemeasurable h2] with ω hω
    have hg : (0 : ℝ) < (a + n + 1)⁻¹ := by positivity
    have hg1 : (0 : ℝ) ≤ 1 - (a + n + 1)⁻¹ := by
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have h3 := congrArg ENNReal.toReal hω
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hg.le, ENNReal.toReal_ofReal hg1] at h3
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have h4 : (a + n + 1)⁻¹ * ((K ∘ₘ cellOpinion q K a n (samplePrefix n ω)) A).toReal =
        (a + n + 1)⁻¹ * (cellOpinion q K a n (samplePrefix n ω) A).toReal := by linarith
    exact mul_left_cancel₀ hg.ne' h4
  have he := measurableEmbedding_embeddingReal E
  filter_upwards [ae_all_iff.2 fun r : ℚ => hstep (embeddingReal E ⁻¹' Set.Iic (r : ℝ))
    (he.measurable measurableSet_Iic)] with ω hω
  exact eq_of_forall_rat hω

omit [IsProbabilityMeasure q] [IsMarkovKernel K] [StandardBorelSpace E] in
 
theorem cellOpinion_zero (ha : 0 < a) (z : Fin 0 → E) : cellOpinion q K a 0 z = q := by
  rw [cellOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, add_zero,
    div_self ha.ne', ENNReal.ofReal_one, one_smul]

omit [IsMarkovKernel K] [StandardBorelSpace E] in
 
theorem IsUrnLaw.map_zero (h : IsUrnLaw q K a P) (ha : 0 < a) :
    P.map (fun ω => ω 0) = q := by
  have h0 := (h 0).map_eq
  have hs : (samplePrefix 0 : (ℕ → E) → Fin 0 → E) = fun _ => Fin.elim0 :=
    funext fun _ => Subsingleton.elim _ _
  have h1 : cellOpinion q K a 0 = Kernel.const (Fin 0 → E) q := by
    ext z : 1
    rw [cellOpinion_zero ha, Kernel.const_apply]
  have h2 := congrArg (Measure.map Prod.snd) h0
  rw [Measure.map_map measurable_snd ((measurable_samplePrefix 0).prodMk (measurable_pi_apply 0)),
    h1, hs, Measure.map_const, measure_univ, one_smul, Measure.compProd_const] at h2
  refine h2.trans ?_
  rw [Measure.map_snd_prod, measure_univ, one_smul]

 
theorem measurableSet_comp_row [Nonempty E] : MeasurableSet {x : E | K ∘ₘ K x = K x} := by
  have := probabilityMeasure_standardBorel E
  have h : {x : E | K ∘ₘ K x = K x} = {x | row (K ∘ₖ K) x = row K x} := by
    ext x
    refine ⟨fun hx => Subtype.ext ?_, fun hx => ?_⟩
    · change (K ∘ₖ K) x = K x
      rw [Kernel.comp_apply]
      exact hx
    · have h1 := congrArg (fun m : ProbabilityMeasure E => (m : Measure E)) hx
      change (K ∘ₖ K) x = K x at h1
      rwa [Kernel.comp_apply] at h1
  rw [h]
  exact measurableSet_eq_fun measurable_row measurable_row



theorem IsUrnLaw.comp_row_of_ae (h : IsUrnLaw q K a P) (ha : 0 < a)
    (hi : ∀ n, ∀ᵐ ω ∂P, K ∘ₘ cellOpinion q K a n (samplePrefix n ω) =
      cellOpinion q K a n (samplePrefix n ω)) :
    K ∘ₘ q = q ∧ ∀ᵐ x ∂q, K ∘ₘ K x = K x := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure q
  have h0 : K ∘ₘ q = q := by
    obtain ⟨ω, hω⟩ := (hi 0).exists
    rwa [cellOpinion_zero ha] at hω
  refine ⟨h0, ?_⟩
  have h1 : ∀ᵐ ω ∂P, K ∘ₘ K (ω 0) = K (ω 0) := by
    filter_upwards [hi 1] with ω hω
    have hz : samplePrefix 1 ω = Fin.snoc (α := fun _ => E) (samplePrefix 0 ω) (ω 0) :=
      samplePrefix_succ 0 ω
    rw [hz, cellOpinion_snoc ha, cellOpinion_zero ha, Measure.comp_add, Measure.comp_smul,
      Measure.comp_smul, h0] at hω
    have hc : (0 : ℝ) < (a + (0 : ℕ) + 1)⁻¹ := by positivity
    ext s hs
    have h2 := congrArg (fun μ : Measure E => μ s) hω
    simp only [add_apply, smul_apply, smul_eq_mul] at h2
    have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))).1 h2
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h3
  rw [← h.map_zero ha]
  exact (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_comp_row).2 h1




theorem exists_kernel_comp_row (hq : K ∘ₘ q = q) (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) :
    ∃ K' : Kernel E E, IsMarkovKernel K' ∧ (∀ᵐ x ∂q, K' x = K x) ∧ K' ∘ₘ q = q ∧
      ∀ x, K' ∘ₘ K' x = K' x := by
  classical
  have : Nonempty E := nonempty_of_isProbabilityMeasure q
  let N : Set E := {x | K ∘ₘ K x = K x}ᶜ
  have hN : MeasurableSet N := measurableSet_comp_row.compl
  have hqN : q N = 0 := by
    have h1 := ae_iff.1 hK
    exact h1
  let G : Set E := {x | K ∘ₘ K x = K x} ∩ {x | K x N = 0}
  have hG : MeasurableSet G :=
    measurableSet_comp_row.inter ((K.measurable_coe hN) (measurableSet_singleton 0))
  have hqG : ∀ᵐ x ∂q, x ∈ G := by
    have h1 : ∀ᵐ x ∂q, K x N = 0 := by
      have h2 : ∫⁻ x, K x N ∂q = 0 := by rw [← Measure.bind_apply hN K.aemeasurable, hq, hqN]
      exact (lintegral_eq_zero_iff (K.measurable_coe hN)).1 h2
    filter_upwards [hK, h1] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hrow {x : E} (hx : x ∈ G) : ∀ᵐ y ∂(K x), y ∈ G := by
    have h1 : ∀ᵐ y ∂(K x), K y N = 0 := by
      have h2 : ∫⁻ y, K y N ∂(K x) = 0 := by
        rw [← Measure.bind_apply hN K.aemeasurable, hx.1, hx.2]
      exact (lintegral_eq_zero_iff (K.measurable_coe hN)).1 h2
    have h3 : ∀ᵐ y ∂(K x), y ∉ N := measure_eq_zero_iff_ae_notMem.1 hx.2
    filter_upwards [h1, h3] with y hy1 hy2
    exact ⟨not_not.1 hy2, hy1⟩
  let K' : Kernel E E := Kernel.piecewise hG K (Kernel.const E q)
  have hin {x : E} (hx : x ∈ G) : K' x = K x := by
    rw [Kernel.piecewise_apply, ite_eq_left hx]
  have hout {x : E} (hx : x ∉ G) : K' x = q := by
    rw [Kernel.piecewise_apply, ite_eq_right hx, Kernel.const_apply]
  have h1 : ∀ᵐ x ∂q, K' x = K x := hqG.mono fun x hx => hin hx
  have h2 : K' ∘ₘ q = q := (Measure.comp_congr h1).trans hq
  refine ⟨K', inferInstance, h1, h2, fun x => ?_⟩
  by_cases hx : x ∈ G
  · rw [hin hx]
    exact (Measure.comp_congr ((hrow hx).mono fun y hy => hin hy)).trans hx.1
  · rw [hout hx, h2]



theorem IsUrnLaw.map_reindex (h : IsUrnLaw q K a P) (ha : 0 < a) (hq : K ∘ₘ q = q)
    (hK : ∀ᵐ x ∂q, K ∘ₘ K x = K x) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    P.map (fun ω i => ω (σ i)) = P := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure q
  obtain ⟨K', hM, hKK, hq', hK'⟩ := exists_kernel_comp_row hq hK
  let R := ofFixedKernel ha hq' hK'
  have hR : UsesKernel R K' := usesKernel_ofFixedKernel ha hq' hK'
  have hQ := isMarkovKernel_cellOpinion (Q₀ := q) (K := K) ha
  have hQ' := isMarkovKernel_cellOpinion (Q₀ := q) (K := K') ha
  have h1 : IsUrnLaw q K' a R.workingLaw := fun n => R.workingLaw_predicts n
  have hlaw (i : ℕ) : R.workingLaw.map (fun ω => ω i) = q := by
    have hs : Measurable fun (ω : ℕ → E) (k : ℕ) => ω (Equiv.swap 0 i k) :=
      Measurable.of_eval fun k => measurable_pi_apply _
    have e1 := hR.map_reindex_workingLaw ha (Equiv.swap 0 i).injective
    have e2 : (fun ω : ℕ → E => ω i) =
        (fun ω => ω 0) ∘ fun ω k => ω (Equiv.swap 0 i k) := by
      funext ω
      change ω i = ω (Equiv.swap 0 i 0)
      rw [Equiv.swap_apply_left]
    rw [e2, ← Measure.map_map (measurable_pi_apply 0) hs, e1, h1.map_zero ha]
  have h2 : IsUrnLaw q K a R.workingLaw := by
    intro n
    refine ⟨(h1 n).aemeasurable, ?_⟩
    rw [(h1 n).map_eq]
    refine Measure.compProd_congr ?_
    have h3 (i : Fin n) : ∀ᵐ z ∂(R.workingLaw.map (samplePrefix n)), K' (z i) = K (z i) := by
      have hi : Measurable fun z : Fin n → E => z i := measurable_pi_apply i
      refine ae_of_ae_map (f := fun z : Fin n → E => z i) (p := fun x => K' x = K x)
        hi.aemeasurable ?_
      rw [Measure.map_map hi (measurable_samplePrefix n),
        show (fun z : Fin n → E => z i) ∘ samplePrefix n = fun ω : ℕ → E => ω i from rfl, hlaw i]
      exact hKK
    filter_upwards [ae_all_iff.2 h3] with z hz
    rw [cellOpinion_apply, cellOpinion_apply]
    simp only [hz]
  rw [eq_of_predictions h h2]
  exact hR.map_reindex_workingLaw ha hσ




theorem IsUrnLaw.tfae (h : IsUrnLaw q K a P) (ha : 0 < a) :
    List.TFAE [IsCid P,
      ∀ n, ∀ᵐ ω ∂P, K ∘ₘ cellOpinion q K a n (samplePrefix n ω) =
        cellOpinion q K a n (samplePrefix n ω),
      K ∘ₘ q = q ∧ ∀ᵐ x ∂q, K ∘ₘ K x = K x,
      ∀ σ : ℕ → ℕ, Function.Injective σ → P.map (fun ω i => ω (σ i)) = P,
      ∀ i j : ℕ, P.map (fun ω k => ω (Equiv.swap i j k)) = P] := by
  tfae_have 1 → 2 := fun hc n => h.ae_comp_opinion ha hc n
  tfae_have 2 → 3 := fun hi => h.comp_row_of_ae ha hi
  tfae_have 3 → 4 := fun hk σ hσ => h.map_reindex ha hk.1 hk.2 hσ
  tfae_have 4 → 5 := fun he i j => he _ (Equiv.swap i j).injective
  tfae_have 5 → 1 := fun hs => isCid_of_swap hs
  tfae_finish

end Urn

end CovarianceLoss.FixedKernel
