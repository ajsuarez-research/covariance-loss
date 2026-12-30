import CovarianceLoss.CellStreams.Realization
import CovarianceLoss.GaussianInterval.PolyaPosterior
import Mathlib.MeasureTheory.Integral.Marginal

















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u v

section Uniqueness

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)] {h : H}

 
theorem eq_continuation {ρ : Measure (ℕ → E)} [IsProbabilityMeasure ρ]
    (hρ : ∀ k, HasCondDistrib (fun y => y k) (withStart h k) (q k) ρ) : ρ = continuation q h := by
  have h1 (k : ℕ) : ρ.map (withStart h k) = (continuation q h).map (withStart h k) := by
    induction k with
    | zero =>
      have he : (withStart h 0 : (ℕ → E) → _) = fun _ => start h :=
        funext fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      rw [he, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    | succ k ih =>
      have hm : Measurable fun x : ℕ → E => (withStart h k x, x k) :=
        (measurable_withStart h k).prodMk (measurable_pi_apply k)
      have hf : (withStart h (k + 1) : (ℕ → E) → _) = append ∘ fun x => (withStart h k x, x k) :=
        funext (withStart_succ h k)
      rw [hf, ← Measure.map_map measurable_append hm, ← Measure.map_map measurable_append hm,
        (hρ k).map_eq, (continuation_draw q h k).map_eq, ih]
  refine eq_of_map_samplePrefix fun k => ?_
  have h2 : (samplePrefix k : (ℕ → E) → _) = Prod.snd ∘ withStart h k := rfl
  rw [h2, ← Measure.map_map measurable_snd (measurable_withStart h k),
    ← Measure.map_map measurable_snd (measurable_withStart h k), h1]

end Uniqueness

section Draw

variable {A : Type*} [MeasurableSpace A] {K : Measure (ℕ → A)} [IsProbabilityMeasure K] {m : ℕ}
  {κ : Kernel (Fin m → A) A} [IsMarkovKernel κ]



theorem lintegral_draw (hκ : HasCondDistrib (fun y => y m) (samplePrefix m) κ K)
    {f : (ℕ → A) → A → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hdep : ∀ (t t' : ℕ → A) (e : A), samplePrefix m t = samplePrefix m t' → f t e = f t' e) :
    ∫⁻ t, f t (t m) ∂K = ∫⁻ t, ∫⁻ e, f t e ∂κ (samplePrefix m t) ∂K := by
  obtain ⟨t₀⟩ : Nonempty (ℕ → A) := nonempty_of_isProbabilityMeasure K
  obtain ⟨pad, hpad⟩ : ∃ pad : (Fin m → A) → ℕ → A, ∀ z i, pad z i =
      if h : i < m then z ⟨i, h⟩ else t₀ i := ⟨fun z i => _, fun _ _ => rfl⟩
  have hpm : Measurable pad := by
    refine Measurable.of_eval fun i => ?_
    simp only [hpad]
    by_cases h : i < m
    · simp only [h, dite_true]
      exact measurable_pi_apply _
    · simp only [h, dite_false]
      exact measurable_const
  have hp (t : ℕ → A) : samplePrefix m (pad (samplePrefix m t)) = samplePrefix m t := by
    funext i
    change pad (samplePrefix m t) i = t i
    rw [hpad, dite_eq_left i.isLt]
    rfl
  have h1 (t : ℕ → A) (e : A) : f t e = f (pad (samplePrefix m t)) e := hdep _ _ e (hp t).symm
  have hg : Measurable fun p : (Fin m → A) × A => f (pad p.1) p.2 :=
    hf.comp ((hpm.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable fun t : ℕ → A => (samplePrefix m t, t m) :=
    (measurable_samplePrefix m).prodMk (measurable_pi_apply m)
  calc ∫⁻ t, f t (t m) ∂K = ∫⁻ t, f (pad (samplePrefix m t)) (t m) ∂K :=
        lintegral_congr fun t => h1 t _
    _ = ∫⁻ p, f (pad p.1) p.2 ∂(K.map fun t => (samplePrefix m t, t m)) :=
        (lintegral_map hg hm).symm
    _ = ∫⁻ z, ∫⁻ e, f (pad z) e ∂κ z ∂(K.map (samplePrefix m)) := by
        rw [hκ.map_eq, Measure.lintegral_compProd hg]
    _ = ∫⁻ t, ∫⁻ e, f (pad (samplePrefix m t)) e ∂κ (samplePrefix m t) ∂K :=
        lintegral_map hg.lintegral_kernel_prod_right' (measurable_samplePrefix m)
    _ = ∫⁻ t, ∫⁻ e, f t e ∂κ (samplePrefix m t) ∂K := by simp only [← h1]

end Draw

section Update

variable {J : Type v} [Fintype J] [DecidableEq J] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  (K : (j : J) → Measure (X j)) [∀ j, IsProbabilityMeasure (K j)]

 
theorem lintegral_update (j : J) {f : (∀ j, X j) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂Measure.infinitePi K =
      ∫⁻ y, ∫⁻ t, f (Function.update y j t) ∂K j ∂Measure.infinitePi K := by
  rw [Measure.infinitePi_eq_pi]
  obtain ⟨x⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure (Measure.pi K)
  have hg : Measurable fun y : ∀ j, X j => ∫⁻ t, f (Function.update y j t) ∂K j := by
    have h1 : Measurable fun p : (∀ j, X j) × X j => f (Function.update p.1 j p.2) :=
      hf.comp measurable_update'
    exact h1.lintegral_prod_right'
  rw [lintegral_eq_lmarginal_univ x, lintegral_eq_lmarginal_univ x,
    lmarginal_erase' f hf (Finset.mem_univ j), lmarginal_erase' _ hg (Finset.mem_univ j)]
  congr 2
  funext y
  simp only [Function.update_idem, lintegral_const, measure_univ, mul_one]

end Update

section Realize

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] [DecidableEq J]

omit [MeasurableSpace E] [Fintype J] in
 
theorem samplePrefix_realize_update (l : ℕ → J) (y : J → ℕ → E) (j : J) (k : ℕ) {t t' : ℕ → E}
    (h : samplePrefix (visits l j k) t = samplePrefix (visits l j k) t') :
    samplePrefix k (realize l (Function.update y j t)) =
      samplePrefix k (realize l (Function.update y j t')) := by
  funext i
  change realize l (Function.update y j t) i = realize l (Function.update y j t') i
  rw [realize, realize]
  by_cases hj : l i = j
  · have h1 : visits l j i < visits l j k := Nat.count_strict_mono (p := fun n => l n = j) hj i.isLt
    rw [hj, Function.update_self, Function.update_self]
    exact congrFun h ⟨visits l j i, h1⟩
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

variable {K : J → Measure (ℕ → E)} [∀ j, IsProbabilityMeasure (K j)]
  {κ : J → (m : ℕ) → Kernel (Fin m → E) E} [∀ j m, IsMarkovKernel (κ j m)]
  (hκ : ∀ j m, HasCondDistrib (fun y => y m) (samplePrefix m) (κ j m) (K j))

include hκ in


theorem lintegral_realize_step (l : ℕ → J) (k : ℕ) {B : Set (Fin k → E)} (hB : MeasurableSet B)
    {s : Set E} (hs : MeasurableSet s) :
    ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) * s.indicator 1 (realize l y k)
        ∂Measure.infinitePi K =
      ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) *
        κ (l k) (visits l (l k) k) (samplePrefix _ (y (l k))) s ∂Measure.infinitePi K := by
  have hF : Measurable fun y : J → ℕ → E => samplePrefix k (realize l y) :=
    (measurable_samplePrefix k).comp (measurable_realize_right l)
  have hG : Measurable fun y : J → ℕ → E =>
      B.indicator (1 : (Fin k → E) → ℝ≥0∞) (samplePrefix k (realize l y)) :=
    (measurable_one.indicator hB).comp hF
  have hs1 : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  have key (j : J) (m : ℕ) (hm : visits l j k = m) :
      ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) * s.indicator 1 (y j m)
          ∂Measure.infinitePi K =
        ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) * κ j m (samplePrefix m (y j)) s
          ∂Measure.infinitePi K := by
    have hκm : Measurable fun y : J → ℕ → E => κ j m (samplePrefix m (y j)) s :=
      ((κ j m).measurable_coe hs).comp ((measurable_samplePrefix m).comp (measurable_pi_apply j))
    have h1 := lintegral_update K j (hG.mul (hs1.comp (measurable_stream_apply j m)))
    have h2 := lintegral_update K j (hG.mul hκm)
    refine h1.trans (Eq.trans (lintegral_congr fun y => ?_) h2.symm)
    simp only [Pi.mul_apply, Function.comp_apply, Function.update_self]
    have hu : Measurable fun t : ℕ → E => Function.update y j t := measurable_update y
    rw [lintegral_draw (hκ j m) (f := fun t e => B.indicator (1 : (Fin k → E) → ℝ≥0∞)
        (samplePrefix k (realize l (Function.update y j t))) * s.indicator 1 e)
      (((hG.comp hu).comp measurable_fst).mul (hs1.comp measurable_snd)) fun t t' e ht => by
        rw [samplePrefix_realize_update l y j k (t := t) (t' := t') (by rwa [hm])]]
    refine lintegral_congr fun t => ?_
    rw [lintegral_const_mul _ hs1, lintegral_indicator_one hs]
  exact key (l k) _ rfl

variable [MeasurableSpace J] [MeasurableSingletonClass J] {U : Measure (ℕ → J)}
  [IsProbabilityMeasure U] {w : (k : ℕ) → Kernel (Fin k → J) J} [∀ k, IsMarkovKernel (w k)]
  (hw : ∀ k, HasCondDistrib (fun l => l k) (samplePrefix k) (w k) U)
  {q : (k : ℕ) → Kernel (Fin k → E) E}
  (hq : ∀ᵐ y ∂Measure.infinitePi K, ∀ (l : ℕ → J) (k : ℕ) (s : Set E), MeasurableSet s →
    ∑ j, w k (samplePrefix k l) {j} * κ j (visits l j k) (samplePrefix (visits l j k) (y j)) s =
      q k (samplePrefix k (realize l y)) s)

omit [MeasurableSpace E] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem realize_congr_labels {l l' : ℕ → J} {k : ℕ} (h : samplePrefix k l = samplePrefix k l')
    (y : J → ℕ → E) : samplePrefix k (realize l y) = samplePrefix k (realize l' y) ∧
      ∀ j, visits l j k = visits l' j k := by
  have h1 (i : ℕ) (hi : i < k) : l i = l' i := congrFun h ⟨i, hi⟩
  have h2 (j : J) (i : ℕ) (hi : i ≤ k) : visits l j i = visits l' j i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [visits_succ, visits_succ, ih (by omega), h1 i (by omega)]
  refine ⟨funext fun i => ?_, fun j => h2 j k le_rfl⟩
  change realize l y i = realize l' y i
  rw [realize, realize, h1 i i.isLt, h2 _ i i.isLt.le]

include hκ hw hq in
 
theorem realize_predicts (k : ℕ) [IsMarkovKernel (q k)] :
    HasCondDistrib (fun p : (ℕ → J) × (J → ℕ → E) => realize p.1 p.2 k)
      (fun p => samplePrefix k (realize p.1 p.2)) (q k) (U.prod (Measure.infinitePi K)) := by
  classical
  have hF : Measurable fun p : (ℕ → J) × (J → ℕ → E) => samplePrefix k (realize p.1 p.2) :=
    (measurable_samplePrefix k).comp measurable_realize
  have hX : Measurable fun p : (ℕ → J) × (J → ℕ → E) => realize p.1 p.2 k :=
    (measurable_pi_apply k).comp measurable_realize
  refine ⟨(hF.prodMk hX).aemeasurable, Measure.ext_prod fun {B s} hB hs => ?_⟩
  have hB1 : Measurable (B.indicator (1 : (Fin k → E) → ℝ≥0∞)) := measurable_one.indicator hB
  have hs1 : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  have hqm : Measurable fun z => q k z s := (q k).measurable_coe hs
  have hR (l : ℕ → J) : Measurable fun y : J → ℕ → E => samplePrefix k (realize l y) :=
    (measurable_samplePrefix k).comp (measurable_realize_right l)
  have hκm (l : ℕ → J) (j : J) : Measurable fun y : J → ℕ → E =>
      κ j (visits l j k) (samplePrefix (visits l j k) (y j)) s :=
    ((κ j _).measurable_coe hs).comp ((measurable_samplePrefix _).comp (measurable_pi_apply j))
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → J) → J → ℝ≥0∞, ∀ l j, f l j =
      ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) *
        κ j (visits l j k) (samplePrefix (visits l j k) (y j)) s ∂Measure.infinitePi K :=
    ⟨fun l j => _, fun _ _ => rfl⟩
  have hdep (t t' : ℕ → J) (e : J) (ht : samplePrefix k t = samplePrefix k t') :
      f t e = f t' e := by
    rw [hf, hf]
    refine lintegral_congr fun y => ?_
    obtain ⟨h1, h2⟩ := realize_congr_labels ht y
    rw [h1, h2]
  obtain ⟨l₀⟩ : Nonempty (ℕ → J) := nonempty_of_isProbabilityMeasure U
  have hfm : Measurable (Function.uncurry f) := by
    obtain ⟨g, hg⟩ : ∃ g : (Fin k → J) × J → ℝ≥0∞, ∀ z, g z =
        f (fun i => if h : i < k then z.1 ⟨i, h⟩ else l₀ i) z.2 := ⟨fun z => _, fun _ => rfl⟩
    have h1 : Function.uncurry f = g ∘ fun p : (ℕ → J) × J => (samplePrefix k p.1, p.2) := by
      funext p
      rw [Function.comp_apply, hg]
      refine hdep _ _ _ (funext fun i => ?_)
      change p.1 i = if h : (i : ℕ) < k then samplePrefix k p.1 ⟨i, h⟩ else l₀ i
      rw [dite_eq_left i.isLt]
      rfl
    rw [h1]
    exact (measurable_of_countable g).comp
      (((measurable_samplePrefix k).comp measurable_fst).prodMk measurable_snd)
  calc (U.prod (Measure.infinitePi K)).map
        (fun p => (samplePrefix k (realize p.1 p.2), realize p.1 p.2 k)) (B ×ˢ s)
      = ∫⁻ p, B.indicator 1 (samplePrefix k (realize p.1 p.2)) * s.indicator 1 (realize p.1 p.2 k)
          ∂U.prod (Measure.infinitePi K) := by
        rw [Measure.map_apply (hF.prodMk hX) (hB.prod hs),
          ← lintegral_indicator_one ((hF.prodMk hX) (hB.prod hs))]
        refine lintegral_congr fun p => ?_
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_prod, Pi.one_apply]
        by_cases h1 : samplePrefix k (realize p.1 p.2) ∈ B <;>
          by_cases h2 : realize p.1 p.2 k ∈ s <;>
          simp [h1, h2]
    _ = ∫⁻ l, ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) * s.indicator 1 (realize l y k)
          ∂Measure.infinitePi K ∂U :=
        lintegral_prod _ ((hB1.comp hF).mul (hs1.comp hX)).aemeasurable
    _ = ∫⁻ l, f l (l k) ∂U := by
        refine lintegral_congr fun l => ?_
        rw [hf, lintegral_realize_step hκ l k hB hs]
    _ = ∫⁻ l, ∑ j, f l j * w k (samplePrefix k l) {j} ∂U := by
        rw [lintegral_draw (hw k) hfm hdep]
        simp only [lintegral_fintype]
    _ = ∫⁻ l, ∫⁻ y, B.indicator 1 (samplePrefix k (realize l y)) *
          q k (samplePrefix k (realize l y)) s ∂Measure.infinitePi K ∂U := by
        refine lintegral_congr fun l => ?_
        simp only [hf]
        have hg (j : J) : Measurable fun y : J → ℕ → E =>
            B.indicator (1 : (Fin k → E) → ℝ≥0∞) (samplePrefix k (realize l y)) *
              κ j (visits l j k) (samplePrefix (visits l j k) (y j)) s :=
          (hB1.comp (hR l)).mul (hκm l j)
        rw [Finset.sum_congr rfl fun j _ => (lintegral_mul_const _ (hg j)).symm,
          ← lintegral_finsetSum _ fun j _ => (hg j).mul_const _]
        refine lintegral_congr_ae ?_
        filter_upwards [hq] with y hy
        rw [← hy l k s hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∫⁻ p, B.indicator 1 (samplePrefix k (realize p.1 p.2)) *
          q k (samplePrefix k (realize p.1 p.2)) s ∂U.prod (Measure.infinitePi K) :=
        (lintegral_prod _ ((hB1.comp hF).mul (hqm.comp hF)).aemeasurable).symm
    _ = ((U.prod (Measure.infinitePi K)).map (fun p => samplePrefix k (realize p.1 p.2)) ⊗ₘ q k)
          (B ×ˢ s) := by
        rw [Measure.compProd_apply_prod hB hs, ← lintegral_indicator hB,
          lintegral_map (hqm.indicator hB) hF]
        refine lintegral_congr fun p => ?_
        simp only [Set.indicator_apply, Pi.one_apply]
        split_ifs <;> simp

end Realize

end CovarianceLoss.CellStreams
