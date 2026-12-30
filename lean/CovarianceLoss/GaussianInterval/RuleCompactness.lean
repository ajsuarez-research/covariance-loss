import CovarianceLoss.GaussianInterval.ExitLimit
import CovarianceLoss.GaussianInterval.WassersteinLine
import CovarianceLoss.TruncationTransport
import CovarianceLoss.WeakTransport













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

universe u

section Finite

variable {α F X : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace X]

 
theorem tendsto_integral_of_tendsto_singleton {μ : ℕ → Measure α} {ν : Measure α}
    [∀ j, IsFiniteMeasure (μ j)] [IsFiniteMeasure ν]
    (h : ∀ e, Tendsto (fun j => (μ j).real {e}) atTop (𝓝 (ν.real {e}))) {f : ℕ → α → F}
    {g : α → F} (hf : ∀ e, Tendsto (fun j => f j e) atTop (𝓝 (g e))) :
    Tendsto (fun j => ∫ e, f j e ∂(μ j)) atTop (𝓝 (∫ e, g e ∂ν)) := by
  have h1 (j : ℕ) : ∫ e, f j e ∂(μ j) = ∑ e, (μ j).real {e} • f j e :=
    integral_fintype Integrable.of_finite
  have h2 : ∫ e, g e ∂ν = ∑ e, ν.real {e} • g e := integral_fintype Integrable.of_finite
  simp only [h1, h2]
  exact tendsto_finsetSum _ fun e _ => (h e).smul (hf e)

 
noncomputable def rowMeasure (p : α → ℝ) : Measure α :=
  ∑ e, ENNReal.ofReal (p e) • Measure.dirac e

theorem rowMeasure_real {p : α → ℝ} (hp : ∀ e, 0 ≤ p e) (e : α) :
    (rowMeasure p).real {e} = p e := by
  classical
  have h : rowMeasure p {e} = ENNReal.ofReal (p e) := by
    rw [rowMeasure, sum_apply, Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [measureReal_def, h, ENNReal.toReal_ofReal (hp e)]

omit [MeasurableSingletonClass α] in
theorem isProbabilityMeasure_rowMeasure {p : α → ℝ} (hp : ∀ e, 0 ≤ p e) (h1 : ∑ e, p e = 1) :
    IsProbabilityMeasure (rowMeasure p) := by
  refine ⟨?_⟩
  rw [rowMeasure, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => hp e, h1, ENNReal.ofReal_one]

 
theorem comp_sectR_real (q : Measure α) [IsProbabilityMeasure q] (K : Kernel (X × α) α)
    [IsMarkovKernel K] (x : X) (e : α) :
    (K.sectR x ∘ₘ q).real {e} = ∑ y, q.real {y} * (K (x, y)).real {e} := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton e) (Kernel.aemeasurable _),
    lintegral_fintype, ENNReal.toReal_sum fun y _ => by finiteness]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, Kernel.sectR_apply, mul_comm]
  rfl

omit [Fintype α] [MeasurableSingletonClass α] in
 
theorem convex_real {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s : Set α) :
    IsFiniteMeasure (ENNReal.ofReal (1 - g) • μ + ENNReal.ofReal g • ν) ∧
      (ENNReal.ofReal (1 - g) • μ + ENNReal.ofReal g • ν).real s =
        (1 - g) * μ.real s + g * ν.real s := by
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 - g) • μ) :=
    Measure.smul_finite μ ENNReal.ofReal_ne_top
  have h3 : IsFiniteMeasure (ENNReal.ofReal g • ν) := Measure.smul_finite ν ENNReal.ofReal_ne_top
  refine ⟨inferInstance, ?_⟩
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]

end Finite

namespace HarmonicRule

section Rows

variable {E : Type u} [MeasurableSpace E] {a : ℝ}



def TendsRows (R : ℕ → HarmonicRule E a) (S : HarmonicRule E a) : Prop :=
  (∀ n (x : Fin n → E) (e : E),
    Tendsto (fun j => ((R j).opinion n x).real {e}) atTop (𝓝 ((S.opinion n x).real {e}))) ∧
  ∀ n (z : (Fin n → E) × E) (e : E),
    Tendsto (fun j => ((R j).smoothing n z).real {e}) atTop (𝓝 ((S.smoothing n z).real {e}))

variable [Fintype E] [MeasurableSingletonClass E]

omit [Fintype E] [MeasurableSingletonClass E] in
 
theorem update_real (ha : 0 ≤ a) (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (y e : E) :
    (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)).real {e} =
      (1 - (a + n + 1)⁻¹) * (R.opinion n x).real {e} +
        (a + n + 1)⁻¹ * (R.smoothing n (x, y)).real {e} := by
  have h0 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [R.update]
  exact (convex_real h0 h1 _ _ _).2

 
theorem invariant_real (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (e : E) :
    ∑ y, (R.opinion n x).real {y} * (R.smoothing n (x, y)).real {e} =
      (R.opinion n x).real {e} := by
  rw [← comp_sectR_real, R.invariant]



theorem exists_subseq_tendsRows (ha : 0 ≤ a) (R : ℕ → HarmonicRule E a) :
    ∃ (S : HarmonicRule E a) (φ : ℕ → ℕ), StrictMono φ ∧ TendsRows (fun j => R (φ j)) S := by
  let ι := (Σ n : ℕ, (Fin n → E) × E) ⊕ (Σ n : ℕ, ((Fin n → E) × E) × E)
  let v (j : ℕ) : ι → Set.Icc (0 : ℝ) 1 := Sum.elim
    (fun p => ⟨((R j).opinion p.1 p.2.1).real {p.2.2}, measureReal_nonneg, measureReal_le_one⟩)
    fun p => ⟨((R j).smoothing p.1 p.2.1).real {p.2.2}, measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨w, φ, hφ, hw⟩ := CompactSpace.tendsto_subseq v
  have hw' (i : ι) : Tendsto (fun j => ((v (φ j) i : Set.Icc (0 : ℝ) 1) : ℝ)) atTop
      (𝓝 (w i : ℝ)) :=
    (continuous_subtypeVal.tendsto _).comp ((tendsto_pi_nhds.1 hw) i)
  let q (n : ℕ) (x : Fin n → E) (e : E) : ℝ := w (Sum.inl ⟨n, x, e⟩)
  let s (n : ℕ) (z : (Fin n → E) × E) (e : E) : ℝ := w (Sum.inr ⟨n, z, e⟩)
  have hq (n : ℕ) (x : Fin n → E) (e : E) :
      Tendsto (fun j => ((R (φ j)).opinion n x).real {e}) atTop (𝓝 (q n x e)) :=
    hw' (Sum.inl ⟨n, x, e⟩)
  have hs (n : ℕ) (z : (Fin n → E) × E) (e : E) :
      Tendsto (fun j => ((R (φ j)).smoothing n z).real {e}) atTop (𝓝 (s n z e)) :=
    hw' (Sum.inr ⟨n, z, e⟩)
  have hq0 (n : ℕ) (x : Fin n → E) (e : E) : 0 ≤ q n x e := (w (Sum.inl ⟨n, x, e⟩)).2.1
  have hs0 (n : ℕ) (z : (Fin n → E) × E) (e : E) : 0 ≤ s n z e := (w (Sum.inr ⟨n, z, e⟩)).2.1
  have hone (r : Measure E) [IsProbabilityMeasure r] : ∑ e, r.real {e} = 1 := by simp
  have hq1 (n : ℕ) (x : Fin n → E) : ∑ e, q n x e = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun e _ => hq n x e) ?_
    simp only [hone]
    exact tendsto_const_nhds
  have hs1 (n : ℕ) (z : (Fin n → E) × E) : ∑ e, s n z e = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun e _ => hs n z e) ?_
    simp only [hone]
    exact tendsto_const_nhds
  have hqm (n : ℕ) (x : Fin n → E) : IsProbabilityMeasure (rowMeasure (q n x)) :=
    isProbabilityMeasure_rowMeasure (hq0 n x) (hq1 n x)
  have hsm (n : ℕ) (z : (Fin n → E) × E) : IsProbabilityMeasure (rowMeasure (s n z)) :=
    isProbabilityMeasure_rowMeasure (hs0 n z) (hs1 n z)
  have hinv (n : ℕ) (x : Fin n → E) (e : E) : ∑ y, q n x y * s n (x, y) e = q n x e := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun y _ => (hq n x y).mul (hs n (x, y) e)) ?_
    simp only [invariant_real]
    exact hq n x e
  have hupd (n : ℕ) (x : Fin n → E) (y e : E) : q (n + 1) (Fin.snoc (α := fun _ => E) x y) e =
      (1 - (a + n + 1)⁻¹) * q n x e + (a + n + 1)⁻¹ * s n (x, y) e := by
    refine tendsto_nhds_unique (hq (n + 1) (Fin.snoc (α := fun _ => E) x y) e) ?_
    simp only [update_real ha]
    exact ((hq n x e).const_mul _).add ((hs n (x, y) e).const_mul _)
  let κ (n : ℕ) : Kernel (Fin n → E) E := Kernel.ofFunOfCountable fun x => rowMeasure (q n x)
  let η (n : ℕ) : Kernel ((Fin n → E) × E) E := Kernel.ofFunOfCountable fun z => rowMeasure (s n z)
  have hκ (n : ℕ) : IsMarkovKernel (κ n) := ⟨fun x => hqm n x⟩
  have hη (n : ℕ) : IsMarkovKernel (η n) := ⟨fun z => hsm n z⟩
  have hκr (n : ℕ) (x : Fin n → E) (e : E) : (κ n x).real {e} = q n x e :=
    rowMeasure_real (hq0 n x) e
  have hηr (n : ℕ) (z : (Fin n → E) × E) (e : E) : (η n z).real {e} = s n z e :=
    rowMeasure_real (hs0 n z) e
  let S : HarmonicRule E a :=
    { opinion := κ
      smoothing := η
      markov_opinion := hκ
      markov_smoothing := hη
      invariant := fun n x => by
        refine ext_iff_measureReal_singleton.2 fun e => ?_
        rw [comp_sectR_real]
        simp only [hκr, hηr, hinv]
      update := fun n x y => by
        have h0 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
        have h1 : (a + n + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have := (convex_real h0 h1 (κ n x) (η n (x, y)) Set.univ).1
        refine ext_iff_measureReal_singleton.2 fun e => ?_
        rw [(convex_real h0 h1 (κ n x) (η n (x, y)) {e}).2, hκr, hκr, hηr, hupd] }
  refine ⟨S, φ, hφ, fun n x e => ?_, fun n z e => ?_⟩
  · have h : (S.opinion n x).real {e} = q n x e := hκr n x e
    rw [h]
    exact hq n x e
  · have h : (S.smoothing n z).real {e} = s n z e := hηr n z e
    rw [h]
    exact hs n z e

 
noncomputable def rowProbabilities (T : HarmonicRule E a) :
    (Σ n : ℕ, (Fin n → E) × E) ⊕ (Σ n : ℕ, ((Fin n → E) × E) × E) → ℝ :=
  Sum.elim (fun p => (T.opinion p.1 p.2.1).real {p.2.2})
    fun p => (T.smoothing p.1 p.2.1).real {p.2.2}

omit [Fintype E] [MeasurableSingletonClass E] in
 
theorem tendsRows_iff (R : ℕ → HarmonicRule E a) (S : HarmonicRule E a) :
    TendsRows R S ↔ Tendsto (fun j => rowProbabilities (R j)) atTop (𝓝 (rowProbabilities S)) := by
  rw [tendsto_pi_nhds]
  refine ⟨fun h i => ?_, fun h => ⟨fun n x e => h (Sum.inl ⟨n, x, e⟩),
    fun n z e => h (Sum.inr ⟨n, z, e⟩)⟩⟩
  rcases i with ⟨n, x, e⟩ | ⟨n, z, e⟩
  · exact h.1 n x e
  · exact h.2 n z e



theorem isCompact_image_rowProbabilities (ha : 0 ≤ a) {𝒞 : Set (HarmonicRule E a)}
    (hC : ∀ (R : ℕ → HarmonicRule E a) (S : HarmonicRule E a), (∀ j, R j ∈ 𝒞) → TendsRows R S →
      S ∈ 𝒞) : IsCompact (rowProbabilities '' 𝒞) := by
  refine IsSeqCompact.isCompact fun u hu => ?_
  choose R hR hRu using hu
  obtain ⟨S, φ, hφ, hS⟩ := exists_subseq_tendsRows ha R
  refine ⟨rowProbabilities S, ⟨S, hC _ S (fun j => hR (φ j)) hS, rfl⟩, φ, hφ, ?_⟩
  exact ((tendsRows_iff _ S).1 hS).congr fun j => hRu (φ j)

end Rows

section Laws

variable {E : Type u} [MeasurableSpace E] [Fintype E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}

 
theorem TendsRows.tendsto_integral_withStart (h : TendsRows R S) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    ∀ {Ψ : ℕ → History (Fin n → E) E k → ℝ} {Ψ₀ : History (Fin n → E) E k → ℝ},
      (∀ w, Tendsto (fun j => Ψ j w) atTop (𝓝 (Ψ₀ w))) →
      Tendsto (fun j => ∫ y, Ψ j (withStart x k y) ∂(continuation ((R j).future n) x)) atTop
        (𝓝 (∫ y, Ψ₀ (withStart x k y) ∂(continuation (S.future n) x))) := by
  induction k with
  | zero =>
    intro Ψ Ψ₀ hΨ
    have h0 (p : ℕ → E) : withStart x 0 p = start x := Prod.ext rfl (funext fun i => i.elim0)
    simp only [h0, integral_const, probReal_univ, one_smul]
    exact hΨ _
  | succ k ih =>
    intro Ψ Ψ₀ hΨ
    have hb (g : History (Fin n → E) E (k + 1) → ℝ) : ∃ C, ∀ w, |g w| ≤ C := by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w => |g w|).bddAbove
      exact ⟨C, fun w => hC ⟨w, rfl⟩⟩
    have h1 (T : HarmonicRule E a) (g : History (Fin n → E) E (k + 1) → ℝ) :
        ∫ p, g (withStart x (k + 1) p) ∂(continuation (T.future n) x) =
          ∫ p, ∫ y, g (append (withStart x k p, y)) ∂(T.future n k (withStart x k p))
            ∂(continuation (T.future n) x) := by
      obtain ⟨C, hC⟩ := hb g
      exact integral_withStart_succ (T.future n) x k (measurable_of_countable g) hC
    simp only [h1]
    exact ih (Ψ := fun j w => ∫ y, Ψ j (append (w, y)) ∂((R j).future n k w))
      (Ψ₀ := fun w => ∫ y, Ψ₀ (append (w, y)) ∂(S.future n k w)) fun w =>
        tendsto_integral_of_tendsto_singleton (fun e => h.1 (n + k) (Fin.append w.1 w.2) e)
          fun e => hΨ _

variable (f : E → ℝ)

omit [Nonempty E] in
 
theorem TendsRows.tendsto_forecast (h : TendsRows R S) (n k : ℕ) (w : History (Fin n → E) E k) :
    Tendsto (fun j => ∫ y, f y ∂((R j).future n k w)) atTop (𝓝 (∫ y, f y ∂(S.future n k w))) :=
  tendsto_integral_of_tendsto_singleton (fun e => h.1 (n + k) (Fin.append w.1 w.2) e)
    fun _ => tendsto_const_nhds

omit [Nonempty E] in
theorem TendsRows.tendsto_opinion (h : TendsRows R S) (n : ℕ) (x : Fin n → E) :
    Tendsto (fun j => ∫ y, f y ∂((R j).opinion n x)) atTop (𝓝 (∫ y, f y ∂(S.opinion n x))) :=
  tendsto_integral_of_tendsto_singleton (fun e => h.1 n x e) fun _ => tendsto_const_nhds

 
noncomputable def horizonFeature (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (k : ℕ)
    (y : ℕ → E) : ℝ :=
  √n • (∫ e, f e ∂(T.future n k (withStart x k y)) - ∫ e, f e ∂(T.opinion n x))

omit [Nonempty E] in
theorem measurable_horizonFeature (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Measurable (horizonFeature f T n x k) := by
  have h : Measurable fun w : History (Fin n → E) E k =>
      √n • (∫ e, f e ∂(T.future n k w) - ∫ e, f e ∂(T.opinion n x)) := measurable_of_countable _
  exact h.comp (measurable_withStart x k)

omit [Nonempty E] in
theorem coe_scaledHorizonLaw (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    (T.scaledHorizonLaw f n x k : Measure ℝ) =
      (continuation (T.future n) x).map (horizonFeature f T n x k) := by
  have h1 : Measurable ((fun u : ℝ => √n • (u - ∫ z, f z ∂T.opinion n x)) ∘
      fun z => ∫ y, f y ∂T.future n k z) := measurable_of_countable _
  exact Measure.map_map h1 (measurable_withStart x k)

omit [Nonempty E] in
 
theorem lintegral_fourth_scaledHorizonLaw_le (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E)
    (k : ℕ) {B : ℝ} (hB : ∀ e, ‖f e‖ ≤ B) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(T.scaledHorizonLaw f n x k : Measure ℝ)) ≤
      (((√n * (B + B)) ^ 4).toNNReal : ℝ≥0∞) := by
  have hq (q : Measure E) [IsProbabilityMeasure q] : ‖∫ e, f e ∂q‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := q) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have hb (y : ℕ → E) : ‖horizonFeature f T n x k y‖ ≤ √n * (B + B) := by
    rw [horizonFeature, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hq _) (hq _)))
      (Real.sqrt_nonneg _)
  rw [coe_scaledHorizonLaw, lintegral_map (by fun_prop) (measurable_horizonFeature f T n x k)]
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (hb y) 4)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]
  rfl

 
theorem TendsRows.tendsto_scaledHorizonLaw (h : TendsRows R S) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    Tendsto (fun j => (R j).scaledHorizonLaw f n x k) atTop (𝓝 (S.scaledHorizonLaw f n x k)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  have h1 (T : HarmonicRule E a) : ∫ u, g u ∂(T.scaledHorizonLaw f n x k : Measure ℝ) =
      ∫ y, g (horizonFeature f T n x k y) ∂(continuation (T.future n) x) := by
    rw [coe_scaledHorizonLaw]
    exact integral_map (measurable_horizonFeature f T n x k).aemeasurable
      g.continuous.aestronglyMeasurable
  simp only [h1]
  refine h.tendsto_integral_withStart n x k
    (Ψ := fun j w => g (√n • (∫ e, f e ∂((R j).future n k w) - ∫ e, f e ∂((R j).opinion n x))))
    (Ψ₀ := fun w => g (√n • (∫ e, f e ∂(S.future n k w) - ∫ e, f e ∂(S.opinion n x)))) fun w => ?_
  exact (g.continuous.tendsto _).comp
    (((h.tendsto_forecast f n k w).sub (h.tendsto_opinion f n x)).const_smul _)

omit [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] in
theorem exists_norm_le_of_fintype : ∃ B, ∀ e, ‖f e‖ ≤ B := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun e => ‖f e‖).bddAbove
  exact ⟨C, fun e => hC ⟨e, rfl⟩⟩

 
theorem TendsRows.tendsto_wassersteinTwo_horizon (h : TendsRows R S) (n : ℕ) (x : Fin n → E)
    (k : ℕ) :
    Tendsto (fun j => wassersteinTwo ((R j).scaledHorizonLaw f n x k : Measure ℝ)
      (S.scaledHorizonLaw f n x k : Measure ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  exact tendsto_wassersteinTwo_of_fourth (h.tendsto_scaledHorizonLaw f n x k)
    fun j => lintegral_fourth_scaledHorizonLaw_le f (R j) n x k hB




theorem transport_scaledHorizonLaw_le (ha : 0 < a) (T : HarmonicRule E a) (n : ℕ) (x : Fin n → E)
    (k : ℕ) :
    quadraticTransportSq (T.scaledFeatureLaw f n x : Measure ℝ)
      (T.scaledHorizonLaw f n x k : Measure ℝ) ≤
        ENNReal.ofReal (n / (a + n + k + 1) * featureVariance (T.opinion n x) f) := by
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  obtain ⟨h1, h2, -, h3⟩ := T.finite_continuation_error ha n x hf (memLp_two_of_norm_le hf hB _) k
  exact (ENNReal.ofReal_toReal h1).symm.le.trans (ENNReal.ofReal_le_ofReal (h2.trans h3))



theorem transport_scaledHorizonLaw_le_binary (T : HarmonicRule E 1) (x : Fin 1 → E) (k : ℕ)
    (hv : featureVariance (T.opinion 1 x) f = 1 / 4) :
    quadraticTransportSq (T.scaledFeatureLaw f 1 x : Measure ℝ)
      (T.scaledHorizonLaw f 1 x k : Measure ℝ) ≤
        ENNReal.ofReal (1 / (4 * ((1 + k : ℕ) + 2))) := by
  refine (transport_scaledHorizonLaw_le f one_pos T 1 x k).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hv]
  push_cast
  refine le_of_eq ?_
  field_simp
  ring



theorem TendsRows.tendsto_wassersteinTwo (h : TendsRows R S) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) :
    Tendsto (fun j => wassersteinTwo ((R j).scaledFeatureLaw f n x : Measure ℝ)
      (S.scaledFeatureLaw f n x : Measure ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  let r (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (n / (a + n + k + 1) * B ^ 2) ^ (1 / 2 : ℝ)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (n / (a + n + k + 1) * B ^ 2 : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => (a + n + k + 1 : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      simpa using (h2.const_div_atTop (n : ℝ)).mul_const (B ^ 2)
    have h3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp
      (ENNReal.tendsto_ofReal h1)
    simpa [r, Function.comp_def] using h3
  have hcut (T : HarmonicRule E a) (k : ℕ) : wassersteinTwo (T.scaledFeatureLaw f n x : Measure ℝ)
      (T.scaledHorizonLaw f n x k : Measure ℝ) ≤ r k :=
    ENNReal.rpow_le_rpow (T.finite_continuation_bound ha n x hf hB k) (by norm_num)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hr) (ε / 3) hε3).exists
  have hh := h.tendsto_wassersteinTwo_horizon f n x k
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hh) (ε / 3) hε3] with j hj
  calc wassersteinTwo ((R j).scaledFeatureLaw f n x : Measure ℝ)
        (S.scaledFeatureLaw f n x : Measure ℝ)
      ≤ wassersteinTwo ((R j).scaledFeatureLaw f n x : Measure ℝ)
          ((R j).scaledHorizonLaw f n x k : Measure ℝ) +
        wassersteinTwo ((R j).scaledHorizonLaw f n x k : Measure ℝ)
          (S.scaledFeatureLaw f n x : Measure ℝ) := wassersteinTwo_triangle _ _ _
    _ ≤ wassersteinTwo ((R j).scaledFeatureLaw f n x : Measure ℝ)
          ((R j).scaledHorizonLaw f n x k : Measure ℝ) +
        (wassersteinTwo ((R j).scaledHorizonLaw f n x k : Measure ℝ)
            (S.scaledHorizonLaw f n x k : Measure ℝ) +
          wassersteinTwo (S.scaledHorizonLaw f n x k : Measure ℝ)
            (S.scaledFeatureLaw f n x : Measure ℝ)) :=
      add_le_add_right (wassersteinTwo_triangle _ _ _) _
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
      refine add_le_add ((hcut (R j) k).trans hk) (add_le_add hj ?_)
      rw [wassersteinTwo_comm]
      exact (hcut S k).trans hk
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]



theorem exists_max_wassersteinTwo (ha : 0 < a) {𝒞 : Set (HarmonicRule E a)} (hne : 𝒞.Nonempty)
    (hC : ∀ (R : ℕ → HarmonicRule E a) (S : HarmonicRule E a), (∀ j, R j ∈ 𝒞) → TendsRows R S →
      S ∈ 𝒞) (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (x : Fin n → E) :
    ∃ S ∈ 𝒞, ∀ T ∈ 𝒞, wassersteinTwo ν (T.scaledFeatureLaw f n x : Measure ℝ) ≤
      wassersteinTwo ν (S.scaledFeatureLaw f n x : Measure ℝ) := by
  let W (T : HarmonicRule E a) : ℝ≥0∞ := wassersteinTwo ν (T.scaledFeatureLaw f n x : Measure ℝ)
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sSup (hne.image W) (OrderTop.bddAbove _)
  choose R hR hRu using hu'
  obtain ⟨S, φ, hφ, hS⟩ := exists_subseq_tendsRows ha.le R
  refine ⟨S, hC _ S (fun j => hR (φ j)) hS, fun T hT => ?_⟩
  have h1 : Tendsto (fun j => W (R (φ j))) atTop (𝓝 (W S)) := by
    have h2 := tendsto_wassersteinTwo_left (γ := ν) (hS.tendsto_wassersteinTwo f ha n x)
    simpa only [W, wassersteinTwo_comm ν] using h2
  have h3 : Tendsto (fun j => W (R (φ j))) atTop (𝓝 (sSup (W '' 𝒞))) :=
    (hu.comp hφ.tendsto_atTop).congr fun j => (hRu (φ j)).symm
  have h4 : W S = sSup (W '' 𝒞) := tendsto_nhds_unique h1 h3
  change W T ≤ W S
  rw [h4]
  exact le_sSup ⟨T, hT, rfl⟩

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem TendsRows.prefix_closed [MeasurableSingletonClass E] (R₀ : HarmonicRule E a) (N : ℕ)
    (R : ℕ → HarmonicRule E a) (S : HarmonicRule E a)
    (hR : ∀ j, (∀ m ≤ N, (R j).opinion m = R₀.opinion m) ∧
      ∀ m < N, (R j).smoothing m = R₀.smoothing m) (hS : TendsRows R S) :
    (∀ m ≤ N, S.opinion m = R₀.opinion m) ∧ ∀ m < N, S.smoothing m = R₀.smoothing m := by
  refine ⟨fun m hm => Kernel.ext fun x => ext_iff_measureReal_singleton.2 fun e => ?_,
    fun m hm => Kernel.ext fun z => ext_iff_measureReal_singleton.2 fun e => ?_⟩
  · refine tendsto_nhds_unique (hS.1 m x e) ?_
    simp only [(hR _).1 m hm]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hS.2 m z e) ?_
    simp only [(hR _).2 m hm]
    exact tendsto_const_nhds

 
theorem exists_iSup_transport_eq (ha : 0 < a) {𝒞 : Set (HarmonicRule E a)} (hne : 𝒞.Nonempty)
    (hC : ∀ (R : ℕ → HarmonicRule E a) (S : HarmonicRule E a), (∀ j, R j ∈ 𝒞) → TendsRows R S →
      S ∈ 𝒞) (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (x : Fin n → E) :
    ∃ S ∈ 𝒞, ⨆ T ∈ 𝒞, quadraticTransportSq ν (T.scaledFeatureLaw f n x : Measure ℝ) =
      quadraticTransportSq ν (S.scaledFeatureLaw f n x : Measure ℝ) := by
  obtain ⟨S, hS, hmax⟩ := exists_max_wassersteinTwo f ha hne hC ν n x
  have hle (T : HarmonicRule E a) (hT : T ∈ 𝒞) :
      quadraticTransportSq ν (T.scaledFeatureLaw f n x : Measure ℝ) ≤
        quadraticTransportSq ν (S.scaledFeatureLaw f n x : Measure ℝ) := by
    have h := hmax T hT
    rw [wassersteinTwo, wassersteinTwo] at h
    exact (ENNReal.rpow_le_rpow_iff (z := (1 / 2 : ℝ)) (by norm_num)).1 h
  exact ⟨S, hS, le_antisymm (iSup₂_le hle) (le_iSup₂_of_le S hS le_rfl)⟩




theorem iSup_transport_lt (ha : 0 < a) (R₀ : HarmonicRule E a) (N : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) (x : Fin n → E) {c : ℝ≥0∞}
    (hc : ∀ T : HarmonicRule E a, (∀ m ≤ N, T.opinion m = R₀.opinion m) →
      (∀ m < N, T.smoothing m = R₀.smoothing m) →
        quadraticTransportSq ν (T.scaledFeatureLaw f n x : Measure ℝ) < c) :
    ⨆ T ∈ {T : HarmonicRule E a | (∀ m ≤ N, T.opinion m = R₀.opinion m) ∧
        ∀ m < N, T.smoothing m = R₀.smoothing m},
      quadraticTransportSq ν (T.scaledFeatureLaw f n x : Measure ℝ) < c := by
  obtain ⟨S, hS, h⟩ := exists_iSup_transport_eq f ha
    (𝒞 := {T : HarmonicRule E a | (∀ m ≤ N, T.opinion m = R₀.opinion m) ∧
      ∀ m < N, T.smoothing m = R₀.smoothing m})
    ⟨R₀, fun _ _ => rfl, fun _ _ => rfl⟩ (TendsRows.prefix_closed R₀ N) ν n x
  rw [h]
  exact hc S hS.1 hS.2

end Laws

end HarmonicRule

end CovarianceLoss.GaussianInterval
