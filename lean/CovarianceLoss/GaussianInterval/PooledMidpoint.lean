import CovarianceLoss.GaussianInterval.BranchCoupling
import CovarianceLoss.GaussianInterval.RuleCompactness

























namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal RealInnerProductSpace

universe u v

section Points

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {f : E → ℝ}

 
theorem mem_support_map_of_singleton [Countable E] {q : Measure E} {e : E} (he : q {e} ≠ 0) :
    f e ∈ (q.map f).support := by
  rw [Measure.mem_support_iff_forall]
  intro N hN
  refine (pos_iff_ne_zero.2 he).trans_le ((measure_mono ?_).trans
    (Measure.le_map_apply (measurable_of_countable f).aemeasurable N))
  exact Set.singleton_subset_iff.2 (show f e ∈ N from mem_of_mem_nhds hN)



theorem uIcc_subset_closure_convexHull [Finite E] {q : Measure E} [IsProbabilityMeasure q] {e : E}
    (he : q {e} ≠ 0) :
    Set.uIcc (∫ y, f y ∂q) (f e) ⊆ closure (convexHull ℝ (q.map f).support) := by
  have hm : Measurable f := measurable_of_countable f
  have hc : Convex ℝ (closure (convexHull ℝ (q.map f).support)) := (convex_convexHull ℝ _).closure
  have hs : (q.map f).support ⊆ closure (convexHull ℝ (q.map f).support) :=
    (subset_convexHull ℝ _).trans subset_closure
  refine hc.ordConnected.uIcc_subset ?_ (hs (mem_support_map_of_singleton he))
  refine hc.integral_mem isClosed_closure ?_ (Integrable.of_finite)
  exact (ae_of_ae_map hm.aemeasurable (Measure.support_mem_ae (μ := q.map f))).mono
    fun y hy => hs hy






theorem not_monotonePairs_of_overlap {m₀ m₁ b c : ℝ} (hm : m₀ < m₁) (hlt : m₁ + c < m₀ + b)
    {Γ : Set (ℝ × ℝ)}
    (h₀ : (∀ u ∈ Set.uIcc m₀ b, ((1 / 2 : ℝ) • (m₀ + u), m₀) ∈ Γ) ∨
      ∀ u ∈ Set.uIcc m₀ b, ((1 / 2 : ℝ) • (m₀ + u), u) ∈ Γ)
    (h₁ : (∀ u ∈ Set.uIcc m₁ c, ((1 / 2 : ℝ) • (m₁ + u), m₁) ∈ Γ) ∨
      ∀ u ∈ Set.uIcc m₁ c, ((1 / 2 : ℝ) • (m₁ + u), u) ∈ Γ) :
    ¬ MonotonePairs Γ := by
  intro hΓ
  have key {u u' v v' : ℝ} (h : ((1 / 2 : ℝ) • (m₀ + u), v) ∈ Γ)
      (h' : ((1 / 2 : ℝ) • (m₁ + u'), v') ∈ Γ) : 0 ≤ (m₀ + u - (m₁ + u')) * (v - v') := by
    have h2 := hΓ _ h _ h'
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at h2
    linarith
  have hb₀ : b ∈ Set.uIcc m₀ b := Set.right_mem_uIcc
  have hc₁ : c ∈ Set.uIcc m₁ c := Set.right_mem_uIcc
  have hm₀ : m₀ ∈ Set.uIcc m₀ b := Set.left_mem_uIcc
  have hm₁ : m₁ ∈ Set.uIcc m₁ c := Set.left_mem_uIcc
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · nlinarith [key (h₀ b hb₀) (h₁ c hc₁)]
  · rcases lt_trichotomy c m₀ with h | h | h
    · set ε := min (m₀ - c) ((m₁ - m₀) / 2) with hε
      have h2 : 0 < ε := lt_min (by linarith) (by linarith)
      have h3 : ε ≤ m₀ - c := min_le_left _ _
      have h4 : ε ≤ (m₁ - m₀) / 2 := min_le_right _ _
      have h5 : m₀ - ε ∈ Set.uIcc m₁ c := Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      nlinarith [key (h₀ m₀ hm₀) (h₁ _ h5)]
    · set ε := min (m₁ - m₀) ((b - m₁) / 2) with hε
      have h2 : 0 < ε := lt_min (by linarith) (by linarith)
      have h3 : ε ≤ m₁ - m₀ := min_le_left _ _
      have h4 : ε ≤ (b - m₁) / 2 := min_le_right _ _
      have h5 : m₀ + ε ∈ Set.uIcc m₁ c := Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      nlinarith [key (h₀ b hb₀) (h₁ _ h5)]
    · nlinarith [key (h₀ b hb₀) (h₁ c hc₁)]
  · rcases lt_trichotomy b m₁ with h | h | h
    · nlinarith [key (h₀ b hb₀) (h₁ c hc₁)]
    · set ε := min (m₁ - m₀) ((m₀ - c) / 2) with hε
      have h2 : 0 < ε := lt_min (by linarith) (by linarith)
      have h3 : ε ≤ m₁ - m₀ := min_le_left _ _
      have h4 : ε ≤ (m₀ - c) / 2 := min_le_right _ _
      have h5 : m₁ - ε ∈ Set.uIcc m₀ b := Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      nlinarith [key (h₀ _ h5) (h₁ c hc₁)]
    · set ε := min (b - m₁) ((m₁ - m₀) / 2) with hε
      have h2 : 0 < ε := lt_min (by linarith) (by linarith)
      have h3 : ε ≤ b - m₁ := min_le_left _ _
      have h4 : ε ≤ (m₁ - m₀) / 2 := min_le_right _ _
      have h5 : m₁ + ε ∈ Set.uIcc m₀ b := Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      nlinarith [key (h₀ _ h5) (h₁ m₁ hm₁)]
  · set d := m₁ - m₀ with hd
    set g := b - c with hg
    have hd0 : 0 < d := by linarith
    have hdg : d < g := by linarith
    have hg0 : 0 < g := hd0.trans hdg
    set t := 3 * d / (2 * (d + g)) with ht
    have hp : 0 < 2 * (d + g) := by linarith
    have hne : d + g ≠ 0 := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hp).2 (by linarith)
    have hte : t * (d + g) = 3 / 2 * d := by
      rw [ht]
      field_simp
    have mem (p q : ℝ) : p + t * (q - p) ∈ Set.uIcc p q := by
      rw [← segment_eq_uIcc]
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      simp only [smul_eq_mul]
      ring
    have h2 := key (h₀ _ (mem m₀ b)) (h₁ _ (mem m₁ c))
    have h3 : m₀ + t * (b - m₀) - (m₁ + t * (c - m₁)) = d / 2 := by
      have h4 : m₀ + t * (b - m₀) - (m₁ + t * (c - m₁)) = t * (d + g) - d := by
        rw [hd, hg]
        ring
      rw [h4, hte]
      ring
    rw [h3] at h2
    have h5 : m₀ + (m₀ + t * (b - m₀)) - (m₁ + (m₁ + t * (c - m₁))) = d / 2 - d := by
      rw [← h3, hd]
      ring
    rw [h5] at h2
    nlinarith

end Points

namespace HarmonicRule

variable {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [StandardBorelSpace E] [Nonempty E] {a : ℝ}

section Pooled

variable (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

 
noncomputable def branchKernel (Φ : E → H) (N : ℕ) : Kernel (Fin N → E) (H × H) :=
  Kernel.ofFunOfCountable fun z => R.branchCoupling ha Φ N z

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem branchKernel_apply (Φ : E → H) (N : ℕ) (z : Fin N → E) :
    R.branchKernel ha Φ N z = R.branchCoupling ha Φ N z :=
  rfl

instance isMarkovKernel_branchKernel (Φ : E → H) (N : ℕ) : IsMarkovKernel (R.branchKernel ha Φ N) :=
  ⟨fun z => R.isProbabilityMeasure_branchCoupling ha N z (MemLp.of_discrete)⟩



noncomputable def pooledCoupling (Φ : E → H) (n k : ℕ) (x : Fin n → E) : Measure (H × H) :=
  R.branchKernel ha Φ (n + k) ∘ₘ historyLaw R n k x

instance isProbabilityMeasure_pooledCoupling (Φ : E → H) (n k : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure (R.pooledCoupling ha Φ n k x) := by
  unfold pooledCoupling
  infer_instance

variable (Φ : E → H) (n k : ℕ) (x : Fin n → E)

 
theorem map_fst_pooledCoupling : (R.pooledCoupling ha Φ n k x).map Prod.fst =
    midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  rw [pooledCoupling, Measure.map_comp _ _ measurable_fst]
  refine Measure.comp_congr (ae_of_all _ fun z => ?_)
  rw [Kernel.map_apply _ measurable_fst, branchKernel_apply,
    R.map_fst_branchCoupling ha (n + k) z hΦ (MemLp.of_discrete),
    midpointKernel_apply R ha (n + k) hΦ]

 
theorem map_snd_pooledCoupling : (R.pooledCoupling ha Φ n k x).map Prod.snd =
    (continuation (R.future n) x).map (R.terminalFeature Φ n x) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  rw [pooledCoupling, Measure.map_comp _ _ measurable_snd, ← R.terminalFeature_restart hΦ n k x]
  refine Measure.comp_congr (ae_of_all _ fun z => ?_)
  rw [Kernel.map_apply _ measurable_snd, branchKernel_apply,
    R.map_snd_branchCoupling ha (n + k) z hΦ (MemLp.of_discrete),
    R.map_terminalFeature_eq_map_pathFeature hΦ]

 
theorem lintegral_pooledCoupling : ∫⁻ z, edist z.1 z.2 ^ 2 ∂(R.pooledCoupling ha Φ n k x) =
    ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
      (4 * (a + (n + k : ℕ) + 1))) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  have hc : Measurable fun z : H × H => edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  rw [pooledCoupling, Measure.lintegral_bind (Kernel.aemeasurable _) hc.aemeasurable,
    ← lintegral_value R x ha hΦ (MemLp.of_discrete)]
  exact lintegral_congr fun z =>
    R.lintegral_branchCoupling ha (n + k) z hΦ (MemLp.of_discrete)

omit [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem support_branchCoupling_subset {z : Fin (n + k) → E} (hz : historyLaw R n k x {z} ≠ 0) :
    (R.branchCoupling ha Φ (n + k) z).support ⊆ (R.pooledCoupling ha Φ n k x).support := by
  refine Measure.AbsolutelyContinuous.support_mono fun A hA => ?_
  have h1 : ∀ᵐ w ∂(R.pooledCoupling ha Φ n k x), w ∉ A := measure_eq_zero_iff_ae_notMem.1 hA
  exact measure_eq_zero_iff_ae_notMem.2 (ae_iff_of_countable.1 (Measure.ae_ae_of_ae_comp h1) z hz)

end Pooled

section Strict

variable (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ}

variable {n k : ℕ} (x : Fin n → E)

 
theorem branch_points_of_monotonePairs {N : ℕ} (hN : 1 ≤ N) (z : Fin N → E) {e : E}
    (he : R.opinion N z {e} ≠ 0) (h : MonotonePairs (R.branchCoupling ha f N z).support) :
    (∀ u ∈ Set.uIcc (∫ y, f y ∂(R.opinion N z)) (f e),
        ((1 / 2 : ℝ) • (∫ y, f y ∂(R.opinion N z) + u), ∫ y, f y ∂(R.opinion N z)) ∈
          (R.branchCoupling ha f N z).support) ∨
      ∀ u ∈ Set.uIcc (∫ y, f y ∂(R.opinion N z)) (f e),
        ((1 / 2 : ℝ) • (∫ y, f y ∂(R.opinion N z) + u), u) ∈
          (R.branchCoupling ha f N z).support := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_fintype f
  have hf : StronglyMeasurable f := .of_discrete
  exact (R.frozen_or_dirichlet_of_monotonePairs ha N z hN hf hB h).imp
    (fun h1 u hu => R.mem_support_branchCoupling_of_frozen ha N z hf hB h1
      (uIcc_subset_closure_convexHull he hu))
    fun h1 u hu => R.mem_support_branchCoupling_of_dirichlet ha N z hf hB h1
      (uIcc_subset_closure_convexHull he hu)





theorem pooled_transport_lt (hN : 1 ≤ n + k) {z₀ z₁ : Fin (n + k) → E}
    (h₀ : historyLaw R n k x {z₀} ≠ 0) (h₁ : historyLaw R n k x {z₁} ≠ 0) {e₀ e₁ : E}
    (he₀ : R.opinion (n + k) z₀ {e₀} ≠ 0) (he₁ : R.opinion (n + k) z₁ {e₁} ≠ 0)
    (hm : ∫ y, f y ∂(R.opinion (n + k) z₀) < ∫ y, f y ∂(R.opinion (n + k) z₁))
    (hlt : ∫ y, f y ∂(R.opinion (n + k) z₁) + f e₁ < ∫ y, f y ∂(R.opinion (n + k) z₀) + f e₀) :
    quadraticTransportSq (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x)
        ((continuation (R.future n) x).map (R.terminalFeature f n x)) <
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) f ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  by_contra hge
  rw [not_lt] at hge
  have hc := R.lintegral_pooledCoupling ha f n k x
  have hπ : MonotonePairs (R.pooledCoupling ha f n k x).support := by
    refine monotonePairs_support_of_optimal ?_ ?_
    · rw [hc]
      exact ENNReal.ofReal_ne_top
    · rw [hc, map_fst_pooledCoupling, map_snd_pooledCoupling]
      exact hge
  have hs₀ := R.support_branchCoupling_subset ha f n k x h₀
  have hs₁ := R.support_branchCoupling_subset ha f n k x h₁
  refine not_monotonePairs_of_overlap hm hlt ?_ ?_ hπ
  · exact (R.branch_points_of_monotonePairs ha hN z₀ he₀ fun z hz z' hz' =>
      hπ z (hs₀ hz) z' (hs₀ hz')).imp (fun h u hu => hs₀ (h u hu)) fun h u hu => hs₀ (h u hu)
  · exact (R.branch_points_of_monotonePairs ha hN z₁ he₁ fun z hz z' hz' =>
      hπ z (hs₁ hz) z' (hs₁ hz')).imp (fun h u hu => hs₁ (h u hu)) fun h u hu => hs₁ (h u hu)



theorem iSup_pooled_transport_lt (hn : 1 ≤ n) {z₀ z₁ : Fin (n + k) → E}
    (h₀ : historyLaw R n k x {z₀} ≠ 0) (h₁ : historyLaw R n k x {z₁} ≠ 0) {e₀ e₁ : E}
    (he₀ : R.opinion (n + k) z₀ {e₀} ≠ 0) (he₁ : R.opinion (n + k) z₁ {e₁} ≠ 0)
    (hm : ∫ y, f y ∂(R.opinion (n + k) z₀) < ∫ y, f y ∂(R.opinion (n + k) z₁))
    (hlt : ∫ y, f y ∂(R.opinion (n + k) z₁) + f e₁ < ∫ y, f y ∂(R.opinion (n + k) z₀) + f e₀) :
    ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x)
          ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) <
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) f ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  have hf : StronglyMeasurable f := .of_discrete
  have hk := isMarkovKernel_midpointKernel R ha (n + k) hf
  set ν := midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x with hν
  set V := ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) f ∂(historyLaw R n k x)) /
    (4 * (a + (n + k : ℕ) + 1))) with hV
  let F := fun u : ℝ => √(n : ℝ) • (u - ∫ y, f y ∂(R.opinion n x))
  have hF : Measurable F := by fun_prop
  have hr : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hr0 : ENNReal.ofReal (√(n : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hp : IsProbabilityMeasure (ν.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have key (T : HarmonicRule E a) (hT : T ∈ continuationRules R (n + k)) :
      quadraticTransportSq (ν.map F) (T.scaledFeatureLaw f n x : Measure ℝ) =
        ENNReal.ofReal (√(n : ℝ) ^ 2) * quadraticTransportSq ν
          ((continuation (T.future n) x).map (T.terminalFeature f n x)) := by
    have h2 : (T.scaledFeatureLaw f n x : Measure ℝ) =
        ((continuation (T.future n) x).map (T.terminalFeature f n x)).map F := by
      have h3 : T.opinion n = R.opinion n := hT.1 n (Nat.le_add_right n k)
      rw [Measure.map_map hF (T.stronglyMeasurable_terminalFeature hf n x).measurable]
      change (continuation (T.future n) x).map
        ((fun u : ℝ => √(n : ℝ) • (u - ∫ z, f z ∂(T.opinion n x))) ∘ T.terminalFeature f n x) = _
      rw [h3]
    rw [h2]
    exact quadraticTransportSq_rescale ν _ hr _
  have h1 := iSup_transport_lt f ha R (n + k) (ν.map F) n x (c := ENNReal.ofReal (√(n : ℝ) ^ 2) * V)
    fun T hT hT' => by
      have hT2 : T ∈ continuationRules R (n + k) := ⟨hT, hT'⟩
      rw [key T hT2]
      refine (ENNReal.mul_lt_mul_iff_right hr0 ENNReal.ofReal_ne_top).2 ?_
      have h4 : T.opinion (n + k) = R.opinion (n + k) := hT _ le_rfl
      have h5 : historyLaw T n k x = historyLaw R n k x := historyLaw_congr R x hT2
      have h6 : midpointKernel T ha (n + k) f = midpointKernel R ha (n + k) f := by
        ext z : 1
        rw [midpointKernel_apply T ha _ hf, midpointKernel_apply R ha _ hf]
        simp only [h4]
      have h7 := T.pooled_transport_lt ha (f := f) (n := n) (k := k) x (by omega) (z₀ := z₀)
        (z₁ := z₁) (e₀ := e₀) (e₁ := e₁) (by rwa [h5]) (by rwa [h5]) (by rwa [h4]) (by rwa [h4])
        (by rwa [h4]) (by rwa [h4])
      rwa [h4, h5, h6] at h7
  have h8 : ⨆ T ∈ {T : HarmonicRule E a | (∀ m ≤ n + k, T.opinion m = R.opinion m) ∧
      ∀ m < n + k, T.smoothing m = R.smoothing m},
        quadraticTransportSq (ν.map F) (T.scaledFeatureLaw f n x : Measure ℝ) =
      ENNReal.ofReal (√(n : ℝ) ^ 2) * ⨆ T ∈ continuationRules R (n + k), quadraticTransportSq ν
        ((continuation (T.future n) x).map (T.terminalFeature f n x)) := by
    simp only [ENNReal.mul_iSup]
    exact iSup_congr fun T => iSup_congr fun hT => key T hT
  rw [h8] at h1
  exact (ENNReal.mul_lt_mul_iff_right hr0 ENNReal.ofReal_ne_top).1 h1

include ha in



theorem pooled_minimax_lt (hn : 1 ≤ n) {z₀ z₁ : Fin (n + k) → E}
    (h₀ : historyLaw R n k x {z₀} ≠ 0) (h₁ : historyLaw R n k x {z₁} ≠ 0) {e₀ e₁ : E}
    (he₀ : R.opinion (n + k) z₀ {e₀} ≠ 0) (he₁ : R.opinion (n + k) z₁ {e₁} ≠ 0)
    (hm : ∫ y, f y ∂(R.opinion (n + k) z₀) < ∫ y, f y ∂(R.opinion (n + k) z₁))
    (hlt : ∫ y, f y ∂(R.opinion (n + k) z₁) + f e₁ < ∫ y, f y ∂(R.opinion (n + k) z₀) + f e₀) :
    ⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature f n x)) <
      ⨅ (κ : Kernel (Fin (n + k) → E) ℝ) (_ : IsMarkovKernel κ),
        ⨆ R' ∈ continuationRules R (n + k), expectedCost R' f n k x κ := by
  have hf : StronglyMeasurable f := .of_discrete
  have hk := isMarkovKernel_midpointKernel R ha (n + k) hf
  have h1 := iSup_expectedCost_midpointKernel R (k := k) x ha (by omega) hf
    (MemLp.of_discrete)
  refine lt_of_lt_of_le ?_ (le_iInf fun κ => le_iInf fun _ => h1.2 κ)
  have h2 : IsProbabilityMeasure (midpointKernel R ha (n + k) f ∘ₘ historyLaw R n k x) :=
    inferInstance
  exact (iInf₂_le _ h2).trans_lt (R.iSup_pooled_transport_lt ha x hn h₀ h₁ he₀ he₁ hm hlt)

end Strict

end HarmonicRule

end CovarianceLoss.GaussianInterval
