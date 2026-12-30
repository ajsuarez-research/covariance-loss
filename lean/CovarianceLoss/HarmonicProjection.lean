import CovarianceLoss.BetaMarginals
import CovarianceLoss.PathCost

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

theorem integral_mixture {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {q p : Measure E} {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (h1 : Integrable f q) (h2 : Integrable f p) :
    ∫ z, f z ∂(ENNReal.ofReal (1 - g) • q + ENNReal.ofReal g • p) =
      (1 - g) • ∫ z, f z ∂q + g • ∫ z, f z ∂p := by
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 hg1), ENNReal.toReal_ofReal hg]

variable {Ω E H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {q : Measure E} {Φ : E → H}

omit [CompleteSpace H] in
theorem harmonic_feature_step {q' p : Measure E} {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (h : q' = ENNReal.ofReal (1 - g) • q + ENNReal.ofReal g • p)
    (hi : Integrable Φ q) (hi' : Integrable Φ q') :
    (∫ x, Φ x ∂q') - (∫ x, Φ x ∂q) = g • ((∫ x, Φ x ∂p) - ∫ x, Φ x ∂q) := by
  rw [h] at hi' ⊢
  have hu := hi.smul_measure (ENNReal.ofReal_ne_top (r := 1 - g))
  have hv : Integrable Φ (ENNReal.ofReal g • p) := hi'.right_of_add_measure
  rw [integral_add_measure hu hv, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 hg'), ENNReal.toReal_ofReal hg.le, sub_smul, one_smul,
    smul_sub]
  abel

theorem conditional_trace_cost {V U : Ω → H} (hm : m ≤ m₀) (hv : MemLp V 2 μ)
    (hu : U =ᵐ[μ] μ[V | m]) (c : H) (n : ℕ) :
    (∫ ω, ‖Real.sqrt n • (U ω - c) - Real.sqrt n • (V ω - c)‖ ^ 2 ∂μ) =
      n * ∫ ω, traceVariance (μ[fun x ↦ ‖V x‖ ^ 2 | m]) U ω ∂μ := by
  have he := conditional_squared_error hm hv hu 0
  simp only [sub_zero] at he
  rw [rescale_cost, ← integral_condExp (f := fun ω ↦ ‖V ω - U ω‖ ^ 2) hm]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  rw [traceVariance, hω, add_sub_cancel_left]

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem frozen_limit {X : ℕ → Ω → H} {Θ : Ω → H} {c : H}
    (h₀ : X 0 =ᵐ[μ] fun _ ↦ c) (hfreeze : ∀ k, X (k + 1) =ᵐ[μ] X k)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω))) :
    Θ =ᵐ[μ] fun _ ↦ c := by
  have he (k) : X k =ᵐ[μ] fun _ ↦ c := by
    induction k with
    | zero => exact h₀
    | succ k ih => exact (hfreeze k).trans ih
  filter_upwards [ht, ae_all_iff.2 he] with ω hω hs
  exact tendsto_nhds_unique (hω.congr hs) tendsto_const_nhds

variable [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure q]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {M : Kernel Ω E} [IsMarkovKernel M]

theorem harmonic_projection (ℱ : Filtration ℕ m₀) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (Q : ℕ → Kernel Ω E) [∀ j, IsMarkovKernel (Q j)]
    (R : ℕ → Ω → Kernel E E) [∀ j ω, IsMarkovKernel (R j ω)] (Y : ℕ → Ω → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)
    (h₀ : ∀ᵐ ω ∂μ, Q n ω = q)
    (hQ : ∀ k, Measurable[ℱ k] (fun ω ↦ Q (n + k) ω))
    (hR : ∀ k, Measurable[(ℱ k).prod inferInstance] (fun z : Ω × E ↦ R (n + k) z.1 z.2))
    (hY : ∀ k, AEMeasurable (Y (n + k + 1)) μ)
    (hlaw : ∀ k, ∀ᵐ ω ∂μ,
      @condDistrib Ω Ω E _ _ _ m₀ (ℱ k) (Y (n + k + 1)) id μ _ ω = Q (n + k) ω)
    (hinv : ∀ k, ∀ᵐ ω ∂μ, R (n + k) ω ∘ₘ Q (n + k) ω = Q (n + k) ω)
    (hset : ∀ k A, MeasurableSet A →
      (fun ω ↦ (Q (n + k) ω A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | ℱ k])
    (hupdate : ∀ k, ∀ᵐ ω ∂μ,
      let g := (a + (n + k : ℕ) + 1)⁻¹
      Q (n + k + 1) ω = ENNReal.ofReal (1 - g) • Q (n + k) ω +
        ENNReal.ofReal g • R (n + k) ω (Y (n + k + 1) ω))
    (hβ : BetaMarginals μ M q (a + n)) :
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let X := fun k ω ↦ ∫ y, Φ y ∂Q (n + k) ω
    let Θ := μ[V | ⨆ k, ℱ k]
    let c := ∫ y, Φ y ∂q
    let Z := fun ω ↦ Real.sqrt n • (Θ ω - c)
    let Z' := fun ω ↦ Real.sqrt n • (V ω - c)
    let D := fun j ω ↦ kernelLoss (Q j ω) (R j ω) Φ
    let r := n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))
    let C := quadraticTransportSq (μ.map Z) (μ.map Z')
    let σsq := n / (a + n + 1) * featureVariance q Φ
    let W := Real.sqrt C.toReal
    (∀ k, X k =ᵐ[μ] μ[V | ℱ k]) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω))) ∧
    Tendsto (fun k ↦ ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∫ ω, ‖Z' ω‖ ^ 2 ∂μ) = σsq ∧ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = σsq - r ∧
    (∫ ω, ‖Z ω - Z' ω‖ ^ 2 ∂μ) = r ∧
    r = n * (∫ ω, traceVariance (μ[fun x ↦ ‖V x‖ ^ 2 | ⨆ k, ℱ k]) Θ ω ∂μ) ∧
    C ≠ ∞ ∧ W ^ 2 ≤ r ∧ r ≤ 2 * Real.sqrt σsq * W ∧
    ((∀ k, ∀ᵐ ω ∂μ, ∀ x, R (n + k) ω x = Q (n + k) ω) →
      Θ =ᵐ[μ] (fun _ ↦ c) ∧ r = σsq ∧ W ^ 2 = r) := by
  intro V X Θ c Z Z' D r C σsq W
  have hs : 0 < a + n := by positivity
  have hm := mixture_of_rectangles hs (rectangles_of_beta hs hβ)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [hm]
  have hv : MemLp V 2 μ := memLp_feature_mean hiM
  have hx (k) : X k =ᵐ[μ] μ[V | ℱ k] :=
    feature_condExp (ℱ.le k) (hQ k) (hset k) hΦ (hiM.integrable (by norm_num))
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω)) := by
    filter_upwards [ae_all_iff.2 hx, tendsto_ae_condExp ℱ V] with ω he hω
    exact hω.congr (fun k ↦ (he k).symm)
  have hlim := feature_mean_square_limit ℱ (fun j ω ↦ ∫ y, Φ y ∂Q j ω) n Θ hv hx ht
  have hiQ (k) : ∀ᵐ ω ∂μ, Integrable Φ (Q (n + k) ω) := by
    have heq := restricted_mixture_eq (ℱ.le k) (hset k) Set.univ .univ
    rw [Measure.restrict_univ] at heq
    apply Measure.ae_integrable_of_integrable_comp
    rw [heq]
    exact hiM.integrable (by norm_num)
  have hΔ (k) : ∀ᵐ ω ∂μ,
      X (k + 1) ω - X k ω =
        (a + (n + k : ℕ) + 1)⁻¹ • ((∫ y, Φ y ∂R (n + k) ω (Y (n + k + 1) ω)) -
          ∫ y, Φ y ∂Q (n + k) ω) := by
    filter_upwards [hiQ k, hiQ (k + 1), hupdate k] with ω h₁ h₂ hu
    have hp : 1 ≤ a + (n + k : ℕ) + 1 := le_add_of_nonneg_left (by positivity)
    exact harmonic_feature_step (by positivity) (inv_le_one_of_one_le₀ hp) hu h₁ h₂
  obtain ⟨_, he, hcost, hfin, hw, hr⟩ := path_cost ℱ n ha Q R Y hΦ hi h₀ hQ hR hY hlaw hinv
    hset hΔ ht (variance_of_beta hs hβ hΦ hi)
  have hσ : (∫ ω, ‖Z' ω‖ ^ 2 ∂μ) = σsq := scaled_beta_variance ha n hβ hΦ hi
  have hvar : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = σsq - r := by
    have hc : r = (∫ ω, ‖Z' ω‖ ^ 2 ∂μ) - ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
      hcost.symm.trans (scaled_cost (iSup_le ℱ.le) hv he c n)
    rw [hc, hσ, sub_sub_cancel]
  refine ⟨hx, ht, hlim, hσ, hvar, hcost,
    hcost.symm.trans (conditional_trace_cost (iSup_le ℱ.le) hv he c n), hfin, hw, ?_, ?_⟩
  · rw [← hσ]
    exact hr
  intro hf
  have hz : Θ =ᵐ[μ] fun _ ↦ c := by
    refine frozen_limit (X := X) ?_ ?_ ht
    · filter_upwards [h₀] with ω hω
      simp only [X, c, Nat.add_zero, hω]
    intro k
    filter_upwards [hf k, hΔ k] with ω hω h
    rw [hω, sub_self, smul_zero] at h
    exact sub_eq_zero.mp h
  have hzero : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with ω hω
    simp [Z, hω]
  have heq : r = σsq := (sub_eq_zero.mp (hvar.symm.trans hzero)).symm
  have hz' : MemLp Z' 2 μ := (hv.sub (memLp_const c)).const_smul _
  have hz₀ : Z =ᵐ[μ] 0 := by
    filter_upwards [hz] with ω hω
    simp [Z, hω]
  have hpos : 0 ≤ σsq := hσ ▸ (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨hz, heq, ?_⟩
  unfold W C
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, quadraticTransportSq_zero hz' hz₀,
    hσ, ENNReal.toReal_ofReal hpos, heq]

end CovarianceLoss.HilbertCoupling
