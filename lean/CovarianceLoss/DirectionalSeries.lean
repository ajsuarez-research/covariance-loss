import CovarianceLoss.FeatureCovariance
import CovarianceLoss.HarmonicProjection

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {q : Measure E} [IsProbabilityMeasure q] {M : Kernel Ω E} [IsMarkovKernel M]
  {Φ : E → H}

theorem directional_series (ℱ : Filtration ℕ m₀) (n : ℕ) {a : ℝ} (ha : 0 < a)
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
    (hβ : BetaMarginals μ M q (a + n)) (u : H) :
    let V := fun ω ↦ ∫ x, Φ x ∂M ω
    let Θ := μ[V | ⨆ k, ℱ k]
    let D := fun k ω ↦ kernelDeficit (Q (n + k) ω) (R (n + k) ω) Φ
    (∀ k, Integrable (fun ω ↦ ⟪D k ω u, u⟫) μ) ∧
    HasSum (fun k : ℕ ↦ (∫ ω, ⟪D k ω u, u⟫ ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)))
      (⟪featureCovariance q Φ u, u⟫ / (a + n + 1) - ⟪featureCovariance μ Θ u, u⟫) := by
  intro V Θ D
  let f (x : E) := ⟪u, Φ x⟫
  let X (k : ℕ) (ω : Ω) := ∫ x, f x ∂Q (n + k) ω
  let B (k : ℕ) (ω : Ω) := ∫ x, ‖f x‖ ^ 2 ∂Q (n + k) ω
  let L (j : ℕ) (ω : Ω) := kernelLoss (Q j ω) (R j ω) f
  let T (ω : Ω) := ⟪u, Θ ω⟫
  let W (ω : Ω) := ∫ x, f x ∂M ω
  let c := ∫ x, f x ∂q
  have hf : StronglyMeasurable f := stronglyMeasurable_const.inner hΦ
  have hf₂ : MemLp f 2 q := hi.const_inner (𝕜 := ℝ) u
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [hm]
  have hfM : MemLp f 2 (M ∘ₘ μ) := by rwa [hm]
  have hv : MemLp V 2 μ := memLp_feature_mean hiM
  have hw : MemLp W 2 μ := memLp_feature_mean hfM
  have hΘ₂ : MemLp Θ 2 μ := hv.condExp (by norm_num)
  have ht₂ : MemLp T 2 μ := hΘ₂.const_inner (𝕜 := ℝ) u
  have hx (k) : X k =ᵐ[μ] μ[W | ℱ k] :=
    feature_condExp (ℱ.le k) (hQ k) (hset k) hf (hfM.integrable (by norm_num))
  have hb (k) : B k =ᵐ[μ] μ[fun ω ↦ ∫ x, ‖f x‖ ^ 2 ∂M ω | ℱ k] :=
    feature_condExp (ℱ.le k) (hQ k) (hset k) (hf.norm.pow 2) hfM.norm.integrable_sq
  have hiQ (k) : ∀ᵐ ω ∂μ, MemLp Φ 2 (Q (n + k) ω) := by
    have he := restricted_mixture_eq (ℱ.le k) (hset k) Set.univ .univ
    rw [Measure.restrict_univ] at he
    have hsq : Integrable (fun x ↦ ‖Φ x‖ ^ 2) (Q (n + k) ∘ₘ μ) := by
      rw [he]
      exact hiM.norm.integrable_sq
    filter_upwards [Measure.ae_integrable_of_integrable_comp hsq] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hω
  have hT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (T ω)) := by
    have ht := (harmonic_projection ℱ n ha Q R Y hΦ hi h₀ hQ hR hY hlaw hinv hset hupdate hβ).2.1
    filter_upwards [ht, ae_all_iff.2 hiQ] with ω hω hiω
    refine ((tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) hω).congr fun k ↦ ?_
    exact (integral_inner ((hiω k).integrable (by norm_num)) u).symm
  have hmean : (∫ ω, T ω ∂μ) = c := by
    have he := setIntegral_feature_mean (hiM.integrable (by norm_num)) Set.univ
    rw [Measure.restrict_univ, hm] at he
    unfold T c Θ f
    rw [integral_inner (𝕜 := ℝ) (hΘ₂.integrable (by norm_num)),
      integral_condExp (iSup_le ℱ.le), integral_inner (𝕜 := ℝ) (hi.integrable (by norm_num))]
    exact congrArg (fun z ↦ ⟪u, z⟫) he
  have hinit : X 0 =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [h₀] with ω hω
    simp only [X, c, Nat.add_zero, hω]
  have hd (k) : ∀ᵐ ω ∂μ, 0 ≤ L (n + k) ω := by
    filter_upwards [hinv k, hiQ k] with ω hω hiω
    exact (invariant_variance hω (hiω.const_inner (𝕜 := ℝ) u)).2.2.2.1
  have hde (k) : (fun ω ↦ ⟪D k ω u, u⟫) =ᵐ[μ] L (n + k) := by
    filter_upwards [hinv k, hiQ k] with ω hω hiω
    exact kernelDeficit_diagonal hω hiω u
  have hx₂ (k) : MemLp (X k) 2 μ := (hw.condExp (by norm_num)).ae_eq (hx k).symm
  have hstep (k) : μ[fun ω ↦ ‖X (k + 1) ω - X k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ (traceVariance (B k) (X k) ω - L (n + k) ω) / (a + (n + k : ℕ) + 1) ^ 2 := by
    have hu : ∀ᵐ ω ∂μ, (X (k + 1) - X k) ω =
        (a + (n + k : ℕ) + 1)⁻¹ • ((∫ y, f y ∂R (n + k) ω (Y (n + k + 1) ω)) -
          ∫ y, f y ∂Q (n + k) ω) := by
      filter_upwards [hiQ k, hiQ (k + 1), hupdate k] with ω h₁ h₂ h
      have hp : 1 ≤ a + (n + k : ℕ) + 1 := le_add_of_nonneg_left (by positivity)
      exact harmonic_feature_step (by positivity) (inv_le_one_of_one_le₀ hp) h
        ((h₁.const_inner (𝕜 := ℝ) u).integrable (by norm_num))
        ((h₂.const_inner (𝕜 := ℝ) u).integrable (by norm_num))
    have hi' : ∀ᵐ ω ∂μ, MemLp f 2 (Q (n + k) ω) :=
      (hiQ k).mono fun _ h ↦ h.const_inner (𝕜 := ℝ) u
    exact conditional_step_variance (ℱ.le k) (R (n + k)) _ (hQ k) (hR k) (hY k)
      (hlaw k) (hinv k) hf hi' ((hx₂ _).sub (hx₂ _)) hu
  constructor
  · intro k
    have hiB : Integrable (B k) μ := integrable_condExp.congr (hb k).symm
    have he := integrable_traceVariance hiB (hx₂ k)
    have hJ : Integrable (μ[fun ω ↦ ‖X (k + 1) ω - X k ω‖ ^ 2 | ℱ k]) μ :=
      integrable_condExp
    refine (he.sub (hJ.const_mul ((a + (n + k : ℕ) + 1) ^ 2))).congr ?_
    filter_upwards [hde k, hstep k] with ω hω hj
    simp only [Pi.sub_apply, hω, hj]
    rw [mul_div_cancel₀ _ (by positivity), sub_sub_cancel]
  · have hs := forward_trace_sum n ha c L hw hx hT hb hinit hd hstep
    have he : traceVariance (B 0) (X 0) =ᵐ[μ] fun _ ↦ featureVariance q f := by
      filter_upwards [h₀] with ω hω
      simp only [traceVariance, B, X, Nat.add_zero, hω, featureVariance]
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul] at hs
    rw [featureCovariance_diagonal hi, featureCovariance_diagonal hΘ₂, featureVariance_eq ht₂,
      hmean]
    exact hs.congr_fun fun k ↦ by rw [integral_congr_ae (hde k)]

theorem covariance_series (ℱ : Filtration ℕ m₀) (n : ℕ) {a : ℝ} (ha : 0 < a)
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
    (hβ : BetaMarginals μ M q (a + n)) (u v : H) :
    let V := fun ω ↦ ∫ x, Φ x ∂M ω
    let Θ := μ[V | ⨆ k, ℱ k]
    let D := fun k ω ↦ kernelDeficit (Q (n + k) ω) (R (n + k) ω) Φ
    (∀ k, Integrable (fun ω ↦ ⟪D k ω u, v⟫) μ) ∧
    HasSum (fun k : ℕ ↦ (∫ ω, ⟪D k ω u, v⟫ ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)))
      (⟪featureCovariance q Φ u, v⟫ / (a + n + 1) - ⟪featureCovariance μ Θ u, v⟫) := by
  intro V Θ D
  have hd := directional_series ℱ n ha Q R Y hΦ hi h₀ hQ hR hY hlaw hinv hset hupdate hβ
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [hm]
  have hiQ (k) : ∀ᵐ ω ∂μ, MemLp Φ 2 (Q (n + k) ω) := by
    have he := restricted_mixture_eq (ℱ.le k) (hset k) Set.univ .univ
    rw [Measure.restrict_univ] at he
    have hsq : Integrable (fun x ↦ ‖Φ x‖ ^ 2) (Q (n + k) ∘ₘ μ) := by
      rw [he]
      exact hiM.norm.integrable_sq
    filter_upwards [Measure.ae_integrable_of_integrable_comp hsq] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hω
  let F (k : ℕ) (w : H) := fun ω ↦ ⟪D k ω w, w⟫
  have hF (k w) : Integrable (F k w) μ := (hd w).1 k
  have hpair (k) : (fun ω ↦ ⟪D k ω u, v⟫) =ᵐ[μ]
      fun ω ↦ (F k (u + v) ω - F k u ω - F k v ω) / 2 := by
    filter_upwards [hinv k, hiQ k] with ω hω hiω
    exact real_polarize _ (kernelDeficit_positive hω hiω) u v
  have hj (k) : Integrable (fun ω ↦ F k (u + v) ω - F k u ω) μ :=
    (hF k (u + v)).sub (hF k u)
  constructor
  · intro k
    exact (((hj k).sub (hF k v)).div_const 2).congr (hpair k).symm
  · have hs := ((((hd (u + v)).2).sub (hd u).2).sub (hd v).2).div_const 2
    rw [real_polarize _ (featureCovariance_positive q Φ) u v,
      real_polarize _ (featureCovariance_positive μ Θ) u v]
    convert hs.congr_fun (g := fun k : ℕ ↦ (∫ ω, ⟪D k ω u, v⟫ ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))) (fun k ↦ ?_) using 1
    · dsimp only [Θ, V]
      ring
    · rw [integral_congr_ae (hpair k), integral_div, integral_sub (hj k) (hF k v),
        integral_sub (hF k (u + v)) (hF k u)]
      dsimp only [F, D]
      ring

end CovarianceLoss.HilbertCoupling
