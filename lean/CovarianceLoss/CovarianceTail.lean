import CovarianceLoss.TraceNorm
import CovarianceLoss.DirectionalSeries

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H}

theorem kernelDeficit_traceNorm {K : Kernel E E} [IsMarkovKernel K] (hK : K ∘ₘ q = q)
    (hi : MemLp Φ 2 q) (c : H) :
    TraceNormLE (kernelDeficit q K Φ) (∫ x, ‖Φ x - c‖ ^ 2 ∂q) := by
  have ht := traceNormLE_of_positive (kernelDeficit_positive hK hi)
    (fun _ _ b ↦ kernelDeficit_trace b hK hi)
  have h : (fun _ ↦ ∫ y, Φ y ∂q) =ᵐ[q] q[Φ | ⊥] := by rw [condExp_bot]
  intro d u v hu hv
  refine ((ht d u v hu hv).trans (invariant_variance hK hi).2.2.2.2).trans ?_
  rw [featureVariance_eq hi, orthogonality_cost bot_le hi h c]
  exact sub_le_self _ (integral_nonneg fun _ ↦ sq_nonneg _)

theorem expected_kernelDeficit {Q : Kernel Ω E} [IsMarkovKernel Q] {R : Ω → Kernel E E}
    [∀ ω, IsMarkovKernel (R ω)] (hm : Q ∘ₘ μ = q) (hinv : ∀ᵐ ω ∂μ, R ω ∘ₘ Q ω = Q ω)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)
    (hiD : ∀ u v : H, Integrable (fun ω ↦ ⟪kernelDeficit (Q ω) (R ω) Φ u, v⟫) μ) :
    ∃ A : H →L[ℝ] H, (∀ u v, ⟪A u, v⟫ = ∫ ω, ⟪kernelDeficit (Q ω) (R ω) Φ u, v⟫ ∂μ) ∧
      TraceNormLE A (featureVariance q Φ) := by
  let c := ∫ x, Φ x ∂q
  have hi' : MemLp Φ 2 (Q ∘ₘ μ) := by rwa [hm]
  have hiQ : ∀ᵐ ω ∂μ, MemLp Φ 2 (Q ω) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi'.norm.integrable_sq] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hω
  have hc : Integrable (fun x ↦ ‖Φ x - c‖ ^ 2) (Q ∘ₘ μ) :=
    (hi'.sub (memLp_const c)).norm.integrable_sq
  have he := setIntegral_feature_mean hc Set.univ
  rw [Measure.restrict_univ, hm] at he
  rw [featureVariance_eq hi, ← he]
  apply weak_integral_trace_bound (integrable_feature_mean hc) _ hiD
  filter_upwards [hinv, hiQ] with ω hω hiω
  exact kernelDeficit_traceNorm hω hiω c

variable [StandardBorelSpace E] [Nonempty E] {M : Kernel Ω E} [IsMarkovKernel M]

theorem covariance_trace_norm (ℱ : Filtration ℕ m₀) (n : ℕ) {a : ℝ} (ha : 0 < a)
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
    let V := fun ω ↦ ∫ x, Φ x ∂M ω
    let Θ := μ[V | ⨆ k, ℱ k]
    let D := fun k ω ↦ kernelDeficit (Q (n + k) ω) (R (n + k) ω) Φ
    let t := a + n + 1
    let T := t⁻¹ • featureCovariance q Φ - featureCovariance μ Θ
    ∃ A : ℕ → H →L[ℝ] H, (∀ k u v, ⟪A k u, v⟫ = ∫ ω, ⟪D k ω u, v⟫ ∂μ) ∧
      (∀ k, TraceNormLE (A k) (featureVariance q Φ)) ∧
      let S := fun N ↦ ∑ k ∈ Finset.range N, ((t + k) * (t + k + 1))⁻¹ • A k
      (∀ N, TraceNormLE (T - S N) (featureVariance q Φ / (t + N))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, TraceNormLE (T - S N) ε := by
  intro V Θ D t T
  have hd := covariance_series ℱ n ha Q R Y hΦ hi h₀ hQ hR hY hlaw hinv hset hupdate hβ
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hmix (k) : Q (n + k) ∘ₘ μ = q := by
    have he := restricted_mixture_eq (ℱ.le k) (hset k) Set.univ .univ
    rw [Measure.restrict_univ, hm] at he
    exact he
  choose A he hA using fun k ↦ expected_kernelDeficit (hmix k) (hinv k) hΦ hi
    (fun u v ↦ (hd u v).1 k)
  have hs (x y : H) : HasSum (fun k : ℕ ↦ ⟪A k x, y⟫ / ((t + k) * (t + k + 1))) ⟪T x, y⟫ := by
    change HasSum _ ⟪t⁻¹ • featureCovariance q Φ x - featureCovariance μ Θ x, y⟫
    rw [inner_sub_left, real_inner_smul_left, ← div_eq_inv_mul]
    refine (hd x y).2.congr_fun fun k ↦ ?_
    rw [he]
    dsimp only [t]
    rw [Nat.cast_add]
    ring
  have hb : 0 ≤ featureVariance q Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have hr := traceNormLE_tail ht hb hA hs
  refine ⟨A, he, hA, hr, fun ε hε ↦ ?_⟩
  have ht' : Tendsto (fun N : ℕ ↦ t + N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun N : ℕ ↦ featureVariance q Φ / (t + N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht'
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with N hN
  exact fun d u v hu hv ↦ (hr N d u v hu hv).trans (le_of_lt hN)

end CovarianceLoss.HilbertCoupling
