import CovarianceLoss.KernelVariance
import CovarianceLoss.QuadraticTransport

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {q : Measure E} [IsProbabilityMeasure q] {M : Kernel Ω E} [IsMarkovKernel M]
  {Φ : E → H} {Θ : Ω → H}

theorem path_cost (ℱ : Filtration ℕ m₀) (n : ℕ) {a : ℝ} (ha : 0 < a)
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
      (∫ y, Φ y ∂Q (n + k + 1) ω) - (∫ y, Φ y ∂Q (n + k) ω) =
        (a + (n + k : ℕ) + 1)⁻¹ • ((∫ y, Φ y ∂R (n + k) ω (Y (n + k + 1) ω)) -
          ∫ y, Φ y ∂Q (n + k) ω))
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∫ y, Φ y ∂Q (n + k) ω) atTop (𝓝 (Θ ω)))
    (hvar : (∫ ω, ‖(∫ y, Φ y ∂M ω) - (∫ y, Φ y ∂q)‖ ^ 2 ∂μ) =
      featureVariance q Φ / (a + n + 1)) :
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let X := fun k ω ↦ ∫ y, Φ y ∂Q (n + k) ω
    let c := ∫ y, Φ y ∂q
    let Z := fun ω ↦ Real.sqrt n • (Θ ω - c)
    let Z' := fun ω ↦ Real.sqrt n • (V ω - c)
    let D := fun j ω ↦ kernelLoss (Q j ω) (R j ω) Φ
    let r := n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))
    let C := quadraticTransportSq (μ.map Z) (μ.map Z')
    let σ := Real.sqrt (∫ ω, ‖Z' ω‖ ^ 2 ∂μ)
    let W := Real.sqrt C.toReal
    (∀ k, X k =ᵐ[μ] μ[V | ℱ k]) ∧ Θ =ᵐ[μ] μ[V | ⨆ k, ℱ k] ∧
    (∫ ω, ‖Z ω - Z' ω‖ ^ 2 ∂μ) = r ∧ C ≠ ∞ ∧ W ^ 2 ≤ r ∧ r ≤ 2 * σ * W := by
  intro V X c Z Z' D r C σ W
  have hm : M ∘ₘ μ = q := by
    apply mixture_eq_of_mean
    intro A hA
    have he := hset 0 A hA
    rw [← integral_condExp (f := fun ω ↦ (M ω A).toReal) (ℱ.le 0),
      integral_congr_ae he.symm, Nat.add_zero]
    have hx : (fun ω ↦ (Q n ω A).toReal) =ᵐ[μ] fun _ ↦ (q A).toReal := by
      filter_upwards [h₀] with ω hω
      rw [hω]
    rw [integral_congr_ae hx]
    simp
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [hm]
  have hv : MemLp V 2 μ := memLp_feature_mean hiM
  have hx (k) : X k =ᵐ[μ] μ[V | ℱ k] :=
    feature_condExp (ℱ.le k) (hQ k) (hset k) hΦ (hiM.integrable (by norm_num))
  have he := terminal_feature ℱ Q n Θ hQ hset hΦ (hiM.integrable (by norm_num)) hΘ
  have hX (k) : MemLp (X k) 2 μ := (hv.condExp (by norm_num)).ae_eq (hx k).symm
  have h₂ (k) : ∀ᵐ ω ∂μ, MemLp Φ 2 (Q (n + k) ω) := by
    have heq := restricted_mixture_eq (ℱ.le k) (hset k) Set.univ .univ
    rw [Measure.restrict_univ] at heq
    have hu : MemLp Φ 2 (Q (n + k) ∘ₘ μ) := by rwa [heq]
    filter_upwards [Measure.ae_integrable_of_integrable_comp hu.norm.integrable_sq] with ω hω
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hω

  let B (k : ℕ) (ω : Ω) := ∫ y, ‖Φ y‖ ^ 2 ∂Q (n + k) ω
  have hb (k) : B k =ᵐ[μ] μ[fun ω ↦ ∫ y, ‖Φ y‖ ^ 2 ∂M ω | ℱ k] :=
    feature_condExp (ℱ.le k) (hQ k) (hset k) (hΦ.norm.pow 2) hiM.norm.integrable_sq
  have hinit : X 0 =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [h₀] with ω hω
    simp only [X, c, Nat.add_zero, hω]
  have hd (k) : ∀ᵐ ω ∂μ, 0 ≤ D (n + k) ω := by
    filter_upwards [hinv k, h₂ k] with ω hω hiω
    exact (invariant_variance hω hiω).2.2.2.1
  have hv₀ : (∫ ω, ‖V ω - c‖ ^ 2 ∂μ) =
      (∫ ω, traceVariance (B 0) (X 0) ω ∂μ) / (a + n + 1) := by
    have heq : traceVariance (B 0) (X 0) =ᵐ[μ] fun _ ↦ featureVariance q Φ := by
      filter_upwards [h₀] with ω hω
      simp only [traceVariance, B, X, Nat.add_zero, hω, featureVariance]
    rw [integral_congr_ae heq]
    simpa only [integral_const, probReal_univ, one_smul] using hvar
  have hcost : (∫ ω, ‖Z ω - Z' ω‖ ^ 2 ∂μ) = r := by
    refine forward_coupling_cost n ha c D hv hx hΘ hb hinit hd ?_ hv₀
    intro k
    have hup : ∀ᵐ ω ∂μ, (X (k + 1) - X k) ω =
        (a + (n + k : ℕ) + 1)⁻¹ • ((∫ y, Φ y ∂R (n + k) ω (Y (n + k + 1) ω)) -
          ∫ y, Φ y ∂Q (n + k) ω) := by
      simpa only [X, Nat.add_assoc, Pi.sub_apply] using hupdate k
    exact conditional_step_variance (ℱ.le k) (R (n + k)) _ (hQ k) (hR k) (hY k)
      (hlaw k) (hinv k) hΦ (h₂ k) ((hX (k + 1)).sub (hX k)) hup
  exact ⟨hx, he, hcost, scaled_transport (iSup_le ℱ.le) hv he c n r hcost⟩

end CovarianceLoss.HilbertCoupling
