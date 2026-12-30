import CovarianceLoss.GaussianInterval.MartingaleMoments
import Mathlib.Analysis.Complex.ExponentialBounds















namespace CovarianceLoss.Intervention

open MeasureTheory Filter Finset
open scoped Topology ENNReal InnerProductSpace

section Deterministic




structure BudgetRegime (a κ l θ : ℝ) (m : ℕ → ℝ) (n₀ : ℕ) : Prop where
  pos : 0 < a
  drift_nonneg : 0 ≤ κ
  share_nonneg : 0 ≤ θ
  share_lt_one : θ < 1
  slope : ∀ j, n₀ ≤ j → 2 * κ * (a + j + 1) ≤ l * (a + j)
  share : ∀ j, n₀ ≤ j → l * m j ≤ θ * (a + j)
  large : 2 ≤ (1 - θ) * (a + n₀)

variable {a κ l θ : ℝ} {m : ℕ → ℝ} {n₀ : ℕ}

namespace BudgetRegime

theorem mass_pos (h : BudgetRegime a κ l θ m n₀) (j : ℕ) : 0 < a + j := by
  have := h.pos
  positivity

theorem weight_nonneg (h : BudgetRegime a κ l θ m n₀) : 0 ≤ l := by
  have h1 := h.slope n₀ le_rfl
  have h2 := h.mass_pos n₀
  have h3 := h.drift_nonneg
  by_contra hc
  nlinarith [mul_nonneg h3 h2.le]

 
theorem exp_step (h : BudgetRegime a κ l θ m n₀) {j : ℕ} (hj : n₀ ≤ j) {S u : ℝ} (hu : 0 ≤ u)
    (hS : S ≤ m j) :
    Real.exp (-(l * (S + u) / (a + j + 1))) * (1 + κ * u / (a + j)) ^ 2 ≤
      Real.exp (θ / (a + j + 1)) * Real.exp (-(l * S / (a + j))) := by
  have hc := h.mass_pos j
  have hc1 : 0 < a + j + 1 := by linarith
  have h1 : (1 + κ * u / (a + j)) ^ 2 ≤ Real.exp (2 * (κ * u / (a + j))) := by
    rw [two_mul, Real.exp_add, ← pow_two]
    have h2 : 0 ≤ κ * u / (a + j) := div_nonneg (mul_nonneg h.drift_nonneg hu) hc.le
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (κ * u / (a + j))]) 2
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h3 : 2 * (κ * u / (a + j)) ≤ l * u / (a + j + 1) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hc hc1]
    nlinarith [mul_le_mul_of_nonneg_right (h.slope j hj) hu]
  have h4 : l * S / (a + j) - l * S / (a + j + 1) ≤ θ / (a + j + 1) := by
    have h5 : l * S / (a + j) - l * S / (a + j + 1) = l * S / ((a + j) * (a + j + 1)) := by
      field_simp
      ring
    rw [h5, div_le_div_iff₀ (by positivity) hc1]
    have h6 : l * S ≤ θ * (a + j) :=
      (mul_le_mul_of_nonneg_left hS h.weight_nonneg).trans (h.share j hj)
    nlinarith [mul_le_mul_of_nonneg_right h6 hc1.le]
  have h7 : l * (S + u) / (a + j + 1) = l * S / (a + j + 1) + l * u / (a + j + 1) := by ring
  rw [h7]
  linarith

 
theorem growth (h : BudgetRegime a κ l θ m n₀) {j : ℕ} (hj : n₀ ≤ j) :
    Real.exp (θ / (a + j + 1)) * (a + j) ≤ a + j + (1 + θ) / 2 := by
  have hc := h.mass_pos j
  have hc1 : 0 < a + j + 1 := by linarith
  have h0 := h.share_nonneg
  have h1 := h.share_lt_one
  have hjn : (n₀ : ℝ) ≤ j := by exact_mod_cast hj
  have hlarge : 2 ≤ (1 - θ) * (a + j) :=
    h.large.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  set x := θ / (a + j + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hc1]
    linarith
  have h2 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg hx0])
    linarith [(abs_le.mp this).2]
  have h3 : x * (a + j) ≤ θ := by
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hc1]
    nlinarith
  have h4 : x * (a + j + 1) = θ := by
    rw [hx, div_mul_cancel₀ _ hc1.ne']
  have h5 : x * 2 ≤ 1 - θ := by
    have h6 : 2 * θ ≤ (1 - θ) * (a + j + 1) := by nlinarith
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hc1]
    linarith
  calc Real.exp x * (a + j) ≤ (1 + x + x ^ 2) * (a + j) := mul_le_mul_of_nonneg_right h2 hc.le
    _ = a + j + x * (a + j) + x * (x * (a + j)) := by ring
    _ ≤ a + j + θ + x * θ := by
      linarith [mul_le_mul_of_nonneg_left h3 hx0]
    _ ≤ a + j + (1 + θ) / 2 := by nlinarith

 
theorem exp_share_le (h : BudgetRegime a κ l θ m n₀) {j : ℕ} (hj : n₀ ≤ j) {S : ℝ}
    (hS : S ≤ m j) : Real.exp (l * S / (a + j)) ≤ 3 := by
  have hc := h.mass_pos j
  have h1 : l * S / (a + j) ≤ 1 := by
    rw [div_le_one hc]
    have h6 : l * S ≤ θ * (a + j) :=
      (mul_le_mul_of_nonneg_left hS h.weight_nonneg).trans (h.share j hj)
    nlinarith [h.share_lt_one]
  exact (Real.exp_le_exp.2 h1).trans Real.exp_one_lt_three.le

theorem one_le_mass (h : BudgetRegime a κ l θ m n₀) : 2 ≤ a + n₀ := by
  have h1 := h.large
  have h2 := h.share_nonneg
  have h3 := h.mass_pos n₀
  nlinarith

end BudgetRegime




theorem exists_budgetRegime {ρ : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hρ : ρ < 1)
    (hm : ∀ᶠ n : ℕ in atTop, 2 * κ * m n ≤ ρ * (a + n)) :
    ∃ (l θ : ℝ) (n₀ : ℕ), BudgetRegime a κ l θ m n₀ := by
  set r := max ρ 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt hρ one_pos
  set ε := (1 - r) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 hm
  obtain ⟨n₂, h2⟩ := exists_nat_ge (2 / ε)
  have h3 : 2 ≤ ε * n₂ := by
    rw [div_le_iff₀ hε0] at h2
    linarith
  have h4 (j : ℕ) (hj : max n₁ n₂ ≤ j) : 2 ≤ ε * (a + j) := by
    have h5 : (n₂ : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans hj
    nlinarith [mul_le_mul_of_nonneg_left h5 hε0.le, mul_pos hε0 ha]
  refine ⟨2 * κ * (1 + ε), (1 + r) / 2, max n₁ n₂, ha, hκ, by linarith, by linarith,
    fun j hj => ?_, fun j hj => ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (h4 j hj) hκ]
  · have h5 := h1 j ((le_max_left _ _).trans hj)
    have h6 : 0 < a + j := by positivity
    have h7 : 2 * κ * m j ≤ r * (a + j) :=
      h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h6.le)
    have h8 : (1 + ε) * r ≤ (1 + r) / 2 := by nlinarith
    calc 2 * κ * (1 + ε) * m j = (1 + ε) * (2 * κ * m j) := by ring
      _ ≤ (1 + ε) * (r * (a + j)) := mul_le_mul_of_nonneg_left h7 (by linarith)
      _ = (1 + ε) * r * (a + j) := by ring
      _ ≤ (1 + r) / 2 * (a + j) := mul_le_mul_of_nonneg_right h8 h6.le
  · have h5 := h4 _ le_rfl
    have h6 : 1 - (1 + r) / 2 = ε := by
      rw [hε]
      ring
    rwa [h6]

end Deterministic

section Process

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

 
def spent (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, u i ω

omit m₀ in
theorem spent_zero (u : ℕ → Ω → ℝ) (ω : Ω) : spent u 0 ω = 0 := by
  simp [spent]

omit m₀ in
theorem spent_succ (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    spent u (n + 1) ω = spent u n ω + u n ω :=
  sum_range_succ _ _





structure BudgetedRecursion (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (a κ β : ℝ) (m : ℕ → ℝ)
    (u : ℕ → Ω → ℝ) (g ζ U : ℕ → Ω → H) : Prop where
  step : ∀ n ω, U (n + 1) ω = U n ω + g n ω + ζ n ω
  adapted : ∀ n, StronglyMeasurable[ℱ n] (U n)
  adapted_drift : ∀ n, StronglyMeasurable[ℱ n] (g n)
  adapted_weight : ∀ n, StronglyMeasurable[ℱ n] (u n)
  weight_nonneg : ∀ n ω, 0 ≤ u n ω
  weight_le_one : ∀ n ω, u n ω ≤ 1
  budget : ∀ n ω, spent u n ω ≤ m n
  drift_le : ∀ n ω, ‖g n ω‖ ≤ κ * u n ω / (a + n) * ‖U n ω‖
  noise_le : ∀ n, ∀ᵐ ω ∂μ, ‖ζ n ω‖ ≤ β
  centred : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0

 
theorem integral_inner_eq_zero [IsFiniteMeasure μ] [CompleteSpace H] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {G ζ : Ω → H} (hG : StronglyMeasurable[m] G) (hζ : Integrable ζ μ)
    (hi : Integrable (fun ω => ⟪G ω, ζ ω⟫_ℝ) μ) (h0 : μ[ζ | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪G ω, ζ ω⟫_ℝ ∂μ = 0 := by
  have hp : μ[fun ω => ⟪G ω, ζ ω⟫_ℝ | m] =ᵐ[μ] fun ω => ⟪G ω, μ[ζ | m] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hG hi hζ
  rw [← integral_condExp hm, integral_congr_ae hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with ω hω
  rw [hω]
  simp

namespace BudgetedRecursion

variable {ℱ : Filtration ℕ m₀} {a κ β : ℝ} {m : ℕ → ℝ} {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H}

theorem spent_nonneg (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) (ω : Ω) :
    0 ≤ spent u n ω :=
  sum_nonneg fun i _ => h.weight_nonneg i ω

theorem adapted_spent (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) {i n : ℕ} (hi : i ≤ n + 1) :
    StronglyMeasurable[ℱ n] (spent u i) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  exact (h.adapted_weight j).mono (ℱ.mono (by have := mem_range.mp hj; omega))

theorem aestronglyMeasurable (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) :
    AEStronglyMeasurable (U n) μ :=
  ((h.adapted n).mono (ℱ.le n)).aestronglyMeasurable

 
theorem adapted_position (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) :
    StronglyMeasurable[ℱ n] fun ω => U n ω + g n ω :=
  (h.adapted n).add (h.adapted_drift n)

theorem aestronglyMeasurable_noise (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) :
    AEStronglyMeasurable (ζ n) μ := by
  have h1 : ζ n = fun ω => U (n + 1) ω - (U n ω + g n ω) := by
    funext ω
    rw [h.step, add_sub_cancel_left]
  rw [h1]
  exact (h.aestronglyMeasurable (n + 1)).sub
    ((h.adapted_position n).mono (ℱ.le n)).aestronglyMeasurable

 
theorem norm_position_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) (ω : Ω) :
    ‖U n ω + g n ω‖ ≤ (1 + κ * u n ω / (a + n)) * ‖U n ω‖ := by
  linarith [norm_add_le (U n ω) (g n ω), h.drift_le n ω]

theorem memLp_position (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a) (hκ : 0 ≤ κ)
    {n : ℕ} {p : ℝ≥0∞} (hU : MemLp (U n) p μ) : MemLp (fun ω => U n ω + g n ω) p μ := by
  refine hU.of_le_mul (c := 1 + κ / (a + n))
    ((h.adapted_position n).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  refine (h.norm_position_le n ω).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : κ * u n ω / (a + n) ≤ κ / (a + n) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hκ (h.weight_le_one n ω)) (by positivity)
  linarith

variable [IsProbabilityMeasure μ]

theorem memLp_noise (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (ζ n) p μ :=
  MemLp.of_bound (h.aestronglyMeasurable_noise n) β (h.noise_le n)

 
theorem memLp (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a) (hκ : 0 ≤ κ) {p : ℝ≥0∞}
    (h0 : MemLp (U 0) p μ) (n : ℕ) : MemLp (U n) p μ := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h1 : U (n + 1) = fun ω => U n ω + g n ω + ζ n ω := funext (h.step n)
    rw [h1]
    exact (h.memLp_position ha hκ ih).add (h.memLp_noise n p)

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] in
theorem integrable_weight_sq {ρ : Ω → ℝ} (hρ : AEStronglyMeasurable ρ μ) (h0 : ∀ ω, 0 ≤ ρ ω)
    {R : ℝ} (hR : ∀ ω, ρ ω ≤ R) {V : Ω → H} (hV : MemLp V 2 μ) :
    Integrable (fun ω => ρ ω * ‖V ω‖ ^ 2) μ :=
  hV.norm.integrable_sq.bdd_mul hρ (c := R) (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]
    exact hR ω)

 
theorem integral_weight_sq_succ_le [CompleteSpace H] (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (ha : 0 < a) (hκ : 0 ≤ κ) {n : ℕ} (hU : MemLp (U n) 2 μ) {ρ : Ω → ℝ}
    (hρ : StronglyMeasurable[ℱ n] ρ) (h0 : ∀ ω, 0 ≤ ρ ω) {R : ℝ} (hR : ∀ ω, ρ ω ≤ R) :
    ∫ ω, ρ ω * ‖U (n + 1) ω‖ ^ 2 ∂μ ≤
      ∫ ω, ρ ω * (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2 ∂μ + β ^ 2 * ∫ ω, ρ ω ∂μ := by
  have hc : 0 < a + n := by positivity
  have hA := h.memLp_position ha hκ hU
  have hζ := h.memLp_noise n 2
  have hρ' := (hρ.mono (ℱ.le n)).aestronglyMeasurable (μ := μ)
  have hρi : Integrable ρ μ := Integrable.of_bound hρ' R (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]
    exact hR ω)
  have hx (ω : Ω) : 0 ≤ κ * u n ω / (a + n) ∧ κ * u n ω / (a + n) ≤ κ / (a + n) :=
    ⟨div_nonneg (mul_nonneg hκ (h.weight_nonneg n ω)) hc.le,
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hκ (h.weight_le_one n ω)) hc.le⟩
  have hρA : MemLp (fun ω => ρ ω • (U n ω + g n ω)) 2 μ := by
    refine hA.of_le_mul (c := R) ((hρ.smul (h.adapted_position n)).mono (ℱ.le n)
      ).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_smul, Real.norm_of_nonneg (h0 ω)]
    exact mul_le_mul_of_nonneg_right (hR ω) (norm_nonneg _)
  have hin := GaussianInterval.integrable_inner_of_memLp hρA hζ
  have horth : ∫ ω, ⟪ρ ω • (U n ω + g n ω), ζ n ω⟫_ℝ ∂μ = 0 :=
    integral_inner_eq_zero (ℱ.le n) (hρ.smul (h.adapted_position n))
      (hζ.integrable (by norm_num)) hin (h.centred n)
  have hw : StronglyMeasurable[ℱ n] fun ω => ρ ω * (1 + κ * u n ω / (a + n)) ^ 2 := by
    have h1 : (fun ω => ρ ω * (1 + κ * u n ω / (a + n)) ^ 2) =
        fun ω => ρ ω * (1 + κ / (a + n) * u n ω) ^ 2 := by
      funext ω
      ring
    rw [h1]
    exact hρ.mul ((stronglyMeasurable_const.add ((h.adapted_weight n).const_mul _)).pow 2)
  have hi1 : Integrable (fun ω => ρ ω * (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2) μ := by
    refine integrable_weight_sq (hw.mono (ℱ.le n)).aestronglyMeasurable
      (fun ω => mul_nonneg (h0 ω) (sq_nonneg _)) (R := R * (1 + κ / (a + n)) ^ 2) (fun ω => ?_) hU
    exact mul_le_mul (hR ω) (pow_le_pow_left₀ (by linarith [(hx ω).1]) (by linarith [(hx ω).2]) 2)
      (sq_nonneg _) ((h0 ω).trans (hR ω))
  have hU1 : MemLp (U (n + 1)) 2 μ := by
    have h1 : U (n + 1) = fun ω => U n ω + g n ω + ζ n ω := funext (h.step n)
    rw [h1]
    exact hA.add hζ
  have hle : ∫ ω, ρ ω * ‖U (n + 1) ω‖ ^ 2 ∂μ ≤
      ∫ ω, (ρ ω * (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2 +
        2 * ⟪ρ ω • (U n ω + g n ω), ζ n ω⟫_ℝ + β ^ 2 * ρ ω) ∂μ := by
    refine integral_mono_ae (integrable_weight_sq hρ' h0 hR hU1)
      ((hi1.add (hin.const_mul 2)).add (hρi.const_mul _)) ?_
    filter_upwards [h.noise_le n] with ω hω
    have h1 : ‖U n ω + g n ω‖ ^ 2 ≤ (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_position_le n ω) 2
    have h2 : ‖ζ n ω‖ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
    rw [h.step, norm_add_sq_real, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left h1 (h0 ω), mul_le_mul_of_nonneg_left h2 (h0 ω)]
  have hi2 : Integrable (fun ω => ρ ω * (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2 +
      2 * ⟪ρ ω • (U n ω + g n ω), ζ n ω⟫_ℝ) μ := hi1.add (hin.const_mul 2)
  refine hle.trans_eq ?_
  rw [integral_add hi2 (hρi.const_mul _), integral_add hi1 (hin.const_mul 2), integral_const_mul,
    integral_const_mul, horth, mul_zero, add_zero]

 
noncomputable def budgetWeight (l a : ℝ) (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-(l * spent u n ω / (a + n)))

omit [IsProbabilityMeasure μ] in
theorem budgetWeight_le_one (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a) {l : ℝ}
    (hl : 0 ≤ l) (n : ℕ) (ω : Ω) : budgetWeight l a u n ω ≤ 1 := by
  rw [budgetWeight, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (mul_nonneg hl (h.spent_nonneg n ω)) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem adapted_budgetWeight (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (l : ℝ) {i n : ℕ}
    (hi : i ≤ n + 1) : StronglyMeasurable[ℱ n] (budgetWeight l a u i) := by
  have h1 : budgetWeight l a u i = fun ω => Real.exp (-(l / (a + i)) * spent u i ω) := by
    funext ω
    rw [budgetWeight]
    congr 1
    ring
  rw [h1]
  exact Real.continuous_exp.comp_stronglyMeasurable ((h.adapted_spent hi).const_mul _)



theorem weighted_second_moment_le [CompleteSpace H] {l θ C : ℝ} {n₀ : ℕ}
    (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (hr : BudgetRegime a κ l θ m n₀)
    (h0 : MemLp (U 0) 2 μ) (hstart : ∫ ω, ‖U n₀ ω‖ ^ 2 ∂μ ≤ C * (a + n₀))
    (hβ : 2 * β ^ 2 ≤ (1 - θ) * C) {n : ℕ} (hn : n₀ ≤ n) :
    ∫ ω, budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ ≤ C * (a + n) := by
  have hl := hr.weight_nonneg
  have ha := hr.pos
  have hκ := hr.drift_nonneg
  have hC : 0 ≤ C := by
    have h1 := hr.share_lt_one
    by_contra hc
    nlinarith [sq_nonneg β]
  have hU (j : ℕ) : MemLp (U j) 2 μ := h.memLp ha hκ h0 j
  have hw0 (j : ℕ) (ω : Ω) : 0 ≤ budgetWeight l a u j ω := (Real.exp_pos _).le
  have hw1 (j : ℕ) (ω : Ω) := h.budgetWeight_le_one ha hl j ω
  have hwm (j : ℕ) : AEStronglyMeasurable (budgetWeight l a u j) μ :=
    ((h.adapted_budgetWeight l (Nat.le_succ j)).mono (ℱ.le j)).aestronglyMeasurable
  have hwi (j : ℕ) := integrable_weight_sq (hwm j) (hw0 j) (hw1 j) (hU j)
  induction n, hn using Nat.le_induction with
  | base =>
    refine le_trans (integral_mono (hwi n₀) (hU n₀).norm.integrable_sq fun ω => ?_) hstart
    exact mul_le_of_le_one_left (sq_nonneg _) (hw1 n₀ ω)
  | succ n hn ih =>
    have h1 := h.integral_weight_sq_succ_le ha hκ (hU n) (h.adapted_budgetWeight l le_rfl)
      (hw0 (n + 1)) (hw1 (n + 1))
    have h2 : ∫ ω, budgetWeight l a u (n + 1) ω ∂μ ≤ 1 := by
      have h3 := integral_mono (Integrable.of_bound (hwm (n + 1)) 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hw0 _ ω)]
        exact hw1 _ ω)) (integrable_const (1 : ℝ)) (hw1 (n + 1))
      simpa using h3
    have h4 (ω : Ω) : budgetWeight l a u (n + 1) ω * (1 + κ * u n ω / (a + n)) ^ 2 ≤
        Real.exp (θ / (a + n + 1)) * budgetWeight l a u n ω := by
      have h5 := hr.exp_step hn (h.weight_nonneg n ω) (h.budget n ω)
      rw [budgetWeight, budgetWeight, spent_succ, Nat.cast_succ, ← add_assoc]
      exact h5
    have h6 : ∫ ω, budgetWeight l a u (n + 1) ω * (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2 ∂μ ≤
        Real.exp (θ / (a + n + 1)) * ∫ ω, budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) ((hwi n).const_mul _)
        (ae_of_all _ fun ω => ?_)
      · exact mul_nonneg (mul_nonneg (hw0 _ ω) (sq_nonneg _)) (sq_nonneg _)
      · beta_reduce
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h4 ω) (sq_nonneg _)
    have h7 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (θ / (a + n + 1))).le
    have h8 := mul_le_mul_of_nonneg_left (hr.growth hn) hC
    have h9 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
    push_cast
    linarith

end BudgetedRecursion

end Process

end CovarianceLoss.Intervention
