import CovarianceLoss.PersistentCoverage.GlobalConsistency

















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace

universe u

section Criterion

variable {E : Type u} [MeasurableSpace E] [Finite E] [MeasurableSingletonClass E] [Nonempty E]
  (P : Measure E) [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def drift (Y : H → E → H) (x : H) : ℝ := 2 * ⟪x, ∫ y, Y x y ∂P⟫

 
noncomputable def secondOrder (Y : H → E → H) (x : H) : ℝ := 2 * ∫ y, ‖Y x y‖ ^ 2 ∂P

variable {P} {Y : H → E → H} {g : ℕ → ℝ} {V : ℝ}

omit [Nonempty E] in
theorem integral_norm_add_smul_sq [CompleteSpace H] (x : H) (c : ℝ) :
    ∫ y, ‖x + c • Y x y‖ ^ 2 ∂P = ‖x‖ ^ 2 + c * drift P Y x + c ^ 2 / 2 * secondOrder P Y x := by
  have h1 (y : E) : ‖x + c • Y x y‖ ^ 2 =
      ‖x‖ ^ 2 + (2 * c) * ⟪x, Y x y⟫ + c ^ 2 * ‖Y x y‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [h1]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_inner Integrable.of_finite, drift, secondOrder]
  ring



theorem ae_tendsto_zero_of_drift [CompleteSpace H] (hg : ∀ n, 0 ≤ g n) (hdiv : ¬ Summable g)
    (hsq : Summable fun n => g n ^ 2) (hV : ∀ x, secondOrder P Y x ≤ V)
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ x, ε ≤ ‖x‖ → drift P Y x ≤ -δ)
    {x : (n : ℕ) → (Fin n → E) → H}
    (hx : ∀ n z y, x (n + 1) (Fin.snoc (α := fun _ => E) z y) = x n z + g n • Y (x n z) y) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => x n (samplePrefix n ω)) atTop (𝓝 0) := by
  have hU0 (z : H) : drift P Y z ≤ 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [drift, inner_zero_left, mul_zero]
    · obtain ⟨δ, hδ, h⟩ := hU ‖z‖ (norm_pos_iff.2 hz)
      linarith [h z le_rfl]
  have hV0 : 0 ≤ V := le_trans (mul_nonneg two_pos.le (integral_nonneg fun y => sq_nonneg _)) (hV 0)
  have hbdd (n : ℕ) (f : (Fin n → E) → ℝ) : ∃ C, ∀ z, ‖f z‖ ≤ C := by
    have : Fintype E := Fintype.ofFinite E
    exact ⟨∑ z, ‖f z‖, fun z => single_le_sum (f := fun z => ‖f z‖) (fun _ _ => norm_nonneg _)
      (mem_univ z)⟩
  have hmeas (n : ℕ) (f : (Fin n → E) → ℝ) :
      StronglyMeasurable[prefixFiltration E n] fun ω : ℕ → E => f (samplePrefix n ω) :=
    (StronglyMeasurable.of_discrete (f := f)).comp_measurable (comap_measurable (samplePrefix n))
  have hint (n : ℕ) (f : (Fin n → E) → ℝ) :
      Integrable (fun ω : ℕ → E => f (samplePrefix n ω)) (Measure.infinitePi fun _ : ℕ => P) := by
    obtain ⟨C, hC⟩ := hbdd n f
    exact Integrable.of_bound ((hmeas n f).mono ((prefixFiltration E).le n)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _)
  have hS : IsAlmostSupermartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun n ω => ‖x n (samplePrefix n ω)‖ ^ 2)
      (fun n ω => g n * -drift P Y (x n (samplePrefix n ω))) fun n => g n ^ 2 / 2 * V :=
    { adapted := fun n => hmeas n fun z => ‖x n z‖ ^ 2
      integrable := fun n => hint n fun z => ‖x n z‖ ^ 2
      nonneg := fun n ω => sq_nonneg _
      measurable_loss := fun n =>
        ((hmeas n fun z => g n * -drift P Y (x n z)).mono ((prefixFiltration E).le n)).measurable
      integrable_loss := fun n => hint n fun z => g n * -drift P Y (x n z)
      loss_nonneg := fun n ω => mul_nonneg (hg n) (neg_nonneg.2 (hU0 _))
      error_nonneg := fun n => mul_nonneg (by positivity) hV0
      summable_error := (hsq.div_const 2).mul_right V
      condExp_le := fun n => by
        obtain ⟨C, hC⟩ : ∃ C, ∀ z y, ‖‖x n z + g n • Y (x n z) y‖ ^ 2‖ ≤ C := by
          have : Fintype E := Fintype.ofFinite E
          refine ⟨∑ q : (Fin n → E) × E, ‖‖x n q.1 + g n • Y (x n q.1) q.2‖ ^ 2‖, fun z y => ?_⟩
          exact single_le_sum (f := fun q : (Fin n → E) × E =>
            ‖‖x n q.1 + g n • Y (x n q.1) q.2‖ ^ 2‖) (fun _ _ => norm_nonneg _) (mem_univ (z, y))
        have h1 := condExp_prefix_next P (n := n)
          (g := fun z y => ‖x n z + g n • Y (x n z) y‖ ^ 2) StronglyMeasurable.of_discrete hC
        have h2 : (fun ω : ℕ → E => ‖x (n + 1) (samplePrefix (n + 1) ω)‖ ^ 2) = fun ω =>
            ‖x n (samplePrefix n ω) + g n • Y (x n (samplePrefix n ω)) (ω n)‖ ^ 2 :=
          funext fun ω => by rw [samplePrefix_succ, hx]
        rw [h2]
        filter_upwards [h1] with ω h3
        rw [h3, integral_norm_add_smul_sq]
        have h4 := mul_le_mul_of_nonneg_left (hV (x n (samplePrefix n ω)))
          (by positivity : 0 ≤ g n ^ 2 / 2)
        linarith }
  filter_upwards [hS.ae_exists_tendsto, hS.ae_summable_loss] with ω h1 h2
  obtain ⟨l, hl⟩ := h1
  have h3 : l = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (ge_of_tendsto' hl fun n => sq_nonneg _)
    obtain ⟨δ, hδ, hδU⟩ := hU √(l / 2) (Real.sqrt_pos.2 (half_pos hpos))
    refine not_eventually_le_of_summable_mul hg hdiv hδ h2 ?_
    filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hpos))] with n hn
    have h4 := hδU (x n (samplePrefix n ω)) (Real.sqrt_le_iff.2 ⟨norm_nonneg _, hn.le⟩)
    linarith
  rw [h3] at hl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h5 := (Real.continuous_sqrt.tendsto 0).comp hl
  rw [Real.sqrt_zero] at h5
  exact h5.congr fun n => Real.sqrt_sq (norm_nonneg _)

end Criterion

section Response

variable {E : Type u} [Fintype E] [DecidableEq E] {a : ℝ} (S : PersistentSmoother E)

open scoped Classical in


noncomputable def blumResponse (p : openSimplex E) (x : EuclideanSpace ℝ E) (y : E) :
    EuclideanSpace ℝ E :=
  if h : x + (p : EuclideanSpace ℝ E) ∈ openSimplex E then S.row ⟨_, h⟩ y - (x + p)
  else -((1 + ‖x‖)⁻¹ • x)

theorem blumResponse_sub (p q : openSimplex E) (y : E) :
    blumResponse S p ((q : EuclideanSpace ℝ E) - p) y = S.row q y - (q : EuclideanSpace ℝ E) := by
  have h1 : (q : EuclideanSpace ℝ E) - p + p = q := sub_add_cancel _ _
  have h2 : (q : EuclideanSpace ℝ E) - p + p ∈ openSimplex E := by rw [h1]; exact q.2
  rw [blumResponse, dite_eq_left h2]
  have h3 : (⟨(q : EuclideanSpace ℝ E) - p + p, h2⟩ : openSimplex E) = q := Subtype.ext h1
  rw [h3, h1]

theorem blumResponse_of_notMem (p : openSimplex E) {x : EuclideanSpace ℝ E}
    (h : x + (p : EuclideanSpace ℝ E) ∉ openSimplex E) (y : E) :
    blumResponse S p x y = -((1 + ‖x‖)⁻¹ • x) := by
  rw [blumResponse, dite_eq_right h]

theorem norm_blumResponse_le (p : openSimplex E) (x : EuclideanSpace ℝ E) (y : E) :
    ‖blumResponse S p x y‖ ≤ 2 := by
  by_cases h : x + (p : EuclideanSpace ℝ E) ∈ openSimplex E
  · have h1 := blumResponse_sub S p ⟨_, h⟩ y
    simp only [add_sub_cancel_right] at h1
    rw [h1]
    exact norm_increment_le S ⟨_, h⟩ y
  · have h1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
    rw [blumResponse_of_notMem S p h, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ h1]
    linarith [norm_nonneg x]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem drift_blumResponse_sub_le {p : openSimplex E} {κ₀ : ℝ} (h : IsRadiallyCoercive S p κ₀)
    (q : openSimplex E) :
    drift (vecLaw (p : EuclideanSpace ℝ E)) (blumResponse S p) ((q : EuclideanSpace ℝ E) - p) ≤
      -(2 * κ₀ * ‖(q : EuclideanSpace ℝ E) - p‖ ^ 2) := by
  rw [drift]
  simp only [blumResponse_sub]
  rw [inner_integral_increment]
  linarith [h q]

omit [MeasurableSingletonClass E] in
 
theorem drift_blumResponse_of_notMem {p : openSimplex E} {x : EuclideanSpace ℝ E}
    (h : x + (p : EuclideanSpace ℝ E) ∉ openSimplex E) :
    drift (vecLaw (p : EuclideanSpace ℝ E)) (blumResponse S p) x =
      -(2 * ‖x‖ ^ 2 / (1 + ‖x‖)) := by
  rw [drift]
  simp only [blumResponse_of_notMem S p h]
  rw [integral_const, probReal_univ, one_smul, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

 
theorem secondOrder_blumResponse_le (p : openSimplex E) (x : EuclideanSpace ℝ E) :
    secondOrder (vecLaw (p : EuclideanSpace ℝ E)) (blumResponse S p) x ≤ 8 := by
  have h1 : ∫ y, ‖blumResponse S p x y‖ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) ≤
      ∫ _, (4 : ℝ) ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
    refine integral_mono Integrable.of_finite (integrable_const _) fun y => ?_
    have h2 := norm_blumResponse_le S p x y
    have h3 := norm_nonneg (blumResponse S p x y)
    change _ ^ 2 ≤ (4 : ℝ)
    nlinarith
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [secondOrder]
  linarith

 
theorem exists_drift_blumResponse_le {p : openSimplex E} {κ₀ : ℝ} (hκ : 0 < κ₀)
    (h : IsRadiallyCoercive S p κ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, ε ≤ ‖x‖ →
      drift (vecLaw (p : EuclideanSpace ℝ E)) (blumResponse S p) x ≤ -δ := by
  refine ⟨min (2 * κ₀ * ε ^ 2) (2 * ε ^ 2 / (1 + ε)), by positivity, fun x hx => ?_⟩
  by_cases hmem : x + (p : EuclideanSpace ℝ E) ∈ openSimplex E
  · have h1 := drift_blumResponse_sub_le S h ⟨_, hmem⟩
    simp only [add_sub_cancel_right] at h1
    have h2 : 2 * κ₀ * ε ^ 2 ≤ 2 * κ₀ * ‖x‖ ^ 2 := by gcongr
    linarith [min_le_left (2 * κ₀ * ε ^ 2) (2 * ε ^ 2 / (1 + ε))]
  · rw [drift_blumResponse_of_notMem S hmem, neg_le_neg_iff]
    refine (min_le_right _ _).trans ?_
    have h1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
    rw [div_le_div_iff₀ (by positivity) h1]
    have h2 : ε ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
    nlinarith [mul_nonneg (mul_nonneg hε.le (norm_nonneg x)) (sub_nonneg.2 hx)]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in


theorem state_sub_snoc (ha : 0 < a) (q₀ p : openSimplex E) (n : ℕ) (z : Fin n → E) (y : E) :
    (S.state ha q₀ (n + 1) (Fin.snoc (α := fun _ => E) z y) : EuclideanSpace ℝ E) - p =
      ((S.state ha q₀ n z : EuclideanSpace ℝ E) - p) +
        (a + n + 1)⁻¹ • blumResponse S p ((S.state ha q₀ n z : EuclideanSpace ℝ E) - p) y := by
  rw [S.state_snoc, PersistentSmoother.step, blumResponse_sub]
  abel

 
theorem ae_tendsto_state_of_drift (ha : 0 < a) (q₀ p : openSimplex E) {κ₀ : ℝ} (hκ : 0 < κ₀)
    (h : IsRadiallyCoercive S p κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) := by
  have : Nonempty E := nonempty_of_openSimplex p
  filter_upwards [ae_tendsto_zero_of_drift (P := vecLaw (p : EuclideanSpace ℝ E))
    (Y := blumResponse S p) (g := fun n : ℕ => (a + n + 1)⁻¹) (V := 8)
    (fun n => by positivity) (not_summable_gain ha.le) (summable_gain_sq ha.le)
    (secondOrder_blumResponse_le S p) (fun ε hε => exists_drift_blumResponse_le S hκ h hε)
    (x := fun n z => (S.state ha q₀ n z : EuclideanSpace ℝ E) - p)
    (state_sub_snoc S ha q₀ p)] with ω h1
  rw [tendsto_subtype_rng]
  have h2 := h1.add_const (p : EuclideanSpace ℝ E)
  rw [zero_add] at h2
  exact h2.congr fun n => sub_add_cancel _ _




theorem gladyshev_conditions {p : openSimplex E} {κ₀ : ℝ} (hκ : 0 < κ₀)
    (h : IsRadiallyCoercive S p κ₀) :
    (∀ ε > 0, ∃ δ > 0, ∀ q : EuclideanSpace ℝ E, ε ≤ ‖q - p‖ →
      δ ≤ ⟪q - p, ∫ y, -blumResponse S p (q - p) y ∂(vecLaw (p : EuclideanSpace ℝ E))⟫) ∧
    ∀ q : EuclideanSpace ℝ E,
      ∫ y, ‖-blumResponse S p (q - p) y‖ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) ≤ 4 := by
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, h1⟩ := exists_drift_blumResponse_le S hκ h hε
    refine ⟨δ / 2, half_pos hδ, fun q hq => ?_⟩
    have h2 := h1 _ hq
    rw [drift] at h2
    rw [integral_neg, inner_neg_right]
    linarith
  · intro q
    have h1 := secondOrder_blumResponse_le S p (q - p)
    rw [secondOrder] at h1
    simp only [norm_neg]
    linarith

end Response

end CovarianceLoss.PersistentCoverage
