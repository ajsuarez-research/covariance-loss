import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.PersistentCoverage.AlmostSupermartingale
import CovarianceLoss.SpectralCollapse.TangentRecursion













namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace

universe u

section Gains

variable {a : ℝ}

 
theorem not_summable_gain (ha : 0 ≤ a) : ¬ Summable fun n : ℕ => (a + n + 1)⁻¹ := by
  intro h
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 ?_)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.mul_left (a + 1))
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2 h1]
  nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]

 
theorem summable_gain_sq (ha : 0 ≤ a) : Summable fun n : ℕ => ((a + n + 1)⁻¹) ^ 2 := by
  have h1 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  rw [inv_pow]
  push_cast
  gcongr
  linarith

end Gains

section OneStep

variable {E : Type u} [Fintype E] [DecidableEq E] {a : ℝ} (S : PersistentSmoother E)

theorem norm_row_le_one (q : openSimplex E) (y : E) : ‖S.row q y‖ ≤ 1 := by
  refine (norm_le_l1 _).trans (le_of_eq ?_)
  rw [l1_apply, ← S.sum_row q y]
  exact sum_congr rfl fun i _ => abs_of_nonneg (S.row_nonneg q y i)

 
theorem norm_increment_le (q : openSimplex E) (y : E) :
    ‖S.row q y - (q : EuclideanSpace ℝ E)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_row_le_one S q y, norm_openSimplex_le_one q]

omit [DecidableEq E] in
 
theorem dotProduct_symmetricPart (K : Matrix E E ℝ) (v : E → ℝ) :
    v ⬝ᵥ (((1 / 2 : ℝ) • (K + Kᵀ)) *ᵥ v) = v ⬝ᵥ (Kᵀ *ᵥ v) := by
  have h1 : v ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (Kᵀ *ᵥ v) := by
    rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h1, smul_eq_mul]
  ring



def IsRadiallyCoercive (p : openSimplex E) (κ₀ : ℝ) : Prop :=
  ∀ q : openSimplex E, κ₀ * ‖(q : EuclideanSpace ℝ E) - p‖ ^ 2 ≤
    ((q : EuclideanSpace ℝ E) - p).ofLp ⬝ᵥ
      (((1 / 2 : ℝ) • (S.kernel q + (S.kernel q)ᵀ)) *ᵥ ((q : EuclideanSpace ℝ E) - p).ofLp)

 
def IsTangentCoercive (κ₀ : ℝ) : Prop :=
  ∀ (q : openSimplex E) (v : EuclideanSpace ℝ E), ∑ i, v i = 0 →
    2 * κ₀ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ ((S.kernel q + (S.kernel q)ᵀ) *ᵥ v.ofLp)

variable {S} in
theorem IsTangentCoercive.isRadiallyCoercive {κ₀ : ℝ} (h : IsTangentCoercive S κ₀)
    (p : openSimplex E) : IsRadiallyCoercive S p κ₀ := by
  intro q
  have h1 := h q ((q : EuclideanSpace ℝ E) - p) (sum_sub_openSimplex q p)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
theorem integral_row (q p : openSimplex E) :
    ∫ y, S.row q y ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ (p : EuclideanSpace ℝ E).ofLp) := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => (p.2.1 j).le]
  ext j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, transpose_apply]
  exact sum_congr rfl fun i _ => by rw [S.row_apply, mul_comm]

 
theorem integral_increment (q p : openSimplex E) :
    ∫ y, (S.row q y - (q : EuclideanSpace ℝ E)) ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      -WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ ((q : EuclideanSpace ℝ E) - p).ofLp) := by
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_row, integral_const,
    probReal_univ, one_smul]
  refine WithLp.ofLp_injective 2 ?_
  simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, mulVec_sub, S.invariant q, neg_sub]

 
theorem integral_increment_self (q : openSimplex E) :
    ∫ y, (S.row q y - (q : EuclideanSpace ℝ E)) ∂(vecLaw (q : EuclideanSpace ℝ E)) = 0 := by
  rw [integral_increment, sub_self]
  simp

 
theorem inner_integral_increment (q p : openSimplex E) :
    ⟪(q : EuclideanSpace ℝ E) - p,
      ∫ y, (S.row q y - (q : EuclideanSpace ℝ E)) ∂(vecLaw (p : EuclideanSpace ℝ E))⟫ =
      -(((q : EuclideanSpace ℝ E) - p).ofLp ⬝ᵥ
        (((1 / 2 : ℝ) • (S.kernel q + (S.kernel q)ᵀ)) *ᵥ ((q : EuclideanSpace ℝ E) - p).ofLp)) := by
  rw [integral_increment, inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_symmetricPart, dotProduct_comm]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem norm_step_sub_sq (n : ℕ) (q p : openSimplex E) (y : E) :
    ‖S.step a n q y - (p : EuclideanSpace ℝ E)‖ ^ 2 =
      ‖(q : EuclideanSpace ℝ E) - p‖ ^ 2 +
        2 * (a + n + 1)⁻¹ * ⟪(q : EuclideanSpace ℝ E) - p, S.row q y - (q : EuclideanSpace ℝ E)⟫ +
          ((a + n + 1)⁻¹) ^ 2 * ‖S.row q y - (q : EuclideanSpace ℝ E)‖ ^ 2 := by
  have h1 : S.step a n q y - (p : EuclideanSpace ℝ E) =
      ((q : EuclideanSpace ℝ E) - p) + (a + n + 1)⁻¹ • (S.row q y - (q : EuclideanSpace ℝ E)) := by
    rw [PersistentSmoother.step]
    abel
  rw [h1, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

 
theorem integral_norm_step_sub_sq (n : ℕ) (q p : openSimplex E) :
    ∫ y, ‖S.step a n q y - (p : EuclideanSpace ℝ E)‖ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      ‖(q : EuclideanSpace ℝ E) - p‖ ^ 2 +
        2 * (a + n + 1)⁻¹ * ⟪(q : EuclideanSpace ℝ E) - p,
          ∫ y, (S.row q y - (q : EuclideanSpace ℝ E)) ∂(vecLaw (p : EuclideanSpace ℝ E))⟫ +
          ((a + n + 1)⁻¹) ^ 2 * ∫ y, ‖S.row q y - (q : EuclideanSpace ℝ E)‖ ^ 2
            ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
  simp only [norm_step_sub_sq]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_inner Integrable.of_finite]

 
theorem integral_norm_step_sub_sq_le (ha : 0 < a) {κ₀ : ℝ} {p : openSimplex E}
    (h : IsRadiallyCoercive S p κ₀) (n : ℕ) (q : openSimplex E) :
    ∫ y, ‖S.step a n q y - (p : EuclideanSpace ℝ E)‖ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) ≤
      ‖(q : EuclideanSpace ℝ E) - p‖ ^ 2 -
        2 * κ₀ * (a + n + 1)⁻¹ * ‖(q : EuclideanSpace ℝ E) - p‖ ^ 2 +
          4 * ((a + n + 1)⁻¹) ^ 2 := by
  have h1 : (0 : ℝ) < (a + n + 1)⁻¹ := by positivity
  have h2 : ∫ y, ‖S.row q y - (q : EuclideanSpace ℝ E)‖ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) ≤
      4 := by
    calc _ ≤ ∫ _, (4 : ℝ) ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
          refine integral_mono Integrable.of_finite (integrable_const _) fun y => ?_
          have h3 := norm_increment_le S q y
          have h4 := norm_nonneg (S.row q y - (q : EuclideanSpace ℝ E))
          change _ ^ 2 ≤ (4 : ℝ)
          nlinarith
      _ = 4 := by rw [integral_const, probReal_univ, one_smul]
  rw [integral_norm_step_sub_sq, inner_integral_increment]
  have h3 := mul_le_mul_of_nonneg_left (h q) h1.le
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (a + n + 1 : ℝ)⁻¹)
  linarith

end OneStep

section Consistency

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)

 
noncomputable def sqError (n : ℕ) (ω : ℕ → E) : ℝ :=
  ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ^ 2

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem sqError_succ (n : ℕ) (ω : ℕ → E) :
    sqError S ha q₀ p (n + 1) ω =
      ‖S.step a n (S.state ha q₀ n (samplePrefix n ω)) (ω n) - (p : EuclideanSpace ℝ E)‖ ^ 2 := by
  rw [sqError, samplePrefix_succ, S.state_snoc]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem sqError_le (n : ℕ) (ω : ℕ → E) : sqError S ha q₀ p n ω ≤ 4 := by
  have h1 := norm_sub_le (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) p
  have h2 := norm_openSimplex_le_one (S.state ha q₀ n (samplePrefix n ω))
  have h3 := norm_openSimplex_le_one p
  have h4 := norm_nonneg ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)
  rw [sqError]
  nlinarith

theorem stronglyAdapted_sqError :
    StronglyAdapted (prefixFiltration E) (sqError S ha q₀ p) := fun n =>
  (StronglyMeasurable.of_discrete (f := fun x : Fin n → E =>
    ‖(S.state ha q₀ n x : EuclideanSpace ℝ E) - p‖ ^ 2)).comp_measurable
      (comap_measurable (samplePrefix n))

theorem integrable_sqError (n : ℕ) :
    Integrable (sqError S ha q₀ p n)
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) := by
  refine Integrable.of_bound
    ((stronglyAdapted_sqError S ha q₀ p n).mono ((prefixFiltration E).le n)).aestronglyMeasurable 4
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ sqError S ha q₀ p n ω from sq_nonneg _)]
  exact sqError_le S ha q₀ p n ω

 
theorem condExp_sqError (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))[sqError S ha q₀ p (n + 1) |
        prefixFiltration E n]
      =ᵐ[Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)]
      fun ω => ∫ y, ‖S.step a n (S.state ha q₀ n (samplePrefix n ω)) y -
        (p : EuclideanSpace ℝ E)‖ ^ 2 ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
  have : Nonempty E := nonempty_of_openSimplex p
  have h1 := condExp_prefix_next (vecLaw (p : EuclideanSpace ℝ E)) (n := n)
    (g := fun x y => ‖S.step a n (S.state ha q₀ n x) y - (p : EuclideanSpace ℝ E)‖ ^ 2)
    StronglyMeasurable.of_discrete (C := 4) fun x y => by
      have h2 := norm_openSimplex_le_one ⟨_, S.step_mem ha n (S.state ha q₀ n x) y⟩
      have h3 := norm_openSimplex_le_one p
      have h4 := norm_sub_le (S.step a n (S.state ha q₀ n x) y) (p : EuclideanSpace ℝ E)
      have h5 := norm_nonneg (S.step a n (S.state ha q₀ n x) y - (p : EuclideanSpace ℝ E))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖S.step a n (S.state ha q₀ n x) y‖ ≤ 1 at h2
      nlinarith
  have h2 : sqError S ha q₀ p (n + 1) = fun ω =>
      ‖S.step a n (S.state ha q₀ n (samplePrefix n ω)) (ω n) - (p : EuclideanSpace ℝ E)‖ ^ 2 :=
    funext fun ω => sqError_succ S ha q₀ p n ω
  rw [h2]
  exact h1

variable {κ₀ : ℝ}

 
theorem condExp_sqError_le (h : IsRadiallyCoercive S p κ₀) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))[sqError S ha q₀ p (n + 1) |
        prefixFiltration E n]
      ≤ᵐ[Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)]
      fun ω => sqError S ha q₀ p n ω - 2 * κ₀ * (a + n + 1)⁻¹ * sqError S ha q₀ p n ω +
        4 * ((a + n + 1)⁻¹) ^ 2 := by
  filter_upwards [condExp_sqError S ha q₀ p n] with ω h1
  rw [h1]
  exact integral_norm_step_sub_sq_le S ha h n _



theorem isAlmostSupermartingale_sqError (hκ : 0 ≤ κ₀) (h : IsRadiallyCoercive S p κ₀) :
    IsAlmostSupermartingale (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (prefixFiltration E) (sqError S ha q₀ p)
      (fun n ω => 2 * κ₀ * (a + n + 1)⁻¹ * sqError S ha q₀ p n ω)
      fun n => 4 * ((a + n + 1)⁻¹) ^ 2 where
  adapted := stronglyAdapted_sqError S ha q₀ p
  integrable := integrable_sqError S ha q₀ p
  nonneg n ω := sq_nonneg _
  measurable_loss n := (((stronglyAdapted_sqError S ha q₀ p n).mono
    ((prefixFiltration E).le n)).measurable).const_mul _
  integrable_loss n := (integrable_sqError S ha q₀ p n).const_mul _
  loss_nonneg n ω := mul_nonneg (by positivity) (sq_nonneg _)
  error_nonneg n := by positivity
  summable_error := (summable_gain_sq ha.le).mul_left 4
  condExp_le := condExp_sqError_le S ha q₀ p h

 
theorem remainder_gain (a : ℝ) (n : ℕ) :
    remainder (fun n => 4 * ((a + n + 1)⁻¹) ^ 2) n =
      4 * ∑' k : ℕ, ((a + ((n + 1 + k : ℕ) : ℝ)) ^ 2)⁻¹ := by
  rw [remainder, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [inv_pow]
  push_cast
  ring_nf

 
theorem tsum_gain_mul_integral_sqError_le (hκ : 0 ≤ κ₀) (h : IsRadiallyCoercive S p κ₀) :
    ∑' n : ℕ, 2 * κ₀ * (a + n + 1)⁻¹ * ∫ ω, sqError S ha q₀ p n ω
        ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) ≤
      ‖(q₀ : EuclideanSpace ℝ E) - p‖ ^ 2 + remainder (fun n => 4 * ((a + n + 1)⁻¹) ^ 2) 0 := by
  have h1 := (isAlmostSupermartingale_sqError S ha q₀ p hκ h).tsum_integral_loss_le
  simp only [integral_const_mul] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : (fun ω : ℕ → E => sqError S ha q₀ p 0 ω + remainder (fun n => 4 * ((a + n + 1)⁻¹) ^ 2) 0)
      = fun _ => ‖(q₀ : EuclideanSpace ℝ E) - p‖ ^ 2 +
        remainder (fun n => 4 * ((a + n + 1)⁻¹) ^ 2) 0 := rfl
  rw [h2, integral_const, probReal_univ, one_smul]

 
theorem ae_summable_gain_mul_sqError (hκ : 0 < κ₀) (h : IsRadiallyCoercive S p κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Summable fun n : ℕ => (a + n + 1)⁻¹ * sqError S ha q₀ p n ω := by
  filter_upwards [(isAlmostSupermartingale_sqError S ha q₀ p hκ.le h).ae_summable_loss] with ω h1
  refine (h1.mul_left (2 * κ₀)⁻¹).congr fun n => ?_
  have h2 : (2 * κ₀) ≠ 0 := by positivity
  field_simp




theorem ae_tendsto_state (hκ : 0 < κ₀) (h : IsRadiallyCoercive S p κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) := by
  have h1 : ¬ Summable fun n : ℕ => 2 * κ₀ * (a + n + 1)⁻¹ := fun hs =>
    not_summable_gain ha.le ((summable_mul_left_iff (by positivity : 2 * κ₀ ≠ 0)).1 hs)
  filter_upwards [(isAlmostSupermartingale_sqError S ha q₀ p hκ.le h).ae_tendsto_zero
    (fun n => by positivity) h1] with ω h2
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun n => Real.sqrt_sq (norm_nonneg _)

 
theorem ae_tendsto_state_of_tangent (hκ : 0 < κ₀) (h : IsTangentCoercive S κ₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => S.state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) :=
  ae_tendsto_state S ha q₀ p hκ (h.isRadiallyCoercive p)

end Consistency

end CovarianceLoss.PersistentCoverage
