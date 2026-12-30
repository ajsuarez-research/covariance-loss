import CovarianceLoss.GaussianInterval.PositiveLimits
import CovarianceLoss.GaussianInterval.RealizedCovariance






















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open scoped ENNReal NNReal Topology

universe u

section CovarianceMatrix

variable {E ι : Type*} [MeasurableSpace E]

 
noncomputable def covMatrix (f : ι → E → ℝ) (q : Measure E) : Matrix ι ι ℝ :=
  of fun i j => cov[f i, f j; q]

variable [Fintype ι] {f : ι → E → ℝ} {q : Measure E} [IsProbabilityMeasure q]

 
theorem dotProduct_covMatrix (hf : ∀ i, MemLp (f i) 2 q) (u : ι → ℝ) :
    u ⬝ᵥ (covMatrix f q *ᵥ u) = Var[fun z => u ⬝ᵥ fun i => f i z; q] := by
  have h1 (i : ι) : MemLp (fun z => u i * f i z) 2 q := (hf i).const_mul (u i)
  have h2 : (fun z => u ⬝ᵥ fun i => f i z) = ∑ i, fun z => u i * f i z := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [h2, ← covariance_self (memLp_finsetSum' _ fun i _ => h1 i).aestronglyMeasurable.aemeasurable,
    covariance_sum_sum h1 h1]
  simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, mulVec, covMatrix,
    of_apply, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ι] in
theorem covMatrix_comm (f : ι → E → ℝ) (q : Measure E) (i j : ι) :
    covMatrix f q i j = covMatrix f q j i := by
  rw [covMatrix, of_apply, of_apply, covariance_comm]



theorem sq_mul_measureReal_le_variance {g : E → ℝ} (hg : MemLp g 2 q) {A : Set E}
    (hA : MeasurableSet A) {c η : ℝ} (h : ∀ z ∈ A, η ≤ |g z - c|) :
    max (η - |∫ z, g z ∂q - c|) 0 ^ 2 * q.real A ≤ Var[g; q] := by
  rw [variance_eq_integral hg.aestronglyMeasurable.aemeasurable]
  obtain ⟨d, hd⟩ : ∃ d, d = max (η - |∫ z, g z ∂q - c|) 0 := ⟨_, rfl⟩
  have h1 : d ^ 2 * q.real A = ∫ z, A.indicator (fun _ => d ^ 2) z ∂q := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
  rw [← hd, h1]
  refine integral_mono ((integrable_const _).indicator hA)
    (hg.sub (memLp_const _)).integrable_sq fun z => ?_
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz]
    have h2 : d ≤ |g z - ∫ z, g z ∂q| := by
      rw [hd]
      exact max_le (by linarith [h z hz, abs_sub_le (g z) (∫ z, g z ∂q) c]) (abs_nonneg _)
    have h3 : 0 ≤ d := hd ▸ le_max_right _ _
    change d ^ 2 ≤ (g z - ∫ z, g z ∂q) ^ 2
    rw [← sq_abs (g z - _)]
    exact pow_le_pow_left₀ h3 h2 2
  · rw [Set.indicator_of_notMem hz]
    exact sq_nonneg _



theorem exists_basis_pos {F : E → ι → ℝ} {u : ι → ℝ} {c : ℝ} (h : ¬∀ᵐ z ∂q, u ⬝ᵥ F z = c) :
    ∃ b ∈ TopologicalSpace.countableBasis (ι → ℝ), ∃ η : ℝ, 0 < η ∧
      (∀ v ∈ b, η ≤ |u ⬝ᵥ v - c|) ∧ 0 < q.real (F ⁻¹' b) := by
  by_contra! hcon
  apply h
  have h1 (m : ℕ) : q (F ⁻¹' {v | ((m : ℝ) + 1)⁻¹ < |u ⬝ᵥ v - c|}) = 0 := by
    have ho : IsOpen {v : ι → ℝ | ((m : ℝ) + 1)⁻¹ < |u ⬝ᵥ v - c|} :=
      isOpen_lt continuous_const (by fun_prop)
    rw [(TopologicalSpace.isBasis_countableBasis _).open_eq_sUnion' ho, Set.preimage_sUnion]
    refine (measure_biUnion_null_iff ((TopologicalSpace.countable_countableBasis _).mono
      (Set.sep_subset _ _))).2 fun b hb => ?_
    have h2 := hcon b hb.1 (((m : ℝ) + 1)⁻¹) (by positivity) fun v hv => (hb.2 hv).le
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h2 measureReal_nonneg)
  filter_upwards [ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (h1 m)] with z hz
  by_contra h3
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 h3))
  refine hz m ?_
  rw [one_div] at hm
  exact hm

end CovarianceMatrix

namespace StepPath

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (n : ℕ) (x : Fin n → E)

section Weights

omit [MeasurableSpace E] in


theorem tail_le_prod {a : ℝ} {n : ℕ} (han : 0 < a + n) (hw : ∀ i, w i ≤ (a + i + 1)⁻¹) :
    (∀ k, w (n + k) < 1) ∧ (Summable fun k => w (n + k) ^ 2) ∧
      ∀ k, ∑' i, w (n + (k + i)) ^ 2 ≤ (a + n)⁻¹ * ∏ i ∈ range k, (1 - w (n + i)) := by
  have h1 (k : ℕ) : w (n + k) ≤ (a + n + k + 1)⁻¹ := by
    have h2 := hw (n + k)
    push_cast at h2
    rwa [← add_assoc] at h2
  have hsq (k i : ℕ) : w (n + (k + i)) ^ 2 ≤ ((a + n + k + i + 1) ^ 2)⁻¹ := by
    have h2 := pow_le_pow_left₀ (w.nonneg _) (h1 (k + i)) 2
    have h3 : a + n + ((k + i : ℕ) : ℝ) + 1 = a + n + k + i + 1 := by
      push_cast
      ring
    rwa [inv_pow, h3] at h2
  have hsum (k : ℕ) := tsum_inv_sq_bounds (b := a + n + k) (by positivity)
  have hs (k : ℕ) : Summable fun i => w (n + (k + i)) ^ 2 :=
    (hsum k).1.of_nonneg_of_le (fun _ => sq_nonneg _) (hsq k)
  have hprod (k : ℕ) : (a + n) * (a + n + k)⁻¹ ≤ ∏ i ∈ range k, (1 - w (n + i)) := by
    induction k with
    | zero =>
      rw [prod_range_zero, Nat.cast_zero, add_zero, mul_inv_cancel₀ han.ne']
    | succ k ih =>
      have h2 : (0 : ℝ) < a + n + k := by positivity
      have h3 : (a + n) * (a + n + (k + 1 : ℕ))⁻¹ =
          (a + n) * (a + n + k)⁻¹ * (1 - (a + n + k + 1)⁻¹) := by
        push_cast
        have h4 : a + n + k + 1 ≠ 0 := by positivity
        have h5 : a + n + (k + 1) ≠ 0 := by positivity
        field_simp
        ring
      rw [h3, prod_range_succ]
      refine mul_le_mul ih (by linarith [h1 k]) (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith)))
        (le_trans (by positivity) ih)
  refine ⟨fun k => (h1 k).trans_lt (inv_lt_one_of_one_lt₀ ?_), ?_, fun k => ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · exact (hs 0).congr fun i => by rw [zero_add]
  · calc ∑' i, w (n + (k + i)) ^ 2 ≤ ∑' i : ℕ, ((a + n + k + i + 1) ^ 2)⁻¹ :=
          (hs k).tsum_le_tsum (hsq k) (hsum k).1
      _ ≤ (a + n + k)⁻¹ := (hsum k).2.2
      _ = (a + n)⁻¹ * ((a + n) * (a + n + k)⁻¹) := by rw [inv_mul_cancel_left₀ han.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod k) (by positivity)

end Weights

section Limits

variable {f : E → ℝ} {B C : ℝ}

 
theorem condExp_increment_sq (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (k : ℕ) :
    (w.continuationLaw Q₀ n x)[fun y =>
      (w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y) ^ 2 | futureFiltration E x k]
        =ᵐ[w.continuationLaw Q₀ n x] fun y => w (n + k) ^ 2 * w.varPath Q₀ f n x k y := by
  have hv : StronglyMeasurable[futureFiltration E x k] (w.varPath Q₀ f n x k) :=
    w.stronglyMeasurable_varPath Q₀ n x hf k
  have hvi : Integrable (w.varPath Q₀ f n x k) (w.continuationLaw Q₀ n x) :=
    Integrable.of_bound (hv.mono ((futureFiltration E x).le k)).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (w.varPath_mem Q₀ n x hf hB k y).1]
        exact (w.varPath_mem Q₀ n x hf hB k y).2)
  have hmi := (w.memLp_meanPath Q₀ n x (StepWeights.memLp_of_bound hf hB) k)
  have hfi : MemLp (fun y : ℕ → E => f (y k)) 2 (w.continuationLaw Q₀ n x) :=
    MemLp.of_bound (hf.comp (measurable_pi_apply k)).aestronglyMeasurable B
      (ae_of_all _ fun y => hB (y k))
  have hi : Integrable (fun y : ℕ → E => (f (y k) - w.meanPath Q₀ f n x k y) ^ 2 -
      w.varPath Q₀ f n x k y) (w.continuationLaw Q₀ n x) :=
    (hfi.sub hmi).integrable_sq.sub hvi
  have h1 : (fun y => (w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y) ^ 2) =
      w (n + k) ^ 2 • ((fun y : ℕ → E => (f (y k) - w.meanPath Q₀ f n x k y) ^ 2 -
        w.varPath Q₀ f n x k y) + w.varPath Q₀ f n x k) := by
    funext y
    rw [w.meanPath_succ_of_bound Q₀ n x hf hB, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h1]
  have h2 := condExp_smul (μ := w.continuationLaw Q₀ n x) (w (n + k) ^ 2)
    ((fun y : ℕ → E => (f (y k) - w.meanPath Q₀ f n x k y) ^ 2 - w.varPath Q₀ f n x k y) +
      w.varPath Q₀ f n x k) (futureFiltration E x k)
  have h3 := condExp_add hi hvi (futureFiltration E x k)
  have h4 := condExp_of_stronglyMeasurable ((futureFiltration E x).le k) hv hvi
  filter_upwards [h2, h3, w.condExp_innovation_sq Q₀ n x hf hB k] with y e2 e3 e4
  rw [e2, Pi.smul_apply, e3, Pi.add_apply, e4, h4, Pi.zero_apply, zero_add, smul_eq_mul]




theorem ae_exists_pos_limit_mass {A : Set E} (hA : MeasurableSet A)
    (h0 : 0 < (w.opinion Q₀ n x).real A) (h1 : ∀ k, w (n + k) < 1)
    (hs : Summable fun k => w (n + k) ^ 2)
    (hC : ∀ k, ∑' i, w (n + (k + i)) ^ 2 ≤ C * ∏ i ∈ range k, (1 - w (n + i))) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ p, 0 < p ∧
      Tendsto (fun k => (w.forecast Q₀ n x k y).real A) atTop (𝓝 p) := by
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = A.indicator fun _ => 1 := ⟨_, rfl⟩
  have hgm : Measurable g := hg ▸ measurable_const.indicator hA
  have hg0 (z : E) : 0 ≤ g z ∧ g z ≤ 1 := by
    rw [hg]
    by_cases hz : z ∈ A <;> simp [hz]
  have hB (z : E) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (hg0 z).1]
    exact (hg0 z).2
  have hm (k : ℕ) (y : ℕ → E) :
      w.meanPath Q₀ g n x k y = (w.forecast Q₀ n x k y).real A := by
    rw [StepWeights.meanPath, hg, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have hprod (k : ℕ) : 0 < ∏ i ∈ range k, (1 - w (n + i)) :=
    prod_pos fun i _ => sub_pos.2 (h1 i)
  have hlow (k : ℕ) (y : ℕ → E) : (∏ i ∈ range k, (1 - w (n + i))) * (w.opinion Q₀ n x).real A ≤
      w.meanPath Q₀ g n x k y := by
    induction k with
    | zero =>
      rw [prod_range_zero, one_mul, hm, StepWeights.forecast_zero]
    | succ k ih =>
      have h2 := w.meanPath_succ_of_bound Q₀ n x hgm hB k y
      have h3 : (1 - w (n + k)) * w.meanPath Q₀ g n x k y ≤ w.meanPath Q₀ g n x (k + 1) y := by
        have h4 := mul_nonneg (w.nonneg (n + k)) (hg0 (y k)).1
        linarith
      rw [prod_range_succ]
      calc (∏ i ∈ range k, (1 - w (n + i))) * (1 - w (n + k)) * (w.opinion Q₀ n x).real A
          = (1 - w (n + k)) * ((∏ i ∈ range k, (1 - w (n + i))) *
              (w.opinion Q₀ n x).real A) := by ring
        _ ≤ (1 - w (n + k)) * w.meanPath Q₀ g n x k y :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 k).le)
        _ ≤ _ := h3
  obtain ⟨θ, V, hθ, -⟩ := exists_limits w Q₀ n x hgm hB
  have hpos : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), 0 < θ y := by
    refine ae_limit_pos (M := w.meanPath Q₀ g n x) (s := fun k => w (n + k) ^ 2)
      (r := fun k => (∏ i ∈ range k, (1 - w (n + i))) * (w.opinion Q₀ n x).real A) (B := 1)
      (C := C / (w.opinion Q₀ n x).real A)
      (w.martingale_meanPath Q₀ n x hgm.stronglyMeasurable (StepWeights.memLp_of_bound hgm hB))
      (fun k => ae_of_all _ fun y => (le_abs_self _).trans (w.abs_meanPath_le Q₀ n x hB k y))
      (fun k => mul_pos (hprod k) h0) (fun k => ae_of_all _ (hlow k)) hs (fun k => sq_nonneg _)
      (fun k => ?_) (fun k => ?_) hθ
    · filter_upwards [condExp_increment_sq w Q₀ n x hgm hB k] with y hy
      rw [hy]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 : (fun z => g z ^ 2) = g := by
        funext z
        rw [hg]
        by_cases hz : z ∈ A <;> simp [hz]
      rw [StepWeights.varPath, StepWeights.featureVariance_real_eq, h2]
      exact sub_le_self _ (sq_nonneg _)
    · refine (hC k).trans (le_of_eq ?_)
      field_simp
  filter_upwards [hθ, hpos] with y h2 h3
  exact ⟨θ y, h3, h2.congr fun k => hm k y⟩

end Limits

section Covariance

variable {ι : Type*} {f : ι → E → ℝ} {B C : ℝ}

 
theorem ae_exists_limit_covMatrix [Finite ι] (hf : ∀ i, Measurable (f i))
    (hB : ∀ i z, |f i z| ≤ B) : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ U : Matrix ι ι ℝ,
      Tendsto (fun k => covMatrix f (w.forecast Q₀ n x k y)) atTop (𝓝 U) := by
  have h1 (i : ι) : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ l,
      Tendsto (fun k => w.meanPath Q₀ (f i) n x k y) atTop (𝓝 l) := by
    obtain ⟨θ, V, hθ, -⟩ := exists_limits w Q₀ n x (hf i) (hB i)
    filter_upwards [hθ] with y hy using ⟨θ y, hy⟩
  have h2 (i j : ι) : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∃ l,
      Tendsto (fun k => w.meanPath Q₀ (fun z => f i z * f j z) n x k y) atTop (𝓝 l) := by
    obtain ⟨θ, V, hθ, -⟩ := exists_limits w Q₀ n x (f := fun z => f i z * f j z) (B := B * B)
      ((hf i).mul (hf j)) fun z => by
        rw [abs_mul]
        exact mul_le_mul (hB i z) (hB j z) (abs_nonneg _) ((abs_nonneg _).trans (hB i z))
    filter_upwards [hθ] with y hy using ⟨θ y, hy⟩
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun i => ae_all_iff.2 (h2 i)] with y h3 h4
  choose m hm using h3
  choose c hc using h4
  refine ⟨of fun i j => c i j - m i * m j, tendsto_matrix_iff.2 fun i j => ?_⟩
  refine ((hc i j).sub ((hm i).mul (hm j))).congr fun k => ?_
  rw [covMatrix, of_apply, covariance_eq_sub (StepWeights.memLp_of_bound (hf i) (hB i))
    (StepWeights.memLp_of_bound (hf j) (hB j))]
  rfl




theorem ae_posDef_of_tendsto_covMatrix [Fintype ι] (hf : ∀ i, Measurable (f i))
    (hB : ∀ i z, |f i z| ≤ B) (h0 : (covMatrix f (w.opinion Q₀ n x)).PosDef)
    (h1 : ∀ k, w (n + k) < 1) (hs : Summable fun k => w (n + k) ^ 2)
    (hC : ∀ k, ∑' i, w (n + (k + i)) ^ 2 ≤ C * ∏ i ∈ range k, (1 - w (n + i))) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ U : Matrix ι ι ℝ,
      Tendsto (fun k => covMatrix f (w.forecast Q₀ n x k y)) atTop (𝓝 U) → U.PosDef := by
  obtain ⟨F, hFe⟩ : ∃ F : E → ι → ℝ, F = fun z i => f i z := ⟨_, rfl⟩
  have hF : Measurable F := hFe ▸ measurable_pi_iff.2 hf
  have hL (q : Measure E) [IsProbabilityMeasure q] (i : ι) : MemLp (f i) 2 q :=
    StepWeights.memLp_of_bound (hf i) (hB i)
  have hb : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ b ∈ TopologicalSpace.countableBasis (ι → ℝ),
      0 < (w.opinion Q₀ n x).real (F ⁻¹' b) → ∃ p, 0 < p ∧
        Tendsto (fun k => (w.forecast Q₀ n x k y).real (F ⁻¹' b)) atTop (𝓝 p) := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).2 fun b hb => ?_
    by_cases h3 : 0 < (w.opinion Q₀ n x).real (F ⁻¹' b)
    · filter_upwards [ae_exists_pos_limit_mass w Q₀ n x
        (hF (TopologicalSpace.isOpen_of_mem_countableBasis hb).measurableSet) h3 h1 hs hC]
        with y hy _ using hy
    · exact ae_of_all _ fun y h => absurd h h3
  have hm : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ i, ∃ l,
      Tendsto (fun k => w.meanPath Q₀ (f i) n x k y) atTop (𝓝 l) := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨θ, V, hθ, -⟩ := exists_limits w Q₀ n x (hf i) (hB i)
    filter_upwards [hθ] with y hy using ⟨θ y, hy⟩
  filter_upwards [hb, hm] with y hb hm U hU
  choose θ hθ using hm
  have hUs (i j : ι) : U i j = U j i :=
    tendsto_nhds_unique (tendsto_matrix_iff.1 hU i j)
      ((tendsto_matrix_iff.1 hU j i).congr fun k => covMatrix_comm f _ j i)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
  · ext i j
    rw [conjTranspose_apply, star_trivial, hUs]
  · rw [star_trivial]
    have hne : ¬∀ᵐ z ∂(w.opinion Q₀ n x), u ⬝ᵥ F z = u ⬝ᵥ θ := by
      intro h2
      have h3 := h0.dotProduct_mulVec_pos hu
      rw [star_trivial, dotProduct_covMatrix (hL _)] at h3
      have h4 : Var[fun z => u ⬝ᵥ fun i => f i z; w.opinion Q₀ n x] = 0 := by
        have h5 : (fun z => u ⬝ᵥ fun i => f i z) =ᵐ[w.opinion Q₀ n x] fun _ => u ⬝ᵥ θ := by
          filter_upwards [h2] with z hz
          rw [← hz, hFe]
        rw [variance_congr h5, variance_eq_integral aemeasurable_const]
        simp
      exact h3.ne' h4
    obtain ⟨b, hbB, η, hη, hbη, hbp⟩ := exists_basis_pos hne
    obtain ⟨p, hp, hlim⟩ := hb b hbB hbp
    have hgL (k : ℕ) : MemLp (fun z => u ⬝ᵥ fun i => f i z) 2 (w.forecast Q₀ n x k y) := by
      have h2 : (fun z => u ⬝ᵥ fun i => f i z) = ∑ i, fun z => u i * f i z := by
        funext z
        rw [Finset.sum_apply]
        rfl
      rw [h2]
      exact memLp_finsetSum' _ fun i _ => (hL _ i).const_mul (u i)
    have hmean (k : ℕ) : ∫ z, u ⬝ᵥ (fun i => f i z) ∂(w.forecast Q₀ n x k y) =
        u ⬝ᵥ fun i => w.meanPath Q₀ (f i) n x k y := by
      simp only [dotProduct]
      rw [integral_finsetSum _ fun i _ => ((hL _ i).integrable one_le_two).const_mul (u i)]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      rfl
    have hmt : Tendsto (fun k => u ⬝ᵥ fun i => w.meanPath Q₀ (f i) n x k y) atTop
        (𝓝 (u ⬝ᵥ θ)) := by
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun i _ => (hθ i).const_mul (u i)
    have h5 (k : ℕ) : max (η - |(u ⬝ᵥ fun i => w.meanPath Q₀ (f i) n x k y) - u ⬝ᵥ θ|) 0 ^ 2 *
        (w.forecast Q₀ n x k y).real (F ⁻¹' b) ≤
          u ⬝ᵥ (covMatrix f (w.forecast Q₀ n x k y) *ᵥ u) := by
      rw [dotProduct_covMatrix (hL _), ← hmean]
      refine sq_mul_measureReal_le_variance (hgL k)
        (hF (TopologicalSpace.isOpen_of_mem_countableBasis hbB).measurableSet) fun z hz => ?_
      have h6 := hbη (F z) hz
      rwa [hFe] at h6
    have h6 : Tendsto (fun k =>
        max (η - |(u ⬝ᵥ fun i => w.meanPath Q₀ (f i) n x k y) - u ⬝ᵥ θ|) 0 ^ 2 *
          (w.forecast Q₀ n x k y).real (F ⁻¹' b)) atTop (𝓝 (η ^ 2 * p)) := by
      have h7 := ((hmt.sub_const (u ⬝ᵥ θ)).abs.const_sub η).max (tendsto_const_nhds (x := (0 : ℝ)))
      rw [sub_self, abs_zero, sub_zero, max_eq_left hη.le] at h7
      exact (h7.pow 2).mul hlim
    have h7 : Continuous fun M : Matrix ι ι ℝ => u ⬝ᵥ (M *ᵥ u) := by fun_prop
    exact lt_of_lt_of_le (by positivity)
      (le_of_tendsto_of_tendsto' h6 ((h7.tendsto U).comp hU) h5)



theorem ae_pos_of_tendsto_varPath {g : E → ℝ} (hg : Measurable g) (hB : ∀ z, |g z| ≤ B)
    (h0 : 0 < featureVariance (w.opinion Q₀ n x) g) (h1 : ∀ k, w (n + k) < 1)
    (hs : Summable fun k => w (n + k) ^ 2)
    (hC : ∀ k, ∑' i, w (n + (k + i)) ^ 2 ≤ C * ∏ i ∈ range k, (1 - w (n + i))) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ V : ℝ,
      Tendsto (fun k => w.varPath Q₀ g n x k y) atTop (𝓝 V) → 0 < V := by
  have hL (q : Measure E) [IsProbabilityMeasure q] : MemLp g 2 q :=
    StepWeights.memLp_of_bound hg hB
  have h2 : (covMatrix (fun _ : Unit => g) (w.opinion Q₀ n x)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · ext i j
      rw [conjTranspose_apply, star_trivial]
    · rw [star_trivial, dotProduct_covMatrix fun _ => hL _]
      have h3 : u () ≠ 0 := fun h4 => hu (funext fun _ => h4)
      have h5 : (fun z => u ⬝ᵥ fun _ => g z) = fun z => u () * g z := by
        funext z
        simp [dotProduct]
      rw [h5, variance_const_mul, ← featureVariance_eq_variance (hL _)]
      positivity
  filter_upwards [ae_posDef_of_tendsto_covMatrix w Q₀ n x (fun _ : Unit => hg) (fun _ => hB) h2 h1
    hs hC] with y hy V hV
  have h3 := hy (of fun _ _ => V) (tendsto_matrix_iff.2 fun _ _ => hV.congr fun k => ?_)
  · exact h3.diag_pos (i := ())
  · rw [covMatrix, of_apply, covariance_self (hL _).aestronglyMeasurable.aemeasurable,
      ← featureVariance_eq_variance (hL _)]
    rfl

end Covariance

end StepPath

end CovarianceLoss.GaussianInterval
