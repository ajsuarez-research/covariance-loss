import CovarianceLoss.GaussianInterval.LimitingCovariance
import CovarianceLoss.GaussianInterval.PredictiveUpdates
























namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology

universe u

section General

variable {Ω ι : Type*} [Finite ι] {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {P : ℕ → Ω → EuclideanSpace ℝ ι}




theorem predictableCovariance_eq_zero_on {A : Set Ω} {k : ℕ} (hA : MeasurableSet[𝒢 k] A)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → P (k + 1) ω = P k ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → predictableCovariance μ 𝒢 P k ω = 0 := by
  have h1 (i j : ι) : ∀ᵐ ω ∂μ, ω ∈ A → predictableCovariance μ 𝒢 P k ω i j = 0 := by
    have h2 : (fun ω => ((k : ℝ) + 1) ^ 2 *
        ((P (k + 1) ω i - P k ω i) * (P (k + 1) ω j - P k ω j))) =ᵐ[μ.restrict A] 0 := by
      refine (ae_restrict_iff' (𝒢.le k _ hA)).2 ?_
      filter_upwards [h] with ω hω hωA
      rw [hω hωA]
      simp
    exact (ae_restrict_iff' (𝒢.le k _ hA)).1 (condExp_ae_eq_restrict_zero hA h2)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with ω hω hωA
  ext i j
  exact hω i j hωA



theorem ae_limit_eq_zero_of_recurrent_freezes {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[𝒢 k] (A k)) (h : ∀ k, ∀ᵐ ω ∂μ, ω ∈ A k → P (k + 1) ω = P k ω) :
    ∀ᵐ ω ∂μ, (∃ᶠ k in atTop, ω ∈ A k) → ∀ U : Matrix ι ι ℝ,
      Tendsto (fun k => predictableCovariance μ 𝒢 P k ω) atTop (𝓝 U) → U = 0 := by
  filter_upwards [ae_all_iff.2 fun k => predictableCovariance_eq_zero_on (hA k) (h k)]
    with ω hω hf U hU
  have h1 : U ∈ closure ({0} : Set (Matrix ι ι ℝ)) :=
    mem_closure_of_frequently_of_tendsto (hf.mono fun k hk => hω k hk) hU
  rwa [closure_singleton] at h1

end General

namespace StepPath

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀]

section Polarization

variable (n : ℕ) (x : Fin n → E) {g h : E → ℝ} {B : ℝ}

 
theorem meanPath_add_sub (hg : Measurable g) (hh : Measurable h) (hgB : ∀ z, |g z| ≤ B)
    (hhB : ∀ z, |h z| ≤ B) (k : ℕ) (y : ℕ → E) :
    w.meanPath Q₀ (fun z => g z + h z) n x k y =
        w.meanPath Q₀ g n x k y + w.meanPath Q₀ h n x k y ∧
      w.meanPath Q₀ (fun z => g z - h z) n x k y =
        w.meanPath Q₀ g n x k y - w.meanPath Q₀ h n x k y :=
  ⟨integral_add ((StepWeights.memLp_of_bound hg hgB).integrable one_le_two)
      ((StepWeights.memLp_of_bound hh hhB).integrable one_le_two),
    integral_sub ((StepWeights.memLp_of_bound hg hgB).integrable one_le_two)
      ((StepWeights.memLp_of_bound hh hhB).integrable one_le_two)⟩

 
theorem varPath_add_sub (hg : Measurable g) (hh : Measurable h) (hgB : ∀ z, |g z| ≤ B)
    (hhB : ∀ z, |h z| ≤ B) (k : ℕ) (y : ℕ → E) :
    w.varPath Q₀ (fun z => g z + h z) n x k y - w.varPath Q₀ (fun z => g z - h z) n x k y =
      4 * cov[g, h; w.forecast Q₀ n x k y] := by
  have h1 : MemLp g 2 (w.forecast Q₀ n x k y) := StepWeights.memLp_of_bound hg hgB
  have h2 : MemLp h 2 (w.forecast Q₀ n x k y) := StepWeights.memLp_of_bound hh hhB
  have h3 : w.varPath Q₀ (fun z => g z + h z) n x k y = Var[g + h; w.forecast Q₀ n x k y] :=
    featureVariance_eq_variance (h1.add h2)
  have h4 : w.varPath Q₀ (fun z => g z - h z) n x k y = Var[g - h; w.forecast Q₀ n x k y] :=
    featureVariance_eq_variance (h1.sub h2)
  rw [h3, h4, variance_add h1 h2, variance_sub h1 h2]
  ring

omit [MeasurableSpace E] in
 
theorem abs_add_sub_le (hgB : ∀ z, |g z| ≤ B) (hhB : ∀ z, |h z| ≤ B) (z : E) :
    |g z + h z| ≤ 2 * B ∧ |g z - h z| ≤ 2 * B :=
  ⟨(abs_add_le _ _).trans (by linarith [hgB z, hhB z]),
    (abs_sub _ _).trans (by linarith [hgB z, hhB z])⟩

 
theorem condExp_increment_mul (hg : Measurable g) (hh : Measurable h) (hgB : ∀ z, |g z| ≤ B)
    (hhB : ∀ z, |h z| ≤ B) (k : ℕ) :
    (w.continuationLaw Q₀ n x)[fun y =>
      (w.meanPath Q₀ g n x (k + 1) y - w.meanPath Q₀ g n x k y) *
        (w.meanPath Q₀ h n x (k + 1) y - w.meanPath Q₀ h n x k y) | futureFiltration E x k]
      =ᵐ[w.continuationLaw Q₀ n x]
        fun y => w (n + k) ^ 2 * cov[g, h; w.forecast Q₀ n x k y] := by
  have hs := fun z => (abs_add_sub_le hgB hhB z).1
  have hd := fun z => (abs_add_sub_le hgB hhB z).2
  have hsm : Measurable fun z => g z + h z := hg.add hh
  have hdm : Measurable fun z => g z - h z := hg.sub hh
  have hi {φ : E → ℝ} (hφ : Measurable φ) (hφB : ∀ z, |φ z| ≤ 2 * B) : Integrable (fun y =>
      (w.meanPath Q₀ φ n x (k + 1) y - w.meanPath Q₀ φ n x k y) ^ 2)
        (w.continuationLaw Q₀ n x) :=
    ((w.memLp_meanPath Q₀ n x (StepWeights.memLp_of_bound hφ hφB) (k + 1)).sub
      (w.memLp_meanPath Q₀ n x (StepWeights.memLp_of_bound hφ hφB) k)).integrable_sq
  have h1 : (fun y => (w.meanPath Q₀ g n x (k + 1) y - w.meanPath Q₀ g n x k y) *
      (w.meanPath Q₀ h n x (k + 1) y - w.meanPath Q₀ h n x k y)) = (4 : ℝ)⁻¹ •
        ((fun y => (w.meanPath Q₀ (fun z => g z + h z) n x (k + 1) y -
          w.meanPath Q₀ (fun z => g z + h z) n x k y) ^ 2) -
        fun y => (w.meanPath Q₀ (fun z => g z - h z) n x (k + 1) y -
          w.meanPath Q₀ (fun z => g z - h z) n x k y) ^ 2) := by
    funext y
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp only [(meanPath_add_sub w Q₀ n x hg hh hgB hhB _ y).1,
      (meanPath_add_sub w Q₀ n x hg hh hgB hhB _ y).2]
    ring
  rw [h1]
  have h2 := condExp_smul (μ := w.continuationLaw Q₀ n x) (4 : ℝ)⁻¹
    ((fun y => (w.meanPath Q₀ (fun z => g z + h z) n x (k + 1) y -
          w.meanPath Q₀ (fun z => g z + h z) n x k y) ^ 2) -
        fun y => (w.meanPath Q₀ (fun z => g z - h z) n x (k + 1) y -
          w.meanPath Q₀ (fun z => g z - h z) n x k y) ^ 2) (futureFiltration E x k)
  have h3 := condExp_sub (hi hsm hs) (hi hdm hd) (futureFiltration E x k)
  filter_upwards [h2, h3, condExp_increment_sq w Q₀ n x hsm hs k,
    condExp_increment_sq w Q₀ n x hdm hd k] with y e2 e3 e4 e5
  rw [e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, smul_eq_mul, ← mul_sub,
    varPath_add_sub w Q₀ n x hg hh hgB hhB]
  ring

end Polarization

section Grid

variable {ι : Type*} (f : ι → E → ℝ) (x : Fin 0 → E) {B C τ : ℝ}



noncomputable def meanVector (k : ℕ) (y : ℕ → E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => w.meanPath Q₀ (f i) 0 x k y



noncomputable def limitCovMatrix (y : ℕ → E) : Matrix ι ι ℝ :=
  limUnder atTop fun k => covMatrix f (w.forecast Q₀ 0 x k y)

variable {f}

 
theorem ae_tendsto_limitCovMatrix [Finite ι] (hf : ∀ i, Measurable (f i))
    (hB : ∀ i z, |f i z| ≤ B) : ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun k => covMatrix f (w.forecast Q₀ 0 x k y)) atTop
        (𝓝 (limitCovMatrix w Q₀ f x y)) := by
  filter_upwards [ae_exists_limit_covMatrix w Q₀ 0 x hf hB] with y ⟨U, hU⟩
  rwa [limitCovMatrix, hU.limUnder_eq]



theorem predictableCovariance_workingPath [Finite ι] (hf : ∀ i, Measurable (f i))
    (hB : ∀ i z, |f i z| ≤ B) (k : ℕ) :
    predictableCovariance (w.continuationLaw Q₀ 0 x) (futureFiltration E x)
      (meanVector w Q₀ f x) k =ᵐ[w.continuationLaw Q₀ 0 x]
        fun y => (((k : ℝ) + 1) * w k) ^ 2 • covMatrix f (w.forecast Q₀ 0 x k y) := by
  have h1 (i j : ι) : ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      predictableCovariance (w.continuationLaw Q₀ 0 x) (futureFiltration E x)
        (meanVector w Q₀ f x) k y i j =
          (((k : ℝ) + 1) * w k) ^ 2 * cov[f i, f j; w.forecast Q₀ 0 x k y] := by
    have h2 := condExp_smul (μ := w.continuationLaw Q₀ 0 x) (((k : ℝ) + 1) ^ 2)
      (fun y => (w.meanPath Q₀ (f i) 0 x (k + 1) y - w.meanPath Q₀ (f i) 0 x k y) *
        (w.meanPath Q₀ (f j) 0 x (k + 1) y - w.meanPath Q₀ (f j) 0 x k y)) (futureFiltration E x k)
    filter_upwards [h2, condExp_increment_mul w Q₀ 0 x (hf i) (hf j) (hB i) (hB j) k] with y e1 e2
    refine e1.trans ?_
    rw [Pi.smul_apply, e2, smul_eq_mul, zero_add]
    ring
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with y hy
  ext i j
  exact hy i j




theorem ae_tendsto_tailCovariance [Finite ι] (hC : ∀ i, w i ≤ C / (i + 1))
    (hτ : Tendsto (fun m : ℕ => (m : ℝ) * w.tailSum m) atTop (𝓝 τ))
    (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, |f i z| ≤ B) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun n => tailCovariance (meanVector w Q₀ f x) n y) atTop
        (𝓝 (τ • limitCovMatrix w Q₀ f x y)) ∧
      Tendsto (fun n => realizedCovariance (meanVector w Q₀ f x) n y) atTop
        (𝓝 (τ • limitCovMatrix w Q₀ f x y)) := by
  have hs (i j : ι) (z : E) := (abs_add_sub_le (hB i) (hB j) z).1
  have hd (i j : ι) (z : E) := (abs_add_sub_le (hB i) (hB j) z).2
  have hrs := fun i j => w.realized_variation Q₀ 0 x hC hτ ((hf i).add (hf j)) (hs i j)
  have hrd := fun i j => w.realized_variation Q₀ 0 x hC hτ ((hf i).sub (hf j)) (hd i j)
  filter_upwards [ae_tendsto_limitCovMatrix w Q₀ x hf hB,
    ae_all_iff.2 fun i => ae_all_iff.2 (hrs i), ae_all_iff.2 fun i => ae_all_iff.2 (hrd i)]
    with y hU h1 h2
  obtain ⟨U, hUe⟩ : ∃ U, U = limitCovMatrix w Q₀ f x y := ⟨_, rfl⟩
  rw [← hUe] at hU ⊢
  have hsq (i : ι) : Summable fun k =>
      (w.meanPath Q₀ (f i) 0 x (k + 1) y - w.meanPath Q₀ (f i) 0 x k y) ^ 2 :=
    (summable_increment_sq w Q₀ 0 x hC (hf i) (hB i) y).congr fun k => by ring
  have hT : Tendsto (fun n => tailCovariance (meanVector w Q₀ f x) n y) atTop (𝓝 (τ • U)) := by
    refine tendsto_matrix_iff.2 fun i j => ?_
    obtain ⟨Vs, a1, -, a2, -⟩ := h1 i j
    obtain ⟨Vd, b1, -, b2, -⟩ := h2 i j
    have h3 : Vs - Vd = 4 * U i j := by
      refine tendsto_nhds_unique (a1.sub b1) (((tendsto_matrix_iff.1 hU i j).const_mul 4).congr
        fun k => ?_)
      exact (varPath_add_sub w Q₀ 0 x (hf i) (hf j) (hB i) (hB j) k y).symm
    have h4 : τ • U i j = (τ * Vs - τ * Vd) / 4 := by
      rw [← mul_sub, h3, smul_eq_mul]
      ring
    rw [Matrix.smul_apply, h4]
    refine ((a2.sub b2).div_const 4).congr fun K => ?_
    have c1 {g : E → ℝ} (hg : Measurable g) (hgB : ∀ z, |g z| ≤ 2 * B) : Summable fun k =>
        (w.meanPath Q₀ g 0 x (K + k + 1) y - w.meanPath Q₀ g 0 x (K + k) y) ^ 2 :=
      ((summable_nat_add_iff K).2 (summable_increment_sq w Q₀ 0 x hC hg hgB y)).congr fun k => by
        rw [add_comm k K]
        ring
    rw [← mul_sub, ← (c1 ((hf i).add (hf j)) (hs i j)).tsum_sub (c1 ((hf i).sub (hf j)) (hd i j)),
      mul_div_assoc, ← tsum_div_const, tailCovariance, of_apply, zero_add]
    congr 1
    refine tsum_congr fun k => ?_
    have c2 := fun l => meanPath_add_sub w Q₀ 0 x (hf i) (hf j) (hB i) (hB j) l y
    change ((w.meanPath Q₀ (fun z => f i z + f j z) 0 x (K + k + 1) y -
      w.meanPath Q₀ (fun z => f i z + f j z) 0 x (K + k) y) ^ 2 -
        (w.meanPath Q₀ (fun z => f i z - f j z) 0 x (K + k + 1) y -
          w.meanPath Q₀ (fun z => f i z - f j z) 0 x (K + k) y) ^ 2) / 4 =
      (w.meanPath Q₀ (f i) 0 x (K + k + 1) y - w.meanPath Q₀ (f i) 0 x (K + k) y) *
        (w.meanPath Q₀ (f j) 0 x (K + k + 1) y - w.meanPath Q₀ (f j) 0 x (K + k) y)
    rw [(c2 (K + k + 1)).1, (c2 (K + k)).1, (c2 (K + k + 1)).2, (c2 (K + k)).2]
    ring
  exact ⟨hT, tendsto_realizedCovariance_iff_tail.2 ⟨hsq, hT⟩⟩

 
theorem lintegral_iSup_increment_ne_top (hC : ∀ i, w i ≤ C / (i + 1)) {g : E → ℝ}
    (hg : Measurable g) (hB : ∀ z, |g z| ≤ B) :
    ∫⁻ y, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) *
      |w.meanPath Q₀ g 0 x (k + 1) y - w.meanPath Q₀ g 0 x k y|) ∂(w.continuationLaw Q₀ 0 x) ≠
        ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * B * C)) ?_
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * B * C)) fun y =>
    iSup_le fun k => ENNReal.ofReal_le_ofReal ?_).trans (by simp)
  have h1 : (0 : ℝ) < k + 1 := by positivity
  have h2 : √((k : ℝ) + 1) ≤ k + 1 :=
    Real.sqrt_le_iff.2 ⟨h1.le, by nlinarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have h3 : |g (y k) - w.meanPath Q₀ g 0 x k y| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB (y k), w.abs_meanPath_le Q₀ 0 x hB k y])
  rw [w.meanPath_succ_of_bound Q₀ 0 x hg hB, abs_mul, abs_of_nonneg (w.nonneg _), zero_add]
  have h4 : 0 ≤ C := by simpa using (w.nonneg 0).trans (hC 0)
  calc √((k : ℝ) + 1) * (w k * |g (y k) - w.meanPath Q₀ g 0 x k y|)
      ≤ (k + 1) * (C / (k + 1) * (2 * B)) :=
        mul_le_mul h2 (mul_le_mul (hC k) h3 (abs_nonneg _) (by positivity))
          (mul_nonneg (w.nonneg _) (abs_nonneg _)) h1.le
    _ = 2 * B * C := by field_simp

section Limits

variable [Fintype ι] {θ : ι → (ℕ → E) → ℝ}



theorem meanVector_facts (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, |f i z| ≤ B)
    (hθ : ∀ i, ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun k => w.meanPath Q₀ (f i) 0 x k y) atTop (𝓝 (θ i y))) :
    Martingale (meanVector w Q₀ f x) (futureFiltration E x) (w.continuationLaw Q₀ 0 x) ∧
      Integrable (fun y => (WithLp.toLp 2 fun i => θ i y : EuclideanSpace ℝ ι))
        (w.continuationLaw Q₀ 0 x) ∧
      Tendsto (fun k => eLpNorm (meanVector w Q₀ f x k -
        fun y => (WithLp.toLp 2 fun i => θ i y : EuclideanSpace ℝ ι)) 1
          (w.continuationLaw Q₀ 0 x)) atTop (𝓝 0) := by
  have h1 (i : ι) := tendsto_eLpNorm_meanPath w Q₀ 0 x (hf i) (hB i) (hθ i)
  exact ⟨martingale_toLp fun i => w.martingale_meanPath Q₀ 0 x (hf i).stronglyMeasurable
      (StepWeights.memLp_of_bound (hf i) (hB i)), integrable_toLp fun i => (h1 i).1,
    tendsto_eLpNorm_toLp (M := fun i k => w.meanPath Q₀ (f i) 0 x k)
      (fun i k => (w.memLp_meanPath Q₀ 0 x
        (StepWeights.memLp_of_bound (hf i) (hB i)) k).aestronglyMeasurable)
      (fun i => (h1 i).1.aestronglyMeasurable) fun i => (h1 i).2⟩

variable [DecidableEq ι]





theorem vectorConditionalLimit_workingPath (hC : ∀ i, w i ≤ C / (i + 1))
    (hτ : Tendsto (fun m : ℕ => (m : ℝ) * w.tailSum m) atTop (𝓝 τ))
    (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, |f i z| ≤ B)
    (hθ : ∀ i, ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun k => w.meanPath Q₀ (f i) 0 x k y) atTop (𝓝 (θ i y))) :
    VectorConditionalLimit (w.continuationLaw Q₀ 0 x) (fun k => futureFiltration E x k)
      (fun (k : ℕ) y => √(k : ℝ) • ((WithLp.toLp 2 fun i => θ i y) - meanVector w Q₀ f x k y))
        (randomVectorNormal fun y => τ • limitCovMatrix w Q₀ f x y) := by
  obtain ⟨h1, h2, h3⟩ := meanVector_facts w Q₀ x hf hB hθ
  refine vectorConditionalLimit_of_realizedCovariance h1 h2 h3
    (fun i => lintegral_iSup_increment_ne_top w Q₀ x hC (hf i) (hB i)) ?_
  filter_upwards [ae_tendsto_tailCovariance w Q₀ x hC hτ hf hB] with y hy using hy.2





theorem studentizedLimit_workingPath {a : ℝ} (ha : 0 < a) (hw : ∀ i, w i ≤ (a + i + 1)⁻¹)
    (hτ0 : 0 < τ) (hτ : Tendsto (fun m : ℕ => (m : ℝ) * w.tailSum m) atTop (𝓝 τ))
    (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, |f i z| ≤ B) (h0 : (covMatrix f Q₀).PosDef)
    (hθ : ∀ i, ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x),
      Tendsto (fun k => w.meanPath Q₀ (f i) 0 x k y) atTop (𝓝 (θ i y))) :
    (∀ᵐ y ∂(w.continuationLaw Q₀ 0 x), (limitCovMatrix w Q₀ f x y).PosDef) ∧
      VectorConditionalLimit (w.continuationLaw Q₀ 0 x) (fun k => futureFiltration E x k)
        (fun (k : ℕ) y => √(k : ℝ) • whitening (realizedCovariance (meanVector w Q₀ f x) k y)
          ((WithLp.toLp 2 fun i => θ i y) - meanVector w Q₀ f x k y))
        fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := by
  have hC (i : ℕ) : w i ≤ 1 / (i + 1) := by
    refine (hw i).trans ?_
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  obtain ⟨b1, b2, b3⟩ := tail_le_prod w (a := a) (n := 0) (by simpa using ha) hw
  have hpos : ∀ᵐ y ∂(w.continuationLaw Q₀ 0 x), (limitCovMatrix w Q₀ f x y).PosDef := by
    filter_upwards [ae_posDef_of_tendsto_covMatrix w Q₀ 0 x hf hB h0 b1 b2 b3,
      ae_tendsto_limitCovMatrix w Q₀ x hf hB] with y h1 h2
    exact h1 _ h2
  obtain ⟨h1, h2, h3⟩ := meanVector_facts w Q₀ x hf hB hθ
  refine ⟨hpos, vectorConditionalLimit_studentized h1 h2 h3
    (fun i => lintegral_iSup_increment_ne_top w Q₀ x hC (hf i) (hB i))
    (U := fun y => τ • limitCovMatrix w Q₀ f x y) ?_ ?_⟩
  · filter_upwards [ae_tendsto_tailCovariance w Q₀ x hC hτ hf hB] with y hy using hy.2
  · filter_upwards [hpos] with y hy using hy.smul hτ0

end Limits

end Grid

section Schedule

variable {ι : Type*} {f : ι → E → ℝ} (x : Fin 0 → E) {B a : ℝ}



noncomputable def freezeSteps (ha : 0 < a) : StepWeights :=
  StepWeights.ofRefresh ha.le freeze freeze_nonneg freeze_le_one

theorem freezeSteps_le (ha : 0 < a) (i : ℕ) : freezeSteps ha i ≤ (a + i + 1)⁻¹ := by
  have h1 : (0 : ℝ) < a + i + 1 := by positivity
  rw [freezeSteps, StepWeights.ofRefresh_apply, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [freeze_nonneg i]) h1.le

 
theorem freezeSteps_two_pow (ha : 0 < a) {j : ℕ} (hj : 3 ≤ j) : freezeSteps ha (2 ^ j) = 0 := by
  have h1 : 0 < 2 ^ j / j := Nat.div_pos (Nat.lt_two_pow_self (n := j)).le (by lia)
  have h2 : freeze (2 ^ j) = 1 := ite_eq_left ⟨j, hj, mem_Ico.2 ⟨le_rfl, by lia⟩⟩
  rw [freezeSteps, StepWeights.ofRefresh_apply, h2, sub_self, zero_div]








theorem freeze_grid [Fintype ι] [Nonempty ι] (ha : 0 < a) (hf : ∀ i, Measurable (f i))
    (hB : ∀ i z, |f i z| ≤ B) (h0 : (covMatrix f Q₀).PosDef) :
    (∀ j, 3 ≤ j → predictableCovariance ((freezeSteps ha).continuationLaw Q₀ 0 x)
      (futureFiltration E x) (meanVector (freezeSteps ha) Q₀ f x) (2 ^ j)
        =ᵐ[(freezeSteps ha).continuationLaw Q₀ 0 x] 0) ∧
    ∀ᵐ y ∂((freezeSteps ha).continuationLaw Q₀ 0 x),
      (¬∃ U, Tendsto (fun k => predictableCovariance ((freezeSteps ha).continuationLaw Q₀ 0 x)
        (futureFiltration E x) (meanVector (freezeSteps ha) Q₀ f x) k y) atTop (𝓝 U)) ∧
      (limitCovMatrix (freezeSteps ha) Q₀ f x y).PosDef ∧
      Tendsto (fun n => tailCovariance (meanVector (freezeSteps ha) Q₀ f x) n y) atTop
        (𝓝 (limitCovMatrix (freezeSteps ha) Q₀ f x y)) ∧
      Tendsto (fun n => realizedCovariance (meanVector (freezeSteps ha) Q₀ f x) n y) atTop
        (𝓝 (limitCovMatrix (freezeSteps ha) Q₀ f x y)) := by
  have hp := predictableCovariance_workingPath (freezeSteps ha) Q₀ x hf hB
  have hC (i : ℕ) : freezeSteps ha i ≤ 1 / (i + 1) :=
    ofRefresh_le_harmonic ha.le freeze_nonneg freeze_le_one i
  obtain ⟨b1, b2, b3⟩ := tail_le_prod (freezeSteps ha) (a := a) (n := 0) (by simpa using ha)
    (freezeSteps_le ha)
  refine ⟨fun j hj => ?_, ?_⟩
  · filter_upwards [hp (2 ^ j)] with y hy
    rw [hy, freezeSteps_two_pow ha hj, mul_zero, zero_pow two_ne_zero, zero_smul, Pi.zero_apply]
  · filter_upwards [ae_all_iff.2 hp, ae_tendsto_limitCovMatrix (freezeSteps ha) Q₀ x hf hB,
      ae_posDef_of_tendsto_covMatrix (freezeSteps ha) Q₀ 0 x hf hB h0 b1 b2 b3,
      ae_tendsto_tailCovariance (freezeSteps ha) Q₀ x hC
        (StepWeights.tendsto_freeze_tailSum ha) hf hB] with y h1 h2 h3 h4
    have hpd := h3 _ h2
    rw [one_smul] at h4
    refine ⟨?_, hpd, h4.1, h4.2⟩
    rintro ⟨U, hU⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine StepWeights.freeze_conditional_means_diverge ha (tendsto_matrix_iff.1 h2 i i)
      (hpd.diag_pos (i := i)).ne' ⟨U i i, ?_⟩
    have h5 := ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2).mul (tendsto_matrix_iff.1 hU i i)
    rw [one_pow, one_mul] at h5
    refine h5.congr fun k => ?_
    have h6 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [h1 k, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, ← mul_assoc,
      div_mul_cancel₀ _ h6, mul_pow]
    rfl




theorem freeze_studentizedLimit [Fintype ι] [DecidableEq ι] (ha : 0 < a)
    (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, |f i z| ≤ B) (h0 : (covMatrix f Q₀).PosDef)
    {θ : ι → (ℕ → E) → ℝ} (hθ : ∀ i, ∀ᵐ y ∂((freezeSteps ha).continuationLaw Q₀ 0 x),
      Tendsto (fun k => (freezeSteps ha).meanPath Q₀ (f i) 0 x k y) atTop (𝓝 (θ i y))) :
    VectorConditionalLimit ((freezeSteps ha).continuationLaw Q₀ 0 x)
      (fun k => futureFiltration E x k)
        (fun (k : ℕ) y => √(k : ℝ) •
          whitening (realizedCovariance (meanVector (freezeSteps ha) Q₀ f x) k y)
            ((WithLp.toLp 2 fun i => θ i y) - meanVector (freezeSteps ha) Q₀ f x k y))
          fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ :=
  (studentizedLimit_workingPath (freezeSteps ha) Q₀ x ha (freezeSteps_le ha) one_pos
    (StepWeights.tendsto_freeze_tailSum ha) hf hB h0 hθ).2

end Schedule

end StepPath

end CovarianceLoss.GaussianInterval
