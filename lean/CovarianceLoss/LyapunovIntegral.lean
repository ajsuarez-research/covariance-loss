import CovarianceLoss.SpectralLyapunov
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix

namespace CovarianceLoss.CovarianceOrder

open scoped Matrix.Norms.Frobenius Topology NNReal ENNReal Pointwise
open Filter Matrix
open NormedSpace MeasureTheory Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "cpx" => (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ)

lemma radius_lt_of_spec (C : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ z ∈ spectrum ℂ (cpx C), ‖z‖ < r) : gelfandRadius C < r := by
  have hc : gelfandRadius (cpx C) = gelfandRadius C := by
    apply gelfandRadius_eq_of_norm_pow_eq
    intro n
    rw [← map_pow]
    exact Matrix.frobenius_norm_map_eq (C ^ n) (fun x : ℝ => (x : ℂ)) Complex.norm_real
  rw [← hc]
  have hg := spectrum.spectralRadius_eq_gelfandRadius (cpx C)
  rcases isEmpty_or_nonempty ι with hi | hi
  · rw [spectralRadius_of_subsingleton] at hg
    exact lt_of_le_of_lt (ENNReal.ofReal_eq_zero.mp hg.symm) hr
  obtain ⟨z, hz, he⟩ := spectrum.exists_eNorm_eq_spectralRadius (cpx C)
  have h := congrArg ENNReal.toReal (he.trans hg)
  rw [toReal_eNorm, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] at h
  exact h ▸ hs z hz

lemma shifted_radius (B : Matrix ι ι ℝ) (hs : ∀ z ∈ spectrum ℂ (cpx B), 0 < z.re) :
    ∃ M : ℝ, gelfandRadius (M • (1 : Matrix ι ι ℝ) - B) < M := by
  obtain ⟨a, ha⟩ := ((Matrix.finite_spectrum (cpx B)).image
    (fun z : ℂ => Complex.normSq z / (2 * z.re))).bddAbove
  let M := max 0 a + 1
  have hM : 0 < M := by have := le_max_left (0 : ℝ) a; unfold M; linarith
  refine ⟨M, radius_lt_of_spec _ hM ?_⟩
  have hmap : cpx (M • 1) = algebraMap ℂ (Matrix ι ι ℂ) M := by
    rw [← Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases h : i = j <;> simp [algebraMap_eq_diagonal, h]
  rw [map_sub, hmap, ← spectrum.singleton_sub_eq]
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp hz
  rw [Set.mem_singleton_iff] at hx
  subst x z
  have ha' : Complex.normSq y / (2 * y.re) ≤ a := ha (Set.mem_image_of_mem _ hy)
  have ht : Complex.normSq y < M * (2 * y.re) :=
    (div_lt_iff₀ (by have := hs y hy; positivity)).mp
      (ha'.trans_lt (by unfold M; linarith [le_max_right (0 : ℝ) a]))
  have he := Complex.sq_norm ((M : ℂ) - y)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at he ht
  nlinarith

lemma exp_decay (B : Matrix ι ι ℝ) (hs : ∀ z ∈ spectrum ℂ (cpx B), 0 < z.re) :
    ∃ K a : ℝ, 0 < K ∧ a < 0 ∧ ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • (-B))‖ ≤ K * Real.exp (a * t) := by
  obtain ⟨M, hM⟩ := shifted_radius B hs
  let A := M • (1 : Matrix ι ι ℝ) - B
  obtain ⟨r, hr, hrM⟩ := exists_between hM
  obtain ⟨K, hK, hp⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hr
  refine ⟨K, r - M, hK, sub_neg.mpr hrM, ?_⟩
  intro t ht
  have he : ‖exp (t • A)‖ ≤ K * Real.exp (t * r) := by
    rw [Real.exp_eq_exp_ℝ]
    refine (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).norm_le_of_bounded
      ((exp_series_hasSum_exp' (𝕂 := ℝ) (t * r)).mul_left K) ?_
    intro n
    rw [norm_smul, smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg ht _),
      Real.norm_of_nonneg (by positivity), smul_eq_mul, mul_pow]
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * (t ^ n * (K * r ^ n)) := by gcongr; exact hp n
      _ = _ := by ring
  let u := algebraMap ℝ (Matrix ι ι ℝ)
  have hc : Commute (u (-M * t)) (t • A) := Algebra.commutes _ _
  have heq : t • (-B) = u (-M * t) + t • A := by
    unfold u A
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      show -M * t = -(t * M) by ring, neg_smul, smul_neg]
    abel
  rw [heq]
  erw [NormedSpace.exp_add_of_commute hc, ← algebraMap_exp_comm]
  rw [← Algebra.smul_def, norm_smul, ← Real.exp_eq_exp_ℝ,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    show (r - M) * t = -M * t + t * r by ring, Real.exp_add]
  calc
    _ ≤ Real.exp (-M * t) * (K * Real.exp (t * r)) := by gcongr; exact he
    _ = _ := by ring

open scoped MatrixOrder

lemma stable_integral (B X Q : Matrix ι ι ℝ) (hs : ∀ z ∈ spectrum ℂ (cpx B), 0 < z.re)
    (hx : B * X + X * Bᵀ = Q) :
    X = ∫ t : ℝ in Ioi (0 : ℝ), exp (t • (-B)) * Q * exp (t • (-Bᵀ)) := by
  obtain ⟨K, a, hK, ha, hE⟩ := exp_decay B hs
  let E (t : ℝ) := exp (t • (-B))
  let F (t : ℝ) := exp (t • (-Bᵀ))
  have hF (t : ℝ) : F t = (E t)ᵀ := by
    unfold E F
    rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
  have hC : Continuous E := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (-B) t).continuousAt
  have hD : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (-Bᵀ) t).continuousAt
  let _ : ContinuousENorm (Matrix ι ι ℝ) :=
    (fun (Y : Type _) [NormedAddCommGroup Y] => (inferInstance : ContinuousENorm Y)) (Matrix ι ι ℝ)
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    (fun (Y : Type _) [NormedAddCommGroup Y] =>
      (inferInstance : TopologicalSpace.PseudoMetrizableSpace Y)) (Matrix ι ι ℝ)
  have hi : IntegrableOn (fun t => E t * Q * F t) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (show 2 * a < 0 by linarith) 0).integrable.const_mul
      (K * K * ‖Q‖)).mono' (((hC.mul continuous_const).mul hD).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he : ‖E t‖ ≤ K * Real.exp (a * t) := hE t (le_of_lt ht)
    rw [hF, show 2 * a * t = a * t + a * t by ring, Real.exp_add]
    calc
      _ ≤ ‖E t‖ * ‖Q‖ * ‖(E t)ᵀ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * Real.exp (a * t) * ‖Q‖ * (K * Real.exp (a * t)) := by
        rw [Matrix.frobenius_norm_transpose]
        gcongr
      _ = _ := by ring
  have hl : Tendsto E atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => a * t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg ha).mpr tendsto_id
    apply squeeze_zero_norm' (a := fun t => K * Real.exp (a * t))
    · exact (eventually_ge_atTop 0).mono fun t ht => hE t ht
    · simpa using (Real.tendsto_exp_atBot.comp h0).const_mul K
  have hf : Tendsto F atTop (𝓝 0) := by
    simp_rw [show F = fun t => (E t)ᵀ from funext hF]
    simpa [Function.comp_def] using
      (continuous_id.matrix_transpose.tendsto (0 : Matrix ι ι ℝ)).comp hl
  have hd (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s => -(E s * X * F s)) (E t * Q * F t) t := by
    rw [← hx, show E t * (B * X + X * Bᵀ) * F t =
      -((E t * (-B)) * X * F t + E t * X * ((-Bᵀ) * F t)) by noncomm_ring]
    exact (((hasDerivAt_exp_smul_const (-B) t).mul_const X).mul
      (hasDerivAt_exp_smul_const' (-Bᵀ) t)).neg
  have hl' : Tendsto (fun s => -(E s * X * F s)) atTop (𝓝 0) := by
    simpa using ((hl.mul_const X).mul hf).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl'
  simpa [E, F] using h.symm

lemma stable_pos (B X Q : Matrix ι ι ℝ) (hs : ∀ z ∈ spectrum ℂ (cpx B), 0 < z.re)
    (hx : B * X + X * Bᵀ = Q) (hq : Q.PosSemidef) : X.PosSemidef := by
  rw [stable_integral B X Q hs hx, ← Matrix.nonneg_iff_posSemidef]
  have hcl : ClosedIciTopology (Matrix ι ι ℝ) := inferInstance
  refine @integral_nonneg ℝ (Matrix ι ι ℝ) _ _ _ _ _ _ _ hcl _ (fun t => ?_)
  change 0 ≤ exp (t • (-B)) * Q * exp (t • (-Bᵀ))
  have hf : exp (t • (-Bᵀ)) = (exp (t • (-B)))ᵀ := by
    rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
  rw [hf]
  simpa using (hq.mul_mul_conjTranspose_same (exp (t • (-B)))).nonneg

lemma stable_unique (B Q : Matrix ι ι ℝ) (hs : ∀ z ∈ spectrum ℂ (cpx B), 0 < z.re) :
    ∃! X : Matrix ι ι ℝ, B * X + X * Bᵀ = Q := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := {
    toFun := fun X => B * X + X * Bᵀ
    map_add' := by intros; simp only [Matrix.mul_add, Matrix.add_mul]; abel
    map_smul' := by intros; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  have hi : Function.Injective L := by
    intro X Y h
    exact (stable_integral B X (L Y) hs h).trans (stable_integral B Y (L Y) hs rfl).symm
  exact Function.Bijective.existsUnique (f := L) ⟨hi, LinearMap.surjective_of_injective hi⟩ Q

lemma lyapunov_solution_integral {n : Type*} [Fintype n] [DecidableEq n]
    {A S V : Matrix n n ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    V = ∫ t : ℝ in Ioi (0 : ℝ),
      exp (t • (-lyapunovShift A)) * (A * S * Aᵀ) * exp (t • (-(lyapunovShift A)ᵀ)) :=
  stable_integral _ _ _ (lyapunovShift_spectrum_re hA) hV

lemma excessCovariance_integral_of_gain_stable {n : Type*} [Fintype n] [DecidableEq n]
    {A S V : Matrix n n ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    V - S = ∫ t : ℝ in Ioi (0 : ℝ), exp (t • (-lyapunovShift A)) * excessCovariance A S *
      exp (t • (-(lyapunovShift A)ᵀ)) :=
  stable_integral _ _ _ (lyapunovShift_spectrum_re hA) (lyapunov_excess_identity A S V hV)

end CovarianceLoss.CovarianceOrder
