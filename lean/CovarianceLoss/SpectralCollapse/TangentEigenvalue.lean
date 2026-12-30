import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import CovarianceLoss.SpectralCollapse.Escape
import CovarianceLoss.SpectralCollapse.PersistentRule












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
open scoped Topology

universe u

section Eigenvalue

variable {E : Type*} [Fintype E] [DecidableEq E] {K : Matrix E E ℝ} {lam : ℂ}

 
def IsTangentEigenvalue (K : Matrix E E ℝ) (lam : ℂ) : Prop :=
  ∃ v : E → ℂ, v ≠ 0 ∧ ∑ i, v i = 0 ∧ (K.map ((↑) : ℝ → ℂ))ᵀ *ᵥ v = lam • v

 
theorem exists_mulVec_eq_smul (h : IsTangentEigenvalue K lam) :
    ∃ f : E → ℂ, f ≠ 0 ∧ K.map ((↑) : ℝ → ℂ) *ᵥ f = lam • f := by
  obtain ⟨v, hv, -, hKv⟩ := h
  have h1 : ((K.map ((↑) : ℝ → ℂ))ᵀ - lam • (1 : Matrix E E ℂ)).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨v, hv, by
      rw [sub_mulVec, hKv, smul_mulVec, one_mulVec, sub_self]⟩
  have h2 : (K.map ((↑) : ℝ → ℂ) - lam • (1 : Matrix E E ℂ)).det = 0 := by
    rw [← det_transpose, transpose_sub, transpose_smul, transpose_one, h1]
  obtain ⟨f, hf, hKf⟩ := exists_mulVec_eq_zero_iff.2 h2
  refine ⟨f, hf, ?_⟩
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hKf

 
theorem ne_const_of_mulVec_eq (hK : K ∈ rowStochastic ℝ E) (h1 : lam ≠ 1) {f : E → ℂ} (hf : f ≠ 0)
    (h : K.map ((↑) : ℝ → ℂ) *ᵥ f = lam • f) (c : ℂ) : ∃ y, f y ≠ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  have h2 := congrFun h y
  simp only [mulVec, dotProduct, map_apply, hcon, Pi.smul_apply, smul_eq_mul] at h2
  have h3 : ∑ z, (K y z : ℂ) = 1 := by
    exact_mod_cast sum_row_of_mem_rowStochastic hK y
  rw [← Finset.sum_mul, h3, one_mul] at h2
  have hc : c ≠ 0 := by
    rw [← hcon y]
    exact hy
  exact h1 (mul_right_cancel₀ hc (by rw [one_mul]; exact h2.symm))

 
theorem norm_le_one_of_mulVec_eq (hK : K ∈ rowStochastic ℝ E) {f : E → ℂ} (hf : f ≠ 0)
    (h : K.map ((↑) : ℝ → ℂ) *ᵥ f = lam • f) : ‖lam‖ ≤ 1 := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hf
  have : Nonempty E := ⟨y₀⟩
  obtain ⟨y, hy⟩ := Finite.exists_max fun y => ‖f y‖
  have hpos : 0 < ‖f y‖ := (norm_pos_iff.2 hy₀).trans_le (hy y₀)
  have h2 := congrArg norm (congrFun h y)
  simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, norm_mul] at h2
  have h3 : ‖∑ z, (K y z : ℂ) * f z‖ ≤ ∑ z, K y z * ‖f y‖ := by
    refine norm_sum_le_of_le _ fun z _ => ?_
    have h4 : 0 ≤ K y z := nonneg_of_mem_rowStochastic hK
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4]
    exact mul_le_mul_of_nonneg_left (hy z) h4
  rw [h2, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hK y] at h3
  exact le_of_mul_le_mul_right h3 hpos

end Eigenvalue

section Persistent

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} (S : PersistentSmoother E) {lam : ℂ}

omit [DecidableEq E] in
 
theorem integral_norm_sub_sq_pos (p : openSimplex E) {f : E → ℂ} (hf : ∀ c, ∃ y, f y ≠ c) :
    0 < ∫ y, ‖f y - ∫ z, f z ∂(vecLaw (p : EuclideanSpace ℝ E))‖ ^ 2
      ∂(vecLaw (p : EuclideanSpace ℝ E)) := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => (p.2.1 j).le]
  obtain ⟨y, hy⟩ := hf (∫ z, f z ∂(vecLaw (p : EuclideanSpace ℝ E)))
  refine Finset.sum_pos' (fun j _ => smul_nonneg (p.2.1 j).le (sq_nonneg _))
    ⟨y, Finset.mem_univ y, ?_⟩
  exact smul_pos (p.2.1 y) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hy)) 2)

theorem deviation_rule (ha : 0 < a) (q₀ p : openSimplex E) (n : ℕ) (x : Fin n → E) :
    deviation (S.rule ha q₀) (vecLaw (p : EuclideanSpace ℝ E)) n x =
      (S.state ha q₀ n x : EuclideanSpace ℝ E) - p := by
  rw [deviation, S.stateVec_rule, massVec_vecLaw fun j => (p.2.1 j).le]

 
theorem isLocalEigenfunction_rule (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) {f : E → ℂ}
    (hf : (S.kernel p).map ((↑) : ℝ → ℂ) *ᵥ f = lam • f) :
    IsLocalEigenfunction (S.rule ha q₀) (vecLaw (p : EuclideanSpace ℝ E)) lam f := by
  set G : openSimplex E → E → ℂ := fun q y => ∑ z, (S.kernel q y z : ℂ) * f z - lam * f y with hG
  have hGp : G p = 0 := by
    funext y
    have h := congrFun hf y
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hG]
    simp only [h, sub_self, Pi.zero_apply]
  have hentry (y z : E) : ContinuousAt (fun q => S.kernel q y z) p :=
    continuousAt_pi.1 (continuousAt_pi.1 hcont y) z
  have hGc : ContinuousAt G p := by
    refine continuousAt_pi.2 fun y => ?_
    refine ContinuousAt.sub ?_ continuousAt_const
    refine tendsto_finsetSum _ fun z _ => ?_
    exact (Complex.continuous_ofReal.continuousAt.comp (hentry y z)).mul continuousAt_const
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hGc ε hε
  refine ⟨δ / 2, by positivity, 0, fun i _ x hx y => ?_⟩
  rw [deviation_rule] at hx
  have h1 : dist (S.state ha q₀ i x) p < δ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    linarith
  have h2 := h h1
  rw [hGp, dist_zero_right] at h2
  have h3 : defect (S.rule ha q₀) lam f i x y = G (S.state ha q₀ i x) y := by
    rw [defect, smoothed_eq_sum, S.kernelMatrix_rule]
  rw [h3]
  exact (norm_le_pi_norm _ y).trans h2.le




theorem tendsto_measureReal_state_le (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (h0 : lam ≠ 0) (hre : lam.re ≤ 1 / 2)
    (hlam : IsTangentEigenvalue (S.kernel p) lam) (r : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r})
      atTop (𝓝 0) := by
  have h1 : lam ≠ 1 := by
    rintro rfl
    norm_num at hre
  obtain ⟨f, hf, hKf⟩ := exists_mulVec_eq_smul hlam
  have hmain := tendsto_measureReal_deviation_le (R := S.rule ha q₀)
    (P := vecLaw (p : EuclideanSpace ℝ E)) ha.le h0
    (norm_le_one_of_mulVec_eq (S.rowStochastic p) hf hKf) hre
    (integral_norm_sub_sq_pos p (ne_const_of_mulVec_eq (S.rowStochastic p) h1 hf hKf))
    (isLocalEigenfunction_rule S ha q₀ p hcont hKf) r
  simpa only [deviation_rule] using hmain

end Persistent

end CovarianceLoss.SpectralCollapse
