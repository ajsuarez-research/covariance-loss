import CovarianceLoss.Lyapunov
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed

namespace CovarianceLoss.CovarianceOrder

open Matrix Filter
open scoped Topology Matrix.Norms.Frobenius

theorem cayley_norm_lt_one {z : ℂ} (hz : 0 < z.re) : ‖(z - 1) / (z + 1)‖ < 1 := by
  have hden : 0 < ‖z + 1‖ := by
    rw [norm_pos_iff]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [Complex.norm_div]
  apply (div_lt_one₀ hden).mpr
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  nlinarith

theorem tendsto_pow_zero_of_spectralRadius_lt_one {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} (h : spectralRadius ℂ a < 1) :
    Tendsto (fun k : ℕ => a ^ k) atTop (𝓝 0) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius] at h
  have hg : gelfandRadius a < 1 := ENNReal.ofReal_lt_one.mp h
  obtain ⟨r, hgr, hr⟩ := exists_between hg
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hgr
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg a).trans hgr.le
  have hgeom : Tendsto (fun k : ℕ => C * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) hbound hgeom

theorem cayley_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B R : Matrix n n ℂ} (hRr : (B + 1) * R = 1) (hRl : R * (B + 1) = 1)
    (hB : ∀ z ∈ spectrum ℂ B, 0 < z.re) : spectralRadius ℂ ((B - 1) * R) < 1 := by
  have hRunit : IsUnit R := ⟨⟨R, B + 1, hRl, hRr⟩, rfl⟩
  have hC : (B - 1) * R = 1 - 2 * R := by
    calc
      (B - 1) * R = (B + 1) * R - 2 * R := by noncomm_ring
      _ = 1 - 2 * R := by rw [hRr]
  have hFactor (μ : ℂ) : algebraMap ℂ (Matrix n n ℂ) μ - (B - 1) * R =
      (algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B + algebraMap ℂ (Matrix n n ℂ) (μ + 1)) * R := by
    calc
      algebraMap ℂ (Matrix n n ℂ) μ - (B - 1) * R =
          algebraMap ℂ (Matrix n n ℂ) μ * ((B + 1) * R) - (B - 1) * R := by
        rw [hRr, Matrix.mul_one]
      _ = (algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B +
          algebraMap ℂ (Matrix n n ℂ) (μ + 1)) * R := by
        rw [map_sub, map_add, map_one]
        noncomm_ring
  apply spectrum.spectralRadius_lt_of_forall_lt
  intro μ hμ
  rw [← ofReal_norm, ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
  have hμne : μ ≠ 1 := by
    intro hμ1
    subst μ
    have hnon := spectrum.mem_iff.mp hμ
    have htwo : IsUnit (2 * R) := by
      have h : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
      have htwo' : IsUnit (2 : Matrix n n ℂ) := by
        simpa only [map_ofNat] using h.map (algebraMap ℂ (Matrix n n ℂ))
      exact htwo'.mul hRunit
    apply hnon
    have heq : algebraMap ℂ (Matrix n n ℂ) (1 : ℂ) - (B - 1) * R = 2 * R := by
      rw [map_one, hC]
      noncomm_ring
    rw [heq]
    exact htwo
  have hFnonunit : ¬IsUnit (algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B +
      algebraMap ℂ (Matrix n n ℂ) (μ + 1)) := by
    intro hF
    apply spectrum.mem_iff.mp hμ
    rw [hFactor]
    exact hF.mul hRunit
  let z := (μ + 1) / (1 - μ)
  have hδ : IsUnit (algebraMap ℂ (Matrix n n ℂ) (μ - 1)) := by
    have h : IsUnit (μ - 1 : ℂ) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hμne)
    exact h.map (algebraMap ℂ (Matrix n n ℂ))
  have hzscalar : (μ - 1) * z = -(μ + 1) := by
    dsimp [z]
    have hden : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμne)
    field_simp [hden, sub_ne_zero.mpr hμne]
    ring
  have hFactorScalar : algebraMap ℂ (Matrix n n ℂ) (μ - 1) *
      (B - algebraMap ℂ (Matrix n n ℂ) z) =
      algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B + algebraMap ℂ (Matrix n n ℂ) (μ + 1) := by
    calc
      algebraMap ℂ (Matrix n n ℂ) (μ - 1) * (B - algebraMap ℂ (Matrix n n ℂ) z) =
          algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B -
            algebraMap ℂ (Matrix n n ℂ) ((μ - 1) * z) := by rw [map_mul]; noncomm_ring
      _ = algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B -
          algebraMap ℂ (Matrix n n ℂ) (-(μ + 1)) := by rw [hzscalar]
      _ = algebraMap ℂ (Matrix n n ℂ) (μ - 1) * B +
          algebraMap ℂ (Matrix n n ℂ) (μ + 1) := by simp [map_neg]; noncomm_ring
  have hzspec : z ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff]
    intro hzunit
    apply hFnonunit
    rw [← hFactorScalar]
    exact hδ.mul (IsUnit.sub_iff.mpr hzunit)
  have hzre : 0 < z.re := hB z hzspec
  have hzden : z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hμz : μ = (z - 1) / (z + 1) := by
    dsimp [z]
    have hden : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμne)
    field_simp [hzden, hden]
    ring
  rw [hμz]
  exact cayley_norm_lt_one hzre

theorem cayley_tendsto_pow_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B R : Matrix n n ℝ} (hRr : (B + 1) * R = 1) (hRl : R * (B + 1) = 1)
    (hB : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) :
    Tendsto (fun k : ℕ => ((B - 1) * R) ^ k) atTop (𝓝 0) := by
  have hmap_add (M N : Matrix n n ℝ) : (M + N).map Complex.ofRealHom =
      M.map Complex.ofRealHom + N.map Complex.ofRealHom := by ext i j; simp
  have hmap_sub (M N : Matrix n n ℝ) : (M - N).map Complex.ofRealHom =
      M.map Complex.ofRealHom - N.map Complex.ofRealHom := by ext i j; simp
  have hmap_one : (1 : Matrix n n ℝ).map Complex.ofRealHom = 1 := by
    ext i j
    simp [Matrix.one_apply]
  have hRrC : (B.map Complex.ofRealHom + 1) * R.map Complex.ofRealHom = 1 := by
    have h := congrArg (fun M : Matrix n n ℝ => M.map Complex.ofRealHom) hRr
    simpa only [Matrix.map_mul, hmap_add, hmap_one] using h
  have hRlC : R.map Complex.ofRealHom * (B.map Complex.ofRealHom + 1) = 1 := by
    have h := congrArg (fun M : Matrix n n ℝ => M.map Complex.ofRealHom) hRl
    simpa only [Matrix.map_mul, hmap_add, hmap_one] using h
  have hr : spectralRadius ℂ ((B.map Complex.ofRealHom - 1) * R.map Complex.ofRealHom) < 1 :=
    cayley_spectralRadius_lt_one hRrC hRlC hB
  have hlim := tendsto_pow_zero_of_spectralRadius_lt_one hr
  have hnorm (k : ℕ) : ‖((B.map Complex.ofRealHom - 1) * R.map Complex.ofRealHom) ^ k‖ =
      ‖((B - 1) * R) ^ k‖ := by
    have hmap : (B.map Complex.ofRealHom - 1) * R.map Complex.ofRealHom =
        ((B - 1) * R).map Complex.ofRealHom := by
      simp only [Matrix.map_mul, hmap_sub, hmap_one]
    rw [hmap, ← Matrix.map_pow]
    exact Matrix.frobenius_norm_map_eq _ _ (fun a => Complex.norm_real a)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hc := hlim.norm
  simp only [norm_zero] at hc
  simpa only [hnorm] using hc

theorem isUnit_add_one_of_complex_spectrum_pos {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) :
    IsUnit (B + 1) := by
  have hnot : (-1 : ℂ) ∉ spectrum ℂ (B.map Complex.ofRealHom) := by
    intro hz
    have h := hB (-1) hz
    norm_num at h
  have hunitC : IsUnit (algebraMap ℂ (Matrix n n ℂ) (-1) - B.map Complex.ofRealHom) :=
    spectrum.notMem_iff.mp hnot
  have hmap : (algebraMap ℝ (Matrix n n ℝ) (-1) - B).map Complex.ofRealHom =
      algebraMap ℂ (Matrix n n ℂ) (-1) - B.map Complex.ofRealHom := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  have hdet_ne : (algebraMap ℝ (Matrix n n ℝ) (-1) - B).det ≠ 0 := by
    intro hzero
    have hmapdet : ((algebraMap ℝ (Matrix n n ℝ) (-1) - B).map Complex.ofRealHom).det = 0 := by
      calc
        ((algebraMap ℝ (Matrix n n ℝ) (-1) - B).map Complex.ofRealHom).det =
            Complex.ofRealHom (algebraMap ℝ (Matrix n n ℝ) (-1) - B).det :=
          (RingHom.map_det Complex.ofRealHom _).symm
        _ = 0 := by rw [hzero, map_zero]
    rw [hmap] at hmapdet
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunitC).ne_zero hmapdet
  have hunitR : IsUnit (algebraMap ℝ (Matrix n n ℝ) (-1) - B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have heq : algebraMap ℝ (Matrix n n ℝ) (-1) - B = -(B + 1) := by
    rw [map_neg, map_one]
    noncomm_ring
  rw [heq] at hunitR
  simpa using hunitR.neg

theorem continuous_lyapunov_posSemidef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B X Q : Matrix n n ℝ} (hB : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re)
    (hQ : Q.PosSemidef) (hX : B * X + X * Bᵀ = Q) : X.PosSemidef := by
  have hUnit := isUnit_add_one_of_complex_spectrum_pos hB
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  let R := (B + 1)⁻¹
  have hRr : (B + 1) * R = 1 := by
    dsimp [R]
    exact Matrix.mul_nonsing_inv _ hdet
  have hRl : R * (B + 1) = 1 := by
    dsimp [R]
    exact Matrix.nonsing_inv_mul _ hdet
  exact continuous_lyapunov_posSemidef_of_cayley hQ hRr hRl
    (cayley_tendsto_pow_zero hRr hRl hB) hX

theorem excessCovariance_posSemidef_of_stable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A S V : Matrix n n ℝ}
    (hB : ∀ z ∈ spectrum ℂ ((lyapunovShift A).map Complex.ofRealHom), 0 < z.re)
    (hS : S.PosSemidef) (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    (V - S).PosSemidef :=
  continuous_lyapunov_posSemidef hB (excessCovariance_posSemidef hS)
    (lyapunov_excess_identity A S V hV)

theorem lyapunovShift_spectrum_re {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    ∀ z ∈ spectrum ℂ ((lyapunovShift A).map Complex.ofRealHom), 0 < z.re := by
  intro z hz
  have hshift : algebraMap ℂ (Matrix n n ℂ) (2 : ℂ)⁻¹ + (lyapunovShift A).map Complex.ofRealHom =
      A.map Complex.ofRealHom := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [lyapunovShift, Matrix.algebraMap_matrix_apply]
    · simp [lyapunovShift, Matrix.algebraMap_matrix_apply, h]
  have hzA : z + (2 : ℂ)⁻¹ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    have h := (spectrum.add_mem_add_iff (R := ℂ)
      (a := (lyapunovShift A).map Complex.ofRealHom) (r := z) (s := (2 : ℂ)⁻¹)).mpr hz
    rwa [hshift] at h
  have h := hA (z + (2 : ℂ)⁻¹) hzA
  have hre : (z + (2 : ℂ)⁻¹).re = z.re + (2 : ℝ)⁻¹ := by simp
  rw [hre] at h
  linarith

theorem excessCovariance_posSemidef_of_gain_stable {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A S V : Matrix n n ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hS : S.PosSemidef) (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    (V - S).PosSemidef :=
  excessCovariance_posSemidef_of_stable (lyapunovShift_spectrum_re hA) hS hV

end CovarianceLoss.CovarianceOrder
