import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CovarianceLoss.SpectralCollapse.TangentEigenvalue













namespace CovarianceLoss.SpectralCollapse

open Matrix CovarianceLoss.GaussianInterval

variable {k : ℕ} {δ : ℝ}

 
noncomputable def flipMatrix (k : ℕ) (δ : ℝ) : Matrix (Fin k → Bool) (Fin k → Bool) ℝ :=
  Matrix.of fun x y => δ ^ hammingDist x y * (1 - δ) ^ (k - hammingDist x y)

 
theorem flipMatrix_apply (x y : Fin k → Bool) :
    flipMatrix k δ x y = ∏ m, if x m = y m then 1 - δ else δ := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun m => x m = y m)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : hammingDist x y = (Finset.univ.filter fun m => ¬ x m = y m).card := rfl
  have h3 : (Finset.univ.filter fun m => x m = y m).card = k - hammingDist x y := by omega
  rw [h3, ← h2, mul_comm]
  rfl

theorem flipMatrix_diag (x : Fin k → Bool) : flipMatrix k δ x x = (1 - δ) ^ k := by
  rw [flipMatrix_apply]
  simp

theorem flipMatrix_symm : (flipMatrix k δ)ᵀ = flipMatrix k δ := by
  ext x y
  rw [transpose_apply, flipMatrix_apply, flipMatrix_apply]
  exact Finset.prod_congr rfl fun m _ => by simp only [eq_comm]

 
noncomputable def walsh (S : Finset (Fin k)) (x : Fin k → Bool) : ℝ :=
  (-1) ^ ∑ m ∈ S, if x m then 1 else 0

theorem walsh_eq_prod (S : Finset (Fin k)) (x : Fin k → Bool) :
    walsh S x = ∏ m, if m ∈ S then (if x m then -1 else 1) else 1 := by
  rw [walsh, ← Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem, Finset.univ_inter]
  exact Finset.prod_congr rfl fun m _ => by split_ifs <;> simp

 
theorem sum_prod_bool {A : Type*} [CommRing A] (g : Fin k → Bool → A) :
    ∑ y : Fin k → Bool, ∏ m, g m (y m) = ∏ m, (g m true + g m false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl fun m _ => Fintype.sum_bool _

 
theorem flipMatrix_mulVec_walsh (S : Finset (Fin k)) :
    flipMatrix k δ *ᵥ walsh S = (1 - 2 * δ) ^ S.card • walsh S := by
  funext x
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have h1 (y : Fin k → Bool) : flipMatrix k δ x y * walsh S y =
      ∏ m, ((if x m = y m then 1 - δ else δ) *
        (if m ∈ S then (if y m then -1 else 1) else 1)) := by
    rw [flipMatrix_apply, walsh_eq_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [sum_prod_bool fun m b => (if x m = b then 1 - δ else δ) *
    (if m ∈ S then (if b then -1 else 1) else 1)]
  have h2 (m : Fin k) : (if x m = true then 1 - δ else δ) *
        (if m ∈ S then (if true then -1 else 1) else 1) +
      (if x m = false then 1 - δ else δ) * (if m ∈ S then (if false then -1 else 1) else 1) =
      (if m ∈ S then 1 - 2 * δ else 1) * (if m ∈ S then (if x m then -1 else 1) else 1) := by
    cases x m <;> by_cases hm : m ∈ S <;> simp [hm] <;> ring
  rw [Finset.prod_congr rfl fun m _ => h2 m, Finset.prod_mul_distrib, ← walsh_eq_prod,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem walsh_empty (x : Fin k → Bool) : walsh ∅ x = 1 := by
  simp [walsh]

 
theorem sum_walsh {S : Finset (Fin k)} (hS : S.Nonempty) : ∑ x, walsh S x = 0 := by
  simp only [walsh_eq_prod]
  rw [sum_prod_bool fun m b => if m ∈ S then (if b then (-1 : ℝ) else 1) else 1]
  obtain ⟨m, hm⟩ := hS
  exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

 
theorem sum_walsh_mul_walsh (x y : Fin k → Bool) :
    ∑ S, walsh S x * walsh S y = if x = y then 2 ^ k else 0 := by
  have h1 (S : Finset (Fin k)) : walsh S x * walsh S y =
      ∏ m ∈ S, (if x m then (-1 : ℝ) else 1) * (if y m then -1 else 1) := by
    rw [walsh_eq_prod, walsh_eq_prod, ← Finset.prod_mul_distrib, ← Finset.univ_inter S,
      ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Finset.univ_inter]
    split_ifs <;> simp
  simp only [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst hxy
    rw [Finset.prod_congr rfl fun m _ => show (1 : ℝ) + (if x m then (-1 : ℝ) else 1) *
      (if x m then -1 else 1) = 2 by split_ifs <;> norm_num]
    simp
  · obtain ⟨m, hm⟩ := Function.ne_iff.1 hxy
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    cases hx : x m <;> cases hy : y m <;> simp [hx, hy] at hm ⊢

 
theorem sum_walsh_mul_walsh_of_sets (S T : Finset (Fin k)) :
    ∑ x, walsh S x * walsh T x = if S = T then 2 ^ k else 0 := by
  have h1 (x : Fin k → Bool) : walsh S x * walsh T x =
      ∏ m, ((if m ∈ S then (if x m then (-1 : ℝ) else 1) else 1) *
        (if m ∈ T then (if x m then -1 else 1) else 1)) := by
    rw [walsh_eq_prod, walsh_eq_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [sum_prod_bool fun m b => (if m ∈ S then (if b then (-1 : ℝ) else 1) else 1) *
    (if m ∈ T then (if b then -1 else 1) else 1)]
  rcases eq_or_ne S T with rfl | hST
  · rw [ite_eq_left rfl, Finset.prod_congr rfl fun m _ => show _ = (2 : ℝ) by
      by_cases hm : m ∈ S <;> simp [hm] <;> norm_num]
    simp
  · rw [ite_eq_right hST]
    obtain ⟨m, hm⟩ : ∃ m, ¬ (m ∈ S ↔ m ∈ T) := by
      by_contra hcon
      push Not at hcon
      exact hST (Finset.ext hcon)
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    by_cases hS : m ∈ S <;> by_cases hT : m ∈ T <;> simp [hS, hT] at hm ⊢

 
theorem flipMatrix_mem_rowStochastic (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    flipMatrix k δ ∈ rowStochastic ℝ (Fin k → Bool) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun x y => ?_, fun x => ?_⟩
  · rw [flipMatrix_apply]
    refine Finset.prod_nonneg fun m _ => ?_
    split_ifs <;> linarith
  · have h := congrFun (flipMatrix_mulVec_walsh (k := k) (δ := δ) ∅) x
    simpa [mulVec, dotProduct, walsh_empty] using h

 
theorem sum_erase_flipMatrix (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x : Fin k → Bool) :
    ∑ y ∈ Finset.univ.erase x, flipMatrix k δ x y = 1 - (1 - δ) ^ k := by
  have h := sum_row_of_mem_rowStochastic (flipMatrix_mem_rowStochastic (k := k) h0 h1) x
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), flipMatrix_diag] at h
  linarith

 
theorem isTangentEigenvalue_flipMatrix_iff {lam : ℂ} :
    IsTangentEigenvalue (flipMatrix k δ) lam ↔
      ∃ S : Finset (Fin k), S.Nonempty ∧ lam = ((1 - 2 * δ) ^ S.card : ℝ) := by
  have hwalsh (S : Finset (Fin k)) : (flipMatrix k δ).map ((↑) : ℝ → ℂ) *ᵥ (fun x => (walsh S x : ℂ)) =
      (((1 - 2 * δ) ^ S.card : ℝ) : ℂ) • fun x => (walsh S x : ℂ) := by
    funext x
    have h := congrArg ((↑) : ℝ → ℂ) (congrFun (flipMatrix_mulVec_walsh (k := k) (δ := δ) S) x)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at h
    simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using h
  have hsymm : ((flipMatrix k δ).map ((↑) : ℝ → ℂ))ᵀ = (flipMatrix k δ).map ((↑) : ℝ → ℂ) := by
    rw [← transpose_map, flipMatrix_symm]
  constructor
  · rintro ⟨v, hv, hsum, hKv⟩
     
    have hcoef (S : Finset (Fin k)) : lam * ∑ x, (walsh S x : ℂ) * v x =
        (((1 - 2 * δ) ^ S.card : ℝ) : ℂ) * ∑ x, (walsh S x : ℂ) * v x := by
      have h1 : (fun x => (walsh S x : ℂ)) ⬝ᵥ (lam • v) =
          (((1 - 2 * δ) ^ S.card : ℝ) : ℂ) * ((fun x => (walsh S x : ℂ)) ⬝ᵥ v) := by
        rw [← hKv, dotProduct_mulVec, vecMul_transpose, hwalsh, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_smul, smul_eq_mul] at h1
      exact h1
    have hex : ∃ S : Finset (Fin k), ∑ x, (walsh S x : ℂ) * v x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hv (funext fun y => ?_)
      have h1 : ∑ S : Finset (Fin k), (walsh S y : ℂ) * ∑ x, (walsh S x : ℂ) * v x =
          (2 : ℂ) ^ k * v y := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 (x : Fin k → Bool) : ∑ S : Finset (Fin k), (walsh S y : ℂ) * ((walsh S x : ℂ) * v x) =
            (if y = x then (2 : ℂ) ^ k else 0) * v x := by
          have h3 := congrArg ((↑) : ℝ → ℂ) (sum_walsh_mul_walsh y x)
          rw [Complex.ofReal_sum] at h3
          simp only [Complex.ofReal_mul] at h3
          simp only [← mul_assoc]
          rw [← Finset.sum_mul, h3]
          split_ifs <;> simp
        simp only [h2]
        simp
      simp only [hcon, mul_zero, Finset.sum_const_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ two_ne_zero)
    obtain ⟨S, hS⟩ := hex
    refine ⟨S, Finset.ne_empty_iff_nonempty.1 fun h => hS ?_, mul_right_cancel₀ hS (hcoef S)⟩
    subst h
    simpa [walsh_empty] using hsum
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun x => (walsh S x : ℂ), fun h => ?_, ?_, ?_⟩
    · have h1 := congrFun h fun _ => false
      simp [walsh] at h1
    · rw [← Complex.ofReal_sum, sum_walsh hS, Complex.ofReal_zero]
    · rw [hsymm, hwalsh]

 
noncomputable def walshMatrix (k : ℕ) : Matrix (Fin k → Bool) (Finset (Fin k)) ℝ :=
  Matrix.of fun x S => walsh S x

theorem walshMatrix_mul_transpose : walshMatrix k * (walshMatrix k)ᵀ = (2 : ℝ) ^ k • 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  refine (sum_walsh_mul_walsh x y).trans ?_
  split_ifs <;> simp

theorem transpose_mul_walshMatrix : (walshMatrix k)ᵀ * walshMatrix k = (2 : ℝ) ^ k • 1 := by
  ext S T
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  refine (sum_walsh_mul_walsh_of_sets S T).trans ?_
  split_ifs <;> simp

theorem flipMatrix_mul_walshMatrix :
    flipMatrix k δ * walshMatrix k =
      walshMatrix k * diagonal fun S : Finset (Fin k) => (1 - 2 * δ) ^ S.card := by
  ext x S
  rw [mul_diagonal]
  have h := congrFun (flipMatrix_mulVec_walsh (k := k) (δ := δ) S) x
  rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h
  exact h



theorem charpoly_flipMatrix : (flipMatrix k δ).charpoly =
    ∏ j ∈ Finset.range (k + 1),
      (Polynomial.X - Polynomial.C ((1 - 2 * δ) ^ j)) ^ k.choose j := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  set D : Matrix (Finset (Fin k)) (Finset (Fin k)) ℝ :=
    diagonal fun S : Finset (Fin k) => (1 - 2 * δ) ^ S.card with hD
  have h1 : flipMatrix k δ = walshMatrix k * (((2 : ℝ) ^ k)⁻¹ • (D * (walshMatrix k)ᵀ)) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← flipMatrix_mul_walshMatrix, Matrix.mul_assoc,
      walshMatrix_mul_transpose, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ h2,
      one_smul]
  have hcard : Fintype.card (Finset (Fin k)) = Fintype.card (Fin k → Bool) := by simp
  rw [h1, charpoly_mul_comm_of_le _ _ hcard.le, hcard, Nat.sub_self, pow_zero, one_mul,
    Matrix.smul_mul, Matrix.mul_assoc, transpose_mul_walshMatrix, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ h2, one_smul, hD, charpoly_diagonal, ← Finset.powerset_univ,
    Finset.prod_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_powersetCard j Finset.univ
    fun j => Polynomial.X - Polynomial.C ((1 - 2 * δ) ^ j), Finset.card_univ, Fintype.card_fin]

 
theorem sum_coef_smul_walsh (v : (Fin k → Bool) → ℝ) :
    ∑ S : Finset (Fin k), (((2 : ℝ) ^ k)⁻¹ * ∑ x, walsh S x * v x) • walsh S = v := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h1 : (walshMatrix k * (walshMatrix k)ᵀ) *ᵥ v = (2 : ℝ) ^ k • v := by
    rw [walshMatrix_mul_transpose, smul_mulVec, one_mulVec]
  rw [← mulVec_mulVec] at h1
  funext y
  have h3 := congrFun h1 y
  simp only [mulVec, dotProduct, transpose_apply, walshMatrix, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul] at h3
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ S : Finset (Fin k), ((2 : ℝ) ^ k)⁻¹ * (∑ x, walsh S x * v x) * walsh S y
      = ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k), walsh S y * ∑ x, walsh S x * v x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = v y := by rw [h3, inv_mul_cancel_left₀ h2]

 
theorem mem_span_walsh_iff (v : (Fin k → Bool) → ℝ) :
    v ∈ Submodule.span ℝ {w | ∃ S : Finset (Fin k), S.Nonempty ∧ w = walsh S} ↔ ∑ x, v x = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨S, hS, rfl⟩ := hw
      exact sum_walsh hS
    | zero => simp
    | add u w _ _ hu hw => simp only [Pi.add_apply, Finset.sum_add_distrib, hu, hw, add_zero]
    | smul c w _ hw => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw, mul_zero]
  · intro hv
    rw [← sum_coef_smul_walsh v]
    refine Submodule.sum_mem _ fun S _ => ?_
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [walsh_empty, hv]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)

 
theorem linearIndependent_walsh :
    LinearIndependent ℝ (fun S : Finset (Fin k) => walsh S) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have h1 : ∑ x, walsh T x * (∑ S, g S • walsh S) x = g T * 2 ^ k := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 (S : Finset (Fin k)) : ∑ x, walsh T x * (g S * walsh S x) =
        g S * if T = S then 2 ^ k else 0 := by
      rw [← sum_walsh_mul_walsh_of_sets, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [h2]
    simp
  rw [hg] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right (by positivity)

section Threshold

 
theorem isTangentEigenvalue_flipMatrix_iff_pow {lam : ℂ} :
    IsTangentEigenvalue (flipMatrix k δ) lam ↔
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ lam = ((1 - 2 * δ) ^ j : ℝ) := by
  rw [isTangentEigenvalue_flipMatrix_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.card, hS.card_pos, by simpa using S.card_le_univ, rfl⟩
  · rintro ⟨j, h1, hjk, rfl⟩
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (show j ≤ (Finset.univ : Finset (Fin k)).card by simpa using hjk)
    exact ⟨S, Finset.card_pos.1 (by omega), by rw [hS]⟩

 
theorem isLeast_tangentEigenvalue_flipMatrix (hk : k ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    IsLeast {r : ℝ | IsTangentEigenvalue (flipMatrix k δ) r} ((1 - 2 * δ) ^ k) := by
  constructor
  · exact isTangentEigenvalue_flipMatrix_iff_pow.2 ⟨k, by omega, le_rfl, rfl⟩
  · rintro r hr
    obtain ⟨j, -, hjk, hj⟩ := isTangentEigenvalue_flipMatrix_iff_pow.1 hr
    rw [Complex.ofReal_inj.1 hj]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) hjk

 
theorem pow_le_half_iff (hk : k ≠ 0) (h1 : δ ≤ 1 / 2) :
    (1 - 2 * δ) ^ k ≤ 1 / 2 ↔ (1 - (2 : ℝ) ^ (-(1 / (k : ℝ)))) / 2 ≤ δ := by
  have h2 : ((2 : ℝ) ^ (-(1 / (k : ℝ)))) ^ k = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hk), Real.rpow_neg_one, one_div]
  rw [← h2, pow_le_pow_iff_left₀ (by linarith) (by positivity) hk]
  constructor <;> intro h <;> linarith

 
theorem pow_quarter_one : (1 - 2 * (1 / 4 : ℝ)) ^ 1 = 1 / 2 := by norm_num

 
theorem pow_quarter_lt (hk : 2 ≤ k) : (1 - 2 * (1 / 4 : ℝ)) ^ k < 1 / 2 := by
  calc (1 - 2 * (1 / 4 : ℝ)) ^ k ≤ (1 - 2 * (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ < 1 / 2 := by norm_num

 
theorem sum_erase_flipMatrix_lt_half (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hthr : 1 / 2 < (1 - 2 * δ) ^ k) (x : Fin k → Bool) :
    ∑ y ∈ Finset.univ.erase x, flipMatrix k δ x y < 1 / 2 := by
  rw [sum_erase_flipMatrix h0 (by linarith)]
  have h2 : (1 - 2 * δ) ^ k ≤ (1 - δ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  linarith

end Threshold

end CovarianceLoss.SpectralCollapse
