import CovarianceLoss.Intervention.DeficitTrace
import CovarianceLoss.Intervention.GammaBerryEsseen












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet

section Cumulant

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}

 
noncomputable def fourthCumulant (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 4 ∂μ - 3 * Var[X; μ] ^ 2

theorem integral_sub_mean_pow_four (X : Ω → ℝ) (μ : Measure Ω) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 4 ∂μ = fourthCumulant X μ + 3 * Var[X; μ] ^ 2 := by
  rw [fourthCumulant, sub_add_cancel]

theorem fourthCumulant_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    fourthCumulant (fun ω => c * X ω) μ = c ^ 4 * fourthCumulant X μ := by
  have h (ω : Ω) : (c * X ω - ∫ ω', c * X ω' ∂μ) ^ 4 = c ^ 4 * (X ω - ∫ ω', X ω' ∂μ) ^ 4 := by
    rw [integral_const_mul]
    ring
  rw [fourthCumulant, integral_congr_ae (ae_of_all _ h), integral_const_mul, variance_const_mul,
    fourthCumulant]
  ring

 
theorem integral_add_five {f₀ f₁ f₂ f₃ f₄ : Ω → ℝ} (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (c₁ c₂ c₃ : ℝ) :
    ∫ ω, (f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω + f₄ ω) ∂μ =
      ∫ ω, f₀ ω ∂μ + c₁ * ∫ ω, f₁ ω ∂μ + c₂ * ∫ ω, f₂ ω ∂μ + c₃ * ∫ ω, f₃ ω ∂μ +
        ∫ ω, f₄ ω ∂μ := by
  have i1 : Integrable (fun ω => f₀ ω + c₁ * f₁ ω) μ := h₀.add (h₁.const_mul c₁)
  have i2 : Integrable (fun ω => f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω) μ := i1.add (h₂.const_mul c₂)
  have i3 : Integrable (fun ω => f₀ ω + c₁ * f₁ ω + c₂ * f₂ ω + c₃ * f₃ ω) μ :=
    i2.add (h₃.const_mul c₃)
  rw [integral_add i3 h₄, integral_add i2 (h₃.const_mul c₃), integral_add i1 (h₂.const_mul c₂),
    integral_add h₀ (h₁.const_mul c₁), integral_const_mul, integral_const_mul, integral_const_mul]

 
theorem memLp_four_of_integrable (hX : AEStronglyMeasurable X μ)
    (h : Integrable (fun ω => X ω ^ 4) μ) : MemLp X 4 μ := by
  refine (integrable_norm_rpow_iff hX (by norm_num) (by norm_num)).1 (h.congr (ae_of_all _
    fun ω => ?_))
  have h1 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by simp
  change X ω ^ 4 = ‖X ω‖ ^ (4 : ENNReal).toReal
  rw [h1, Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (by decide)]

 
theorem integrable_pow_of_memLp_four [IsFiniteMeasure μ] (hX : MemLp X 4 μ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun ω => X ω ^ k) μ := by
  have h1 : MemLp X k μ := hX.mono_exponent (by exact_mod_cast hk)
  refine (h1.integrable_norm_pow').mono' (hX.aestronglyMeasurable.pow k) (ae_of_all _ fun ω => ?_)
  rw [norm_pow]

theorem fourthCumulant_sub_const [IsProbabilityMeasure μ] (hX : Integrable X μ) (c : ℝ) :
    fourthCumulant (fun ω => X ω - c) μ = fourthCumulant X μ := by
  have h : ∫ ω, (X ω - c) ∂μ = ∫ ω, X ω ∂μ - c := by
    rw [integral_sub hX (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [fourthCumulant, fourthCumulant, variance_sub_const hX.aestronglyMeasurable, h]
  simp only [sub_sub_sub_cancel_right]

 
theorem fourthCumulant_add [IsProbabilityMeasure μ] (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (h : IndepFun X Y μ) :
    fourthCumulant (fun ω => X ω + Y ω) μ = fourthCumulant X μ + fourthCumulant Y μ := by
  have hX1 : Integrable X μ := hX.integrable (by norm_num)
  have hY1 : Integrable Y μ := hY.integrable (by norm_num)
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 μ := hY.mono_exponent (by norm_num)
  set p := ∫ ω, X ω ∂μ with hp
  set q := ∫ ω, Y ω ∂μ with hq
  have hU : MemLp (fun ω => X ω - p) 4 μ := hX.sub (memLp_const p)
  have hV : MemLp (fun ω => Y ω - q) 4 μ := hY.sub (memLp_const q)
  have hind (j k : ℕ) : IndepFun (fun ω => (X ω - p) ^ j) (fun ω => (Y ω - q) ^ k) μ :=
    h.comp (φ := fun t => (t - p) ^ j) (ψ := fun t => (t - q) ^ k) (by fun_prop) (by fun_prop)
  have hprod {j k : ℕ} (hj : j ≤ 4) (hk : k ≤ 4) :
      Integrable (fun ω => (X ω - p) ^ j * (Y ω - q) ^ k) μ ∧
        ∫ ω, (X ω - p) ^ j * (Y ω - q) ^ k ∂μ =
          (∫ ω, (X ω - p) ^ j ∂μ) * ∫ ω, (Y ω - q) ^ k ∂μ := by
    have h1 := integrable_pow_of_memLp_four hU hj
    have h2 := integrable_pow_of_memLp_four hV hk
    exact ⟨(hind j k).integrable_mul h1 h2, (hind j k).integral_fun_mul_eq_mul_integral
      h1.aestronglyMeasurable h2.aestronglyMeasurable⟩
  have hU0 : ∫ ω, (X ω - p) ^ 1 ∂μ = 0 := by
    simp only [pow_one]
    rw [integral_sub hX1 (integrable_const p), integral_const, probReal_univ, one_smul, sub_self]
  have hV0 : ∫ ω, (Y ω - q) ^ 1 ∂μ = 0 := by
    simp only [pow_one]
    rw [integral_sub hY1 (integrable_const q), integral_const, probReal_univ, one_smul, sub_self]
  have hUv : ∫ ω, (X ω - p) ^ 2 ∂μ = Var[X; μ] :=
    (variance_eq_integral hX1.aemeasurable).symm
  have hVv : ∫ ω, (Y ω - q) ^ 2 ∂μ = Var[Y; μ] :=
    (variance_eq_integral hY1.aemeasurable).symm
  have hexp (ω : Ω) : (X ω + Y ω - (p + q)) ^ 4 = (X ω - p) ^ 4 +
      4 * ((X ω - p) ^ 3 * (Y ω - q) ^ 1) + 6 * ((X ω - p) ^ 2 * (Y ω - q) ^ 2) +
        4 * ((X ω - p) ^ 1 * (Y ω - q) ^ 3) + (Y ω - q) ^ 4 := by
    ring
  have h31 := hprod (j := 3) (k := 1) (by norm_num) (by norm_num)
  have h22 := hprod (j := 2) (k := 2) (by norm_num) (by norm_num)
  have h13 := hprod (j := 1) (k := 3) (by norm_num) (by norm_num)
  have hsum : ∫ ω, (X ω + Y ω - (p + q)) ^ 4 ∂μ =
      ∫ ω, (X ω - p) ^ 4 ∂μ + 6 * (Var[X; μ] * Var[Y; μ]) + ∫ ω, (Y ω - q) ^ 4 ∂μ := by
    rw [integral_congr_ae (ae_of_all _ hexp),
      integral_add_five (integrable_pow_of_memLp_four hU le_rfl) h31.1 h22.1 h13.1
        (integrable_pow_of_memLp_four hV le_rfl), h31.2, h22.2, h13.2, hU0, hV0, hUv, hVv]
    ring
  rw [fourthCumulant, integral_add hX1 hY1, hsum, h.variance_fun_add hX2 hY2, fourthCumulant,
    fourthCumulant]
  ring

 
theorem fourthCumulant_sum [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 4 μ) (h : iIndepFun X μ) (s : Finset ι) :
    fourthCumulant (fun ω => ∑ i ∈ s, X i ω) μ = ∑ i ∈ s, fourthCumulant (X i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Ω => (0 : ℝ)) = 0 := rfl
    simp only [Finset.sum_empty, fourthCumulant, h0, variance_zero]
    simp
  | insert i s hi ih =>
    have h1 : IndepFun (X i) (fun ω => ∑ j ∈ s, X j ω) μ := by
      have h2 := (h.indepFun_finsetSum_of_notMem₀ (fun j => (hX j).aemeasurable) hi).symm
      convert h2 using 1
      funext ω
      rw [Finset.sum_apply]
    simp only [Finset.sum_insert hi]
    rw [fourthCumulant_add (hX i) (memLp_finsetSum s fun j _ => hX j) h1, ih]



theorem integral_abs_sub_mean_pow_three_le [IsProbabilityMeasure μ] (hX : MemLp X 4 μ) :
    Integrable (fun ω => |X ω - ∫ ω', X ω' ∂μ| ^ 3) μ ∧
      ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ 3 ∂μ ≤
        √Var[X; μ] * √(∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 4 ∂μ) := by
  set p := ∫ ω, X ω ∂μ with hp
  have hU : MemLp (fun ω => X ω - p) 4 μ := hX.sub (memLp_const p)
  have hU2 : MemLp (fun ω => X ω - p) 2 μ := hU.mono_exponent (by norm_num)
  have h4 := integrable_pow_of_memLp_four hU le_rfl
  have hW : MemLp (fun ω => (X ω - p) ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hU.aestronglyMeasurable.pow 2)).2 ?_
    refine h4.congr (ae_of_all _ fun ω => ?_)
    change (X ω - p) ^ 4 = ((X ω - p) ^ 2) ^ 2
    ring
  have h3 (ω : Ω) : |X ω - p| ^ 3 = ‖X ω - p‖ * ‖(X ω - p) ^ 2‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    ring
  have hint : Integrable (fun ω => |X ω - p| ^ 3) μ := by
    have h5 : MemLp (fun ω => X ω - p) (3 : ℕ) μ := hU.mono_exponent (by norm_num)
    simpa only [Real.norm_eq_abs] using h5.integrable_norm_pow'
  refine ⟨hint, ?_⟩
  have h5 := integral_norm_mul_norm_le hU2 hW
  rw [integral_congr_ae (ae_of_all _ h3)]
  refine h5.trans (le_of_eq ?_)
  congr 2
  · rw [variance_eq_integral hX.aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      change ‖X ω - p‖ ^ 2 = (X ω - p) ^ 2
      rw [Real.norm_eq_abs, sq_abs])
  · exact integral_congr_ae (ae_of_all _ fun ω => by
      change ‖(X ω - p) ^ 2‖ ^ 2 = (X ω - p) ^ 4
      rw [Real.norm_eq_abs, sq_abs]
      ring)

end Cumulant

section Gamma

theorem memLp_four_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun x : ℝ => x) 4 (gammaMeasure0 a 1) :=
  memLp_four_of_integrable measurable_id.aestronglyMeasurable (integrable_pow_gammaMeasure0 ha 4)

 
theorem fourthCumulant_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) :
    fourthCumulant (fun x : ℝ => x) (gammaMeasure0 a 1) = 6 * a := by
  have := isProbabilityMeasure_gammaMeasure0 ha one_pos
  have hi (k : ℕ) := integrable_pow_gammaMeasure0 ha k
  have hexp (x : ℝ) : (x - a) ^ 4 =
      x ^ 4 + -(4 * a) * x ^ 3 + 6 * a ^ 2 * x ^ 2 + -(4 * a ^ 3) * x ^ 1 + a ^ 4 := by
    ring
  have h1 : ∫ x, (x - a) ^ 4 ∂(gammaMeasure0 a 1) = 3 * a ^ 2 + 6 * a := by
    simp only [hexp]
    rw [integral_add_five (hi 4) (hi 3) (hi 2) (hi 1) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    simp only [integral_pow_gammaMeasure0 ha, ascPochhammer_succ_eval, ascPochhammer_zero,
      Polynomial.eval_one]
    push_cast
    ring
  rw [fourthCumulant, integral_gammaMeasure0 ha, h1, variance_gammaMeasure0 ha]
  ring

variable {J : Type*} [Fintype J] {α : J → ℝ}

theorem memLp_four_gammaTerm (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) (j : J) :
    MemLp (fun y : J → ℝ => β j * (y j - α j)) 4 (gammaVectorMeasure α) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h : MemLp (fun x : ℝ => β j * (x - α j)) 4 (gammaMeasure0 (α j) 1) :=
    ((memLp_four_gammaMeasure0 (hα j)).sub (memLp_const _)).const_mul _
  exact h.comp_measurePreserving (measurePreserving_eval (fun j => gammaMeasure0 (α j) 1) j)

theorem memLp_four_gammaSum (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) :
    MemLp (gammaSum β α) 4 (gammaVectorMeasure α) :=
  memLp_finsetSum Finset.univ fun j _ => memLp_four_gammaTerm hα β j

theorem integral_gammaSum (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) :
    ∫ y, gammaSum β α y ∂(gammaVectorMeasure α) = 0 := by
  have := isProbabilityMeasure_gammaVectorMeasure hα
  simp only [gammaSum]
  rw [integral_finsetSum _ fun j _ => (memLp_gammaTerm hα β j).integrable one_le_two]
  exact Finset.sum_eq_zero fun j _ => integral_gammaTerm hα β j

theorem variance_gammaSum (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) :
    Var[gammaSum β α; gammaVectorMeasure α] = ∑ j, β j ^ 2 * α j := by
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have h1 : gammaSum β α = ∑ j, fun y : J → ℝ => β j * (y j - α j) := by
    funext y
    rw [Finset.sum_apply, gammaSum]
  rw [h1, IndepFun.variance_sum (fun j _ => memLp_gammaTerm hα β j)
    fun i _ j _ hij => (iIndepFun_gammaTerm hα β).indepFun hij]
  exact Finset.sum_congr rfl fun j _ => variance_gammaTerm hα β j



theorem fourthCumulant_gammaSum (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) :
    fourthCumulant (gammaSum β α) (gammaVectorMeasure α) = 6 * ∑ j, β j ^ 4 * α j := by
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h1 (j : J) : fourthCumulant (fun y : J → ℝ => β j * (y j - α j)) (gammaVectorMeasure α) =
      6 * (β j ^ 4 * α j) := by
    have h2 : Integrable (fun y : J → ℝ => y j) (gammaVectorMeasure α) :=
      integrable_eval_gammaVector hα j (g := fun x => x)
        ((memLp_two_gammaMeasure0 (hα j)).integrable one_le_two)
    have h3 : fourthCumulant (fun y : J → ℝ => y j) (gammaVectorMeasure α) =
        fourthCumulant (fun x : ℝ => x) (gammaMeasure0 (α j) 1) := by
      rw [fourthCumulant, fourthCumulant, variance_eval_gammaVector hα j (g := fun x => x)
        measurable_id, integral_eval_gammaVector hα j (g := fun x => x)
        measurable_id.aestronglyMeasurable]
      rw [integral_eval_gammaVector hα j
        (g := fun x => (x - ∫ x, x ∂(gammaMeasure0 (α j) 1)) ^ 4) (by fun_prop)]
    rw [fourthCumulant_const_mul, fourthCumulant_sub_const h2, h3,
      fourthCumulant_gammaMeasure0 (hα j)]
    ring
  have h4 := fourthCumulant_sum (memLp_four_gammaTerm hα β) (iIndepFun_gammaTerm hα β) Finset.univ
  simp only [h1] at h4
  rw [Finset.mul_sum]
  exact h4

end Gamma

end CovarianceLoss.Intervention
