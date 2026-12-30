import CovarianceLoss.GaussianInterval.DirichletConjugacy
import CovarianceLoss.GaussianInterval.StickConjugacy





























open MeasureTheory ProbabilityTheory Set Function
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval
open scoped ENNReal

namespace CovarianceLoss.Ferguson

section Definition

variable {J : Type*} [Fintype J] {α : J → ℝ}




theorem map_div_sum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {Z : J → Ω → ℝ} (hZ : ∀ j, AEMeasurable (Z j) ρ)
    (hind : iIndepFun Z ρ) (hlaw : ∀ j, ρ.map (Z j) = gammaMeasure0 (α j) 1) :
    ρ.map (fun ω j => Z j ω / ∑ i, Z i ω) = gammaNormalizedLaw α := by
  have h1 : ρ.map (fun ω j => Z j ω) = gammaVectorMeasure α := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hZ).1 hind]
    simp only [hlaw]
    rfl
  rw [gammaNormalizedLaw, ← h1,
    AEMeasurable.map_map_of_aemeasurable measurable_gammaNormalized.aemeasurable
      (AEMeasurable.of_eval hZ)]
  rfl

end Definition

section Blocks

 
theorem exists_block {l : ℕ} {r : Fin (l + 1) → ℕ} (h0 : r 0 = 0) {j : ℕ}
    (hj : j < r (Fin.last l)) : ∃ i : Fin l, r i.castSucc ≤ j ∧ j < r i.succ := by
  have h : ∀ m (hm : m ≤ l), j < r ⟨m, Nat.lt_succ_of_le hm⟩ →
      ∃ i : Fin l, r i.castSucc ≤ j ∧ j < r i.succ := by
    intro m
    induction m with
    | zero =>
      intro _ h
      change j < r 0 at h
      rw [h0] at h
      exact absurd h (Nat.not_lt_zero j)
    | succ m ih =>
      intro hm h
      by_cases h1 : j < r ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
      · exact ih (Nat.le_of_succ_le hm) h1
      · exact ⟨⟨m, hm⟩, not_lt.1 h1, h⟩
  exact h l le_rfl hj

 
theorem block_unique {l : ℕ} {r : Fin (l + 1) → ℕ} (hr : StrictMono r) {j : ℕ} {i i' : Fin l}
    (h : r i.castSucc ≤ j ∧ j < r i.succ) (h' : r i'.castSucc ≤ j ∧ j < r i'.succ) : i = i' := by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd (lt_of_lt_of_le h.2
      ((hr.monotone (Fin.succ_le_castSucc_iff.2 h1)).trans h'.1)) (lt_irrefl j)
  · exact h1
  · exact absurd (lt_of_lt_of_le h'.2
      ((hr.monotone (Fin.succ_le_castSucc_iff.2 h1)).trans h.1)) (lt_irrefl j)





theorem map_blockSum_gammaNormalizedLaw {k l : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hs : 0 < ∑ j, α j) {r : Fin (l + 1) → ℕ} (hr : StrictMono r) (h0 : r 0 = 0)
    (hk : r (Fin.last l) = k) :
    (gammaNormalizedLaw α).map (fun w (i : Fin l) =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => r i.castSucc ≤ j ∧ (j : ℕ) < r i.succ), w j) =
      gammaNormalizedLaw fun i : Fin l =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => r i.castSucc ≤ j ∧ (j : ℕ) < r i.succ), α j := by
  have hex : ∀ j : Fin k, ∃ i : Fin l, r i.castSucc ≤ j ∧ (j : ℕ) < r i.succ :=
    fun j => exists_block h0 (hk ▸ j.isLt)
  choose f hf using hex
  have hfi : ∀ (i : Fin l) (j : Fin k), f j = i ↔ r i.castSucc ≤ j ∧ (j : ℕ) < r i.succ :=
    fun i j => ⟨fun h => h ▸ hf j, fun h => block_unique hr (hf j) h⟩
  have h1 := gammaNormalizedLaw_merge hα hs f
  simp only [hfi] at h1
  exact h1

end Blocks

section Marginal



theorem map_eval_gammaNormalizedLaw_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (gammaNormalizedLaw ![a, b]).map (fun w : Fin 2 → ℝ => w 0) = betaMeasure0 a b := by
  have hv : gammaVectorMeasure ![a, b] = gammaIndependentMeasure0 a b := by
    rw [gammaVectorMeasure, gammaIndependentMeasure0]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hf : (fun w : Fin 2 → ℝ => w 0) ∘ gammaNormalized =
      (fun z : GammaPlane => z 1) ∘ gammaSumRatio := by
    funext z
    simp [gammaNormalized, gammaTotal, gammaSumRatio, Fin.sum_univ_two]
  have hp : ∀ i, IsProbabilityMeasure
      ((![gammaMeasure0 (a + b) 1, betaMeasure0 a b] : Fin 2 → Measure ℝ) i) := by
    intro i
    fin_cases i
    · exact isProbabilityMeasure_gammaMeasure0 hab.le one_pos
    · exact isProbabilityMeasure_betaMeasure0 ha hb hab
  rw [gammaNormalizedLaw, Measure.map_map (measurable_pi_apply 0) measurable_gammaNormalized, hf,
    ← Measure.map_map (measurable_pi_apply 1) measurable_gammaSumRatio, hv,
    map_gammaSumRatio0 ha hb hab, gammaBetaIndependentMeasure0]
  change (Measure.pi _).map (Function.eval 1) = _
  rw [Measure.pi_map_eval, Finset.prod_eq_one fun k _ => measure_univ, one_smul]
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J] {α : J → ℝ}



theorem map_eval_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (j : J) :
    (gammaNormalizedLaw α).map (fun w => w j) = betaMeasure0 (α j) (∑ i, α i - α j) := by
  let f : J → Fin 2 := fun i => if i = j then 0 else 1
  have hf0 : ∀ i, f i = 0 ↔ i = j := by
    intro i
    by_cases h : i = j <;> simp [f, h]
  have hf1 : ∀ i, f i = 1 ↔ i ≠ j := by
    intro i
    by_cases h : i = j <;> simp [f, h]
  have h0 : ∀ u : J → ℝ, ∑ i ∈ Finset.univ.filter (fun i => f i = 0), u i = u j := by
    intro u
    simp only [hf0]
    rw [Finset.sum_filter, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have h1 : ∀ u : J → ℝ,
      ∑ i ∈ Finset.univ.filter (fun i => f i = 1), u i = ∑ i, u i - u j := by
    intro u
    simp only [hf1]
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  have hpar : (fun t : Fin 2 => ∑ i ∈ Finset.univ.filter (fun i => f i = t), α i) =
      ![α j, ∑ i, α i - α j] := by
    funext t
    fin_cases t
    · exact h0 α
    · exact h1 α
  have hm : Measurable fun (w : J → ℝ) (t : Fin 2) =>
      ∑ i ∈ Finset.univ.filter (fun i => f i = t), w i :=
    measurable_pi_iff.2 fun t => Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have h2 := congrArg (Measure.map fun v : Fin 2 → ℝ => v 0) (gammaNormalizedLaw_merge hα hs f)
  rw [Measure.map_map (measurable_pi_apply 0) hm, hpar, map_eval_gammaNormalizedLaw_pair (hα j)
    (sub_nonneg.2 (Finset.single_le_sum (fun i _ => hα i) (Finset.mem_univ j)))
    (by rw [add_sub_cancel]; exact hs)] at h2
  rw [← h2]
  congr 1
  funext w
  exact (h0 w).symm

 
theorem ae_eq_zero_of_eq_zero (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) {j : J} (hj : α j = 0) :
    ∀ᵐ w ∂gammaNormalizedLaw α, w j = 0 := by
  have h1 := map_eval_gammaNormalizedLaw hα hs j
  rw [betaMeasure0, ite_eq_left hj] at h1
  have h2 : ∀ᵐ x ∂(gammaNormalizedLaw α).map (fun w => w j), x = 0 := by
    rw [h1, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  exact (ae_map_iff (measurable_pi_apply j).aemeasurable (measurableSet_singleton 0)).1 h2

end Marginal

section Moments

variable {J : Type*} [Fintype J] [DecidableEq J] {α : J → ℝ}

theorem prod_pow_single (w : J → ℝ) (i : J) (n : ℕ) :
    ∏ t, w t ^ (Pi.single i n : J → ℕ) t = w i ^ n := by
  rw [Finset.prod_eq_single i (fun t _ ht => by rw [Pi.single_eq_of_ne ht, pow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

theorem prod_ascPochhammer_single (α : J → ℝ) (i : J) (n : ℕ) :
    ∏ t, (ascPochhammer ℝ ((Pi.single i n : J → ℕ) t)).eval (α t) =
      (ascPochhammer ℝ n).eval (α i) := by
  rw [Finset.prod_eq_single i
    (fun t _ ht => by rw [Pi.single_eq_of_ne ht, ascPochhammer_zero, Polynomial.eval_one])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

theorem sum_single_nat (i : J) (n : ℕ) : ∑ t, (Pi.single i n : J → ℕ) t = n := by
  rw [Finset.sum_eq_single i (fun t _ ht => by rw [Pi.single_eq_of_ne ht])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

theorem ascPochhammer_two_eval (a : ℝ) : (ascPochhammer ℝ 2).eval a = a * (a + 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval, ascPochhammer_one,
    Polynomial.eval_X, Nat.cast_one]

 
theorem integral_eval_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (i : J) :
    ∫ w, w i ∂gammaNormalizedLaw α = α i / ∑ j, α j := by
  have h1 := integral_prod_pow_gammaNormalizedLaw hα hs (Pi.single i 1)
  rw [prod_ascPochhammer_single, sum_single_nat] at h1
  simp only [prod_pow_single, pow_one, ascPochhammer_one, Polynomial.eval_X] at h1
  exact h1



theorem integral_eval_sq_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (i : J) :
    ∫ w, w i ^ 2 ∂gammaNormalizedLaw α =
      α i * (α i + 1) / ((∑ j, α j) * (∑ j, α j + 1)) := by
  have h1 := integral_prod_pow_gammaNormalizedLaw hα hs (Pi.single i 2)
  rw [prod_ascPochhammer_single, sum_single_nat, ascPochhammer_two_eval,
    ascPochhammer_two_eval] at h1
  simp only [prod_pow_single] at h1
  exact h1



theorem integral_eval_mul_eval_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    {i j : J} (hij : i ≠ j) :
    ∫ w, w i * w j ∂gammaNormalizedLaw α = α i * α j / ((∑ t, α t) * (∑ t, α t + 1)) := by
  have hi : (Pi.single i 1 + Pi.single j 1 : J → ℕ) i = 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
  have hj : (Pi.single i 1 + Pi.single j 1 : J → ℕ) j = 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_add]
  have ht : ∀ t, t ≠ i ∧ t ≠ j → (Pi.single i 1 + Pi.single j 1 : J → ℕ) t = 0 := by
    intro t ht
    rw [Pi.add_apply, Pi.single_eq_of_ne ht.1, Pi.single_eq_of_ne ht.2, add_zero]
  have h1 := integral_prod_pow_gammaNormalizedLaw hα hs (Pi.single i 1 + Pi.single j 1)
  have h2 : ∀ w : J → ℝ, ∏ t, w t ^ (Pi.single i 1 + Pi.single j 1 : J → ℕ) t = w i * w j := by
    intro w
    rw [Finset.prod_eq_mul i j hij (fun t _ ht' => by rw [ht t ht', pow_zero])
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h), hi, hj,
      pow_one, pow_one]
  have h3 : ∏ t, (ascPochhammer ℝ ((Pi.single i 1 + Pi.single j 1 : J → ℕ) t)).eval (α t) =
      α i * α j := by
    rw [Finset.prod_eq_mul i j hij
      (fun t _ ht' => by rw [ht t ht', ascPochhammer_zero, Polynomial.eval_one])
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h), hi, hj,
      ascPochhammer_one, Polynomial.eval_X, Polynomial.eval_X]
  have h4 : ∑ t, (Pi.single i 1 + Pi.single j 1 : J → ℕ) t = 2 := by
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, sum_single_nat, sum_single_nat]
  rw [h3, h4, ascPochhammer_two_eval] at h1
  simp only [h2] at h1
  exact h1

 
theorem integral_eval_mul_eval_gammaNormalizedLaw' (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (i j : J) :
    ∫ w, w i * w j ∂gammaNormalizedLaw α =
      (α i * α j + if i = j then α i else 0) / ((∑ t, α t) * (∑ t, α t + 1)) := by
  by_cases hij : i = j
  · subst hij
    have h := integral_eval_sq_gammaNormalizedLaw hα hs i
    simp only [pow_two] at h
    simp only [↓reduceIte]
    rw [h]
    ring
  · simp only [hij, ↓reduceIte, add_zero]
    exact integral_eval_mul_eval_gammaNormalizedLaw hα hs hij

 
theorem integral_sum_mul_sum_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (u v : J → ℝ) :
    ∫ w, (∑ i, u i * w i) * (∑ j, v j * w j) ∂gammaNormalizedLaw α =
      ((∑ i, u i * α i) * (∑ j, v j * α j) + ∑ i, u i * v i * α i) /
        ((∑ t, α t) * (∑ t, α t + 1)) := by
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have hb := ae_abs_gammaNormalizedLaw_le hα
  have hint : ∀ i j,
      Integrable (fun w : J → ℝ => u i * w i * (v j * w j)) (gammaNormalizedLaw α) := by
    intro i j
    refine Integrable.of_bound (((measurable_pi_apply i).const_mul _).mul
      ((measurable_pi_apply j).const_mul _)).aestronglyMeasurable (|u i| * |v j|)
      (hb.mono fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hw i))
      (mul_le_of_le_one_right (abs_nonneg _) (hw j)) (by positivity) (abs_nonneg _)
  have h1 : ∀ w : J → ℝ, (∑ i, u i * w i) * (∑ j, v j * w j) =
      ∑ i, ∑ j, u i * w i * (v j * w j) := fun w => Finset.sum_mul_sum _ _ _ _
  have h2 : ∀ i j, ∫ w, u i * w i * (v j * w j) ∂gammaNormalizedLaw α =
      u i * v j * ((α i * α j + if i = j then α i else 0) /
        ((∑ t, α t) * (∑ t, α t + 1))) := by
    intro i j
    rw [← integral_eval_mul_eval_gammaNormalizedLaw' hα hs i j, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring
  have h3 : ∀ i, ∑ j, u i * v j * ((α i * α j + if i = j then α i else 0) /
      ((∑ t, α t) * (∑ t, α t + 1))) =
        (u i * α i * ∑ j, v j * α j + u i * v i * α i) / ((∑ t, α t) * (∑ t, α t + 1)) := by
    intro i
    have h4 : ∀ j, u i * v j * ((α i * α j + if i = j then α i else 0) /
        ((∑ t, α t) * (∑ t, α t + 1))) =
          u i * α i * (v j * α j) / ((∑ t, α t) * (∑ t, α t + 1)) +
            if i = j then u i * v j * α i / ((∑ t, α t) * (∑ t, α t + 1)) else 0 := by
      intro j
      split_ifs <;> ring
    simp only [h4]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_div, ← Finset.mul_sum, add_div]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have h5 : ∀ i, ∫ w, ∑ j, u i * w i * (v j * w j) ∂gammaNormalizedLaw α =
      (u i * α i * ∑ j, v j * α j + u i * v i * α i) / ((∑ t, α t) * (∑ t, α t + 1)) := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint i j]
    simp only [h2]
    exact h3 i
  simp only [h5]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_mul_sum]

end Moments

section Bayes

variable {J : Type*} [Fintype J] [DecidableEq J] {α : J → ℝ}




theorem setIntegral_eval_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (j : J)
    {S : Set (J → ℝ)} (hS : MeasurableSet S) :
    ∫ w in S, w j ∂gammaNormalizedLaw α =
      α j / (∑ i, α i) * (gammaNormalizedLaw (α + Pi.single j 1)).real S := by
  have h1 := congrArg (fun ν : Measure (J → ℝ) => ν S) (gammaNormalizedLaw_withDensity hα hs j)
  simp only [withDensity_apply _ hS, smul_apply, smul_eq_mul] at h1
  have h2 : ∫ w in S, w j ∂gammaNormalizedLaw α =
      (∫⁻ w in S, ENNReal.ofReal (w j) ∂gammaNormalizedLaw α).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae ((ae_nonneg_gammaNormalizedLaw hα).mono fun w hw => hw j))
      (measurable_pi_apply j).aestronglyMeasurable
  rw [h2, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hα j) hs.le), measureReal_def]




theorem setIntegral_Icc_eval_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (j : J)
    (z : J → ℝ) :
    ∫ w in Icc 0 z, w j ∂gammaNormalizedLaw α =
      α j / (∑ i, α i) * (gammaNormalizedLaw (α + Pi.single j 1)).real (Iic z) := by
  rw [setIntegral_eval_gammaNormalizedLaw hα hs j measurableSet_Icc]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [ae_nonneg_gammaNormalizedLaw (add_single_nonneg hα j)] with w hw
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

variable [MeasurableSpace J] [MeasurableSingletonClass J] {ρ : Measure ((J → ℝ) × J)}




theorem measure_prod_singleton_of_condExp (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (hY : ρ.map Prod.fst = gammaNormalizedLaw α)
    (hX : ∀ j, ρ[(Prod.snd ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ρ] fun z => z.1 j)
    (j : J) {S : Set (J → ℝ)} (hS : MeasurableSet S) :
    ρ (S ×ˢ {j}) =
      ENNReal.ofReal (α j / ∑ i, α i) * gammaNormalizedLaw (α + Pi.single j 1) S := by
  have hρ : IsProbabilityMeasure ρ := by
    have := isProbabilityMeasure_gammaNormalizedLaw hα
    have h := measure_univ (μ := gammaNormalizedLaw α)
    rw [← hY, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact ⟨h⟩
  have := isProbabilityMeasure_gammaNormalizedLaw (add_single_nonneg hα j)
  have hle : MeasurableSpace.comap Prod.fst inferInstance ≤
      (inferInstance : MeasurableSpace ((J → ℝ) × J)) := measurable_fst.comap_le
  have hB : MeasurableSet (Prod.snd ⁻¹' {j} : Set ((J → ℝ) × J)) :=
    measurable_snd (measurableSet_singleton j)
  have hf : Integrable ((Prod.snd ⁻¹' {j}).indicator fun _ : (J → ℝ) × J => (1 : ℝ)) ρ :=
    (integrable_const 1).indicator hB
  have hs' : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance]
      (Prod.fst ⁻¹' S : Set ((J → ℝ) × J)) := ⟨S, hS, rfl⟩
  have h1 := setIntegral_condExp hle hf hs'
  rw [setIntegral_congr_ae (hle _ hs') ((hX j).mono fun z hz _ => hz),
    setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, ← prod_eq] at h1
  have h2 := setIntegral_map (μ := ρ) hS (measurable_pi_apply j).aestronglyMeasurable
    measurable_fst.aemeasurable
  rw [hY, setIntegral_eval_gammaNormalizedLaw hα hs j hS] at h2
  have h3 : ρ.real (S ×ˢ {j}) =
      α j / (∑ i, α i) * (gammaNormalizedLaw (α + Pi.single j 1)).real S :=
    h1.symm.trans h2.symm
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _), ← measureReal_def, h3,
    ENNReal.ofReal_mul (div_nonneg (hα j) hs.le), ofReal_measureReal]





theorem map_fst_cond_of_condExp (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (hY : ρ.map Prod.fst = gammaNormalizedLaw α)
    (hX : ∀ j, ρ[(Prod.snd ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[ρ] fun z => z.1 j)
    {j : J} (hj : 0 < α j) :
    ρ (Prod.snd ⁻¹' {j}) = ENNReal.ofReal (α j / ∑ i, α i) ∧
      (ρ[|Prod.snd ⁻¹' {j}]).map Prod.fst = gammaNormalizedLaw (α + Pi.single j 1) := by
  have := isProbabilityMeasure_gammaNormalizedLaw (add_single_nonneg hα j)
  have hB : MeasurableSet (Prod.snd ⁻¹' {j} : Set ((J → ℝ) × J)) :=
    measurable_snd (measurableSet_singleton j)
  have h2 := measure_prod_singleton_of_condExp hα hs hY hX j MeasurableSet.univ
  rw [univ_prod, measure_univ, mul_one] at h2
  refine ⟨h2, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_fst hS, cond_apply hB, inter_comm, ← prod_eq,
    measure_prod_singleton_of_condExp hα hs hY hX j hS, h2, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (div_pos hj hs)).ne' ENNReal.ofReal_ne_top,
    one_mul]

end Bayes

end CovarianceLoss.Ferguson
