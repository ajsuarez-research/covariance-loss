import CovarianceLoss.TransportRegion.PrintedFamily
import CovarianceLoss.TransportRegion.StickMap























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section Coupling

variable (ρ ρ' : Set.Icc (0 : ℝ) 1)

 
noncomputable def betaSign (s : ℝ) : Measure ℝ :=
  (betaMeasure (s / 2) (s / 2)).map fun ξ ↦ 2 * ξ - 1

theorem isProbabilityMeasure_betaSign {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (betaSign s) := by
  have := isProbabilityMeasureBeta (half_pos hs) (half_pos hs)
  unfold betaSign
  infer_instance

theorem betaSign_abs_le (s : ℝ) : ∀ᵐ t ∂betaSign s, |t| ≤ 1 := by
  have hm : Measurable fun ξ : ℝ ↦ 2 * ξ - 1 := by fun_prop
  rw [betaSign, ae_map_iff hm.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  filter_upwards [beta_open_interval (s / 2) (s / 2)] with ξ hξ
  rw [abs_le]
  constructor <;> linarith [hξ.1, hξ.2]

 
theorem signLaw_real_half : (signLaw ρ).real {e | e.2 = true} = 1 / 2 := by
  rw [← integral_indicator_one .of_discrete, integral_signLaw]
  simp [Set.indicator]
  ring



theorem stick_signY_beta {s : ℝ} (hs : 0 < s) :
    (stickLaw s hs (signLaw ρ)).map
        (fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, signY e ∂(p : Measure (Bool × Bool))) =
      betaSign s := by
  have hm : Measurable fun p : ProbabilityMeasure (Bool × Bool) ↦
      (p : Measure (Bool × Bool)).real {e | e.2 = true} :=
    ((evaluation (Bool × Bool)).measurable_coe .of_discrete).ennreal_toReal
  have ha : Measurable fun t : ℝ ↦ 2 * t - 1 := by fun_prop
  have hy : (fun p : ProbabilityMeasure (Bool × Bool) ↦
      ∫ e, signY e ∂(p : Measure (Bool × Bool))) = (fun t : ℝ ↦ 2 * t - 1) ∘
        fun p : ProbabilityMeasure (Bool × Bool) ↦
          (p : Measure (Bool × Bool)).real {e | e.2 = true} :=
    funext fun p ↦ integral_sgn_eq (p : Measure (Bool × Bool)) Prod.snd
  have hb := stickLaw_beta hs (signLaw ρ) {e | e.2 = true} .of_discrete
  simp only [evaluation_apply, signLaw_real_half] at hb
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at hb
  have e₁ : s * (1 / 2) = s / 2 := by ring
  have e₂ : s * (1 - 1 / 2) = s / 2 := by ring
  rw [e₁, e₂] at hb
  rw [hy, ← Measure.map_map ha hm, hb, betaSign]

 
noncomputable def rowCoupling (y : Bool) : Measure ((Bool × Bool) × (Bool × Bool)) :=
  ENNReal.ofReal ((1 + ρ) / 2) • Measure.dirac ((y, y), (y, y)) +
    ENNReal.ofReal ((1 - ρ') / 2) • Measure.dirac ((!y, y), (!y, y)) +
    ENNReal.ofReal ((ρ' - ρ) / 2) • Measure.dirac ((!y, y), (y, y))



noncomputable def signCoupling : Measure ((Bool × Bool) × (Bool × Bool)) :=
  ENNReal.ofReal (1 / 2) • rowCoupling ρ ρ' true + ENNReal.ofReal (1 / 2) • rowCoupling ρ ρ' false

variable {ρ ρ'}

theorem rowCoupling_fst (h : (ρ : ℝ) ≤ ρ') (y : Bool) :
    (rowCoupling ρ ρ' y).map Prod.fst = row ρ y := by
  have h1 := ρ'.2.2
  have hm : Measurable (Prod.fst : (Bool × Bool) × (Bool × Bool) → Bool × Bool) := measurable_fst
  have e : (1 - (ρ' : ℝ)) / 2 + (ρ' - ρ) / 2 = (1 - ρ) / 2 := by ring
  rw [rowCoupling, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm, row, add_assoc, ← add_smul,
    ← ENNReal.ofReal_add (by linarith) (by linarith), e]

theorem rowCoupling_snd (h : (ρ : ℝ) ≤ ρ') (y : Bool) :
    (rowCoupling ρ ρ' y).map Prod.snd = row ρ' y := by
  have h0 := ρ.2.1
  have hm : Measurable (Prod.snd : (Bool × Bool) × (Bool × Bool) → Bool × Bool) := measurable_snd
  have e : (1 + (ρ : ℝ)) / 2 + (ρ' - ρ) / 2 = (1 + ρ') / 2 := by ring
  rw [rowCoupling, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm, row, add_right_comm, ← add_smul,
    ← ENNReal.ofReal_add (by linarith) (by linarith), e]

theorem signCoupling_fst (h : (ρ : ℝ) ≤ ρ') : (signCoupling ρ ρ').map Prod.fst = signLaw ρ := by
  have hm : Measurable (Prod.fst : (Bool × Bool) × (Bool × Bool) → Bool × Bool) := measurable_fst
  rw [signCoupling, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, rowCoupling_fst h, rowCoupling_fst h, signLaw]

theorem signCoupling_snd (h : (ρ : ℝ) ≤ ρ') : (signCoupling ρ ρ').map Prod.snd = signLaw ρ' := by
  have hm : Measurable (Prod.snd : (Bool × Bool) × (Bool × Bool) → Bool × Bool) := measurable_snd
  rw [signCoupling, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, rowCoupling_snd h, rowCoupling_snd h, signLaw]

theorem isProbabilityMeasure_signCoupling (h : (ρ : ℝ) ≤ ρ') :
    IsProbabilityMeasure (signCoupling ρ ρ') := by
  have : IsProbabilityMeasure ((signCoupling ρ ρ').map Prod.fst) := by
    rw [signCoupling_fst h]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

theorem integral_rowCoupling (h : (ρ : ℝ) ≤ ρ') (y : Bool)
    (f : (Bool × Bool) × (Bool × Bool) → ℝ) :
    ∫ e, f e ∂rowCoupling ρ ρ' y = (1 + ρ) / 2 * f ((y, y), (y, y)) +
      (1 - ρ') / 2 * f ((!y, y), (!y, y)) + (ρ' - ρ) / 2 * f ((!y, y), (y, y)) := by
  have h0 := ρ.2.1
  have h1 := ρ'.2.2
  have i (e : (Bool × Bool) × (Bool × Bool)) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • Measure.dirac e) :=
    Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top
  rw [rowCoupling, integral_add_measure ((i _ _).add_measure (i _ _)) (i _ _),
    integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul, smul_eq_mul]

 
theorem integral_signCoupling (h : (ρ : ℝ) ≤ ρ') (f : (Bool × Bool) × (Bool × Bool) → ℝ) :
    ∫ e, f e ∂signCoupling ρ ρ' =
      (1 + ρ) / 4 * (f ((true, true), (true, true)) + f ((false, false), (false, false))) +
      (1 - ρ') / 4 * (f ((false, true), (false, true)) + f ((true, false), (true, false))) +
      (ρ' - ρ) / 4 * (f ((false, true), (true, true)) + f ((true, false), (false, false))) := by
  have i (e : (Bool × Bool) × (Bool × Bool)) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • Measure.dirac e) :=
    Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top
  have j (y : Bool) : Integrable f (ENNReal.ofReal (1 / 2) • rowCoupling ρ ρ' y) :=
    Integrable.smul_measure (((i _ _).add_measure (i _ _)).add_measure (i _ _))
      ENNReal.ofReal_ne_top
  rw [signCoupling, integral_add_measure (j _) (j _), integral_smul_measure,
    integral_smul_measure, integral_rowCoupling h, integral_rowCoupling h,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  simp only [Bool.not_true, Bool.not_false]
  ring

end Coupling

variable {a : ℝ} {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {e₀ e₁ : H}

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem planar_sub_norm_sq (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0)
    (α β α' β' : ℝ) (e e' : Bool × Bool) :
    ‖planar e₀ e₁ α signX (fun e ↦ β * signY e) e -
        planar e₀ e₁ α' signX (fun e ↦ β' * signY e) e'‖ ^ 2 =
      (α * signX e - α' * signX e') ^ 2 + (β * signY e - β' * signY e') ^ 2 := by
  have h : planar e₀ e₁ α signX (fun e ↦ β * signY e) e -
      planar e₀ e₁ α' signX (fun e ↦ β' * signY e) e' =
        (α * signX e - α' * signX e') • e₀ + (β * signY e - β' * signY e') • e₁ := by
    simp only [planar, sub_smul]
    abel
  rw [h, norm_pair_sq h₀ h₁ h₀₁]

omit [CompleteSpace H] in


theorem line_law_cost {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, |t| ≤ 1) (c : ℝ)
    (v v' : H) :
    quadraticTransportSq (ν.map fun t ↦ (c * t) • v) (ν.map fun t ↦ (c * t) • v') ≤
      ENNReal.ofReal (c ^ 2 * ‖v - v'‖ ^ 2) := by
  have hU (v : H) : MemLp (fun t : ℝ ↦ (c * t) • v) 2 ν := by
    refine MemLp.of_bound ((measurable_const.mul measurable_id).smul_const v).aestronglyMeasurable
      (|c| * ‖v‖) (hν.mono fun t ht ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c) ht) (norm_nonneg v)
  refine (quadraticTransportSq_upper (hU v) (hU v')).trans (ENNReal.ofReal_le_ofReal ?_)
  have hle : ∀ᵐ t ∂ν, ‖(c * t) • v - (c * t) • v'‖ ^ 2 ≤ c ^ 2 * ‖v - v'‖ ^ 2 :=
    hν.mono fun t ht ↦ by
      have ht2 : t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg t) ht
      rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
      calc c ^ 2 * t ^ 2 * ‖v - v'‖ ^ 2 = c ^ 2 * ‖v - v'‖ ^ 2 * t ^ 2 := by ring
        _ ≤ c ^ 2 * ‖v - v'‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2 (by positivity)
        _ = c ^ 2 * ‖v - v'‖ ^ 2 := mul_one _
  calc ∫ t, ‖(c * t) • v - (c * t) • v'‖ ^ 2 ∂ν ≤ ∫ _, c ^ 2 * ‖v - v'‖ ^ 2 ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) hle
    _ = c ^ 2 * ‖v - v'‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]





theorem stick_planar_cost_le {ρ ρ' : Set.Icc (0 : ℝ) 1} {s : ℝ} (hs : 0 < s)
    (h : (ρ : ℝ) ≤ ρ') (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0)
    (α β α' β' c : ℝ) :
    quadraticTransportSq
        ((stickLaw s hs (signLaw ρ)).map fun p : ProbabilityMeasure (Bool × Bool) ↦
          c • ∫ e, planar e₀ e₁ α signX (fun e ↦ β * signY e) e ∂(p : Measure (Bool × Bool)))
        ((stickLaw s hs (signLaw ρ')).map fun p : ProbabilityMeasure (Bool × Bool) ↦
          c • ∫ e, planar e₀ e₁ α' signX (fun e ↦ β' * signY e) e ∂(p : Measure (Bool × Bool))) ≤
      ENNReal.ofReal (c ^ 2 * ((α - α') ^ 2 + (β - β') ^ 2 + 2 * α * α' * (ρ' - ρ))) := by
  have := isProbabilityMeasure_signCoupling h
  have hm (α β : ℝ) : Measurable (planar e₀ e₁ α signX fun e ↦ β * signY e : Bool × Bool → H) :=
    measurable_planar measurable_signX (measurable_of_countable _)
  have hB (α β : ℝ) (e : Bool × Bool) :
      ‖planar e₀ e₁ α signX (fun e ↦ β * signY e) e‖ ≤ |α| + |β| := by
    have hb : ∀ e : Bool × Bool, |β * signY e| ≤ |β| := fun e ↦ by
      rw [abs_mul, abs_signY, mul_one]
    have hn := norm_planar_le (κ := α) h₀ h₁ (fun e ↦ (abs_signX e).le) hb e
    rwa [mul_one] at hn
  refine (stick_coupling_cost hs (signCoupling ρ ρ') (signLaw ρ) (signLaw ρ')
    (signCoupling_fst h) (signCoupling_snd h) (hm α β).stronglyMeasurable
    (hm α' β').stronglyMeasurable (B := |α| + |β| + |α'| + |β'|)
    (fun e ↦ (hB α β e).trans (by linarith [abs_nonneg α', abs_nonneg β']))
    (fun e ↦ (hB α' β' e).trans (by linarith [abs_nonneg α, abs_nonneg β])) c).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  congr 1
  simp_rw [planar_sub_norm_sq h₀ h₁ h₀₁]
  rw [integral_signCoupling h]
  simp only [signX, signY, sgn]
  norm_num
  ring




noncomputable def printedTransport (a : ℝ) (ha : 0 < a) (n : ℕ) (e₀ e₁ : H)
    (ρ : Set.Icc (0 : ℝ) 1) (α β : ℝ) : ℝ :=
  Real.sqrt (quadraticTransportSq
    ((betaSign (a + n)).map fun t ↦ (Real.sqrt n * t) • ((α * ρ) • e₀ + β • e₁))
    ((stickLaw (a + n) (by positivity) (signLaw ρ)).map
      fun p : ProbabilityMeasure (Bool × Bool) ↦ Real.sqrt n •
        ∫ e, planar e₀ e₁ α signX (fun e ↦ β * signY e) e ∂(p : Measure (Bool × Bool)))).toReal




theorem printed_laws (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1)
    (h₁ : ‖e₁‖ = 1) (α β : ℝ) (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ α signX fun e ↦ β * signY e
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x) =
        (betaSign (a + n)).map (fun t ↦ (Real.sqrt n * t) • ((α * ρ) • e₀ + β • e₁)) ∧
      (stickLaw (a + n) (by positivity) q).map
          (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦
            ∫ e, Φ e ∂(p : Measure (Bool × Bool))) =
        (stickLaw (a + n) (by positivity) (signLaw ρ)).map
          fun p : ProbabilityMeasure (Bool × Bool) ↦
            Real.sqrt n • ∫ e, Φ e ∂(p : Measure (Bool × Bool)) := by
  intro R Φ q F
  have hq : R.opinion n x = signLaw ρ := signRule_opinion ρ ha n x
  have hs : 0 < a + n := by positivity
  have hB : ∀ e : Bool × Bool, |β * signY e| ≤ |β| := fun e ↦ by
    rw [abs_mul, abs_signY, mul_one]
  have h1 : ∀ e : Bool × Bool, |signX e| ≤ 1 := fun e ↦ (abs_signX e).le
  have h1' : ∀ e : Bool × Bool, |signY e| ≤ 1 := fun e ↦ (abs_signY e).le
  have hm : Measurable fun e : Bool × Bool ↦ β * signY e := measurable_of_countable _
  have hΦm : Measurable Φ := measurable_planar measurable_signX hm
  have hint (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν] : ∫ y, Φ y ∂ν =
      (α * ∫ y, signX y ∂ν) • e₀ + (∫ y, β * signY y ∂ν) • e₁ :=
    integral_planar measurable_signX hm h1 hB ν
  have hΦq : ∫ e, Φ e ∂R.opinion n x = 0 := by
    rw [hq, hint (signLaw ρ), integral_signX_law, integral_const_mul, integral_signY_law]
    simp
  have hrow : ∀ e, ∫ y, Φ y ∂signKernel ρ e = signY e • ((α * ρ) • e₀ + β • e₁) := fun e ↦ by
    rw [hint (signKernel ρ e), integral_signX_kernel, integral_const_mul,
      integral_signY_kernel, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hF : F = fun u : H ↦ Real.sqrt n • u := by
    funext u
    simp only [F, q, hΦq, sub_zero]
  constructor
  · have hτ := (R.stronglyMeasurable_terminalFeature measurable_signY.stronglyMeasurable n
      x).measurable
    have hline : Measurable fun t : ℝ ↦ (Real.sqrt n * t) • ((α * ρ) • e₀ + β • e₁) :=
      (measurable_const.mul measurable_id).smul_const _
    have hlaw : ∀ (q' : Measure (Bool × Bool)) [IsProbabilityMeasure q'], q' = signLaw ρ →
        (stickLaw (a + n) hs q').map (fun p : ProbabilityMeasure (Bool × Bool) ↦
          ∫ e, signY e ∂(p : Measure (Bool × Bool))) = betaSign (a + n) := by
      intro q' _ h
      subst h
      exact stick_signY_beta ρ hs
    calc (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
        = (continuation (R.future n) x).map fun y ↦
            (Real.sqrt n * R.terminalFeature signY n x y) • ((α * ρ) • e₀ + β • e₁) :=
          Measure.map_congr (((signRule_continues ρ ha n).terminalFeature_smul ha
            hΦm.stronglyMeasurable (norm_planar_le h₀ h₁ h1 hB) measurable_signY h1' hrow
            x).mono fun y hy ↦ by
              have hy' : R.terminalFeature Φ n x y =
                  R.terminalFeature signY n x y • ((α * ρ) • e₀ + β • e₁) := hy
              simp only [Function.comp_apply, hF, hy', smul_smul])
      _ = ((continuation (R.future n) x).map (R.terminalFeature signY n x)).map
            fun t ↦ (Real.sqrt n * t) • ((α * ρ) • e₀ + β • e₁) :=
          (Measure.map_map hline hτ).symm
      _ = _ := by
          rw [(signRule_continues ρ ha n).terminalFeature_law ha hn measurable_signY h1'
            (featureVariance_signY_kernel ρ) x, hlaw _ hq]
  · have hgen : ∀ (q' : Measure (Bool × Bool)) [IsProbabilityMeasure q'], q' = signLaw ρ →
        (stickLaw (a + n) hs q').map (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦
          ∫ e, Φ e ∂(p : Measure (Bool × Bool))) =
        (stickLaw (a + n) hs (signLaw ρ)).map fun p : ProbabilityMeasure (Bool × Bool) ↦
          Real.sqrt n • ∫ e, Φ e ∂(p : Measure (Bool × Bool)) := by
      intro q' _ h
      subst h
      rw [hF]
      rfl
    exact hgen _ hq



theorem printedTransport_eq (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1)
    (h₁ : ‖e₁‖ = 1) (α β : ℝ) (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ α signX fun e ↦ β * signY e
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
    quadraticTransportSq L L' ≠ ∞ ∧
      Real.sqrt (quadraticTransportSq L L').toReal = printedTransport a ha n e₀ e₁ ρ α β := by
  intro R Φ q F L L'
  obtain ⟨l₁, l₂⟩ := printed_laws (e₀ := e₀) (e₁ := e₁) ρ ha hn h₀ h₁ α β x
  have hB : ∀ e : Bool × Bool, |β * signY e| ≤ |β| := fun e ↦ by
    rw [abs_mul, abs_signY, mul_one]
  have hΦm : Measurable Φ := measurable_planar measurable_signX (measurable_of_countable _)
  have hΦL : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦm.aestronglyMeasurable _
    (Eventually.of_forall (norm_planar_le h₀ h₁ (fun e ↦ (abs_signX e).le) hB))
  refine ⟨(R.observed_transport ha n x hΦm.stronglyMeasurable hΦL).1, ?_⟩
  rw [show L = _ from l₁, show L' = _ from l₂]
  rfl




theorem printedTransport_modulus (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (ρ ρ' : Set.Icc (0 : ℝ) 1) (α β α' β' : ℝ) :
    |printedTransport a ha n e₀ e₁ ρ α β - printedTransport a ha n e₀ e₁ ρ' α' β'| ≤
      Real.sqrt (n * ((α * ρ - α' * ρ') ^ 2 + (β - β') ^ 2)) +
        Real.sqrt (n * ((α - α') ^ 2 + (β - β') ^ 2 + 2 * |α * α'| * |(ρ' : ℝ) - ρ|)) := by
  have hs : 0 < a + n := by positivity
  have := isProbabilityMeasure_betaSign hs
  let x₀ : Fin n → Bool × Bool := fun _ ↦ (true, true)
  let P : Measure H := (betaSign (a + n)).map fun t ↦ (Real.sqrt n * t) • ((α * ρ) • e₀ + β • e₁)
  let Q : Measure H :=
    (betaSign (a + n)).map fun t ↦ (Real.sqrt n * t) • ((α' * ρ') • e₀ + β' • e₁)
  let P' : Measure H := (stickLaw (a + n) hs (signLaw ρ)).map
    fun p : ProbabilityMeasure (Bool × Bool) ↦ Real.sqrt n •
      ∫ e, planar e₀ e₁ α signX (fun e ↦ β * signY e) e ∂(p : Measure (Bool × Bool))
  let Q' : Measure H := (stickLaw (a + n) hs (signLaw ρ')).map
    fun p : ProbabilityMeasure (Bool × Bool) ↦ Real.sqrt n •
      ∫ e, planar e₀ e₁ α' signX (fun e ↦ β' * signY e) e ∂(p : Measure (Bool × Bool))
  have fP : quadraticTransportSq P P' ≠ ∞ := by
    obtain ⟨hfin, -⟩ := printedTransport_eq (e₀ := e₀) (e₁ := e₁) ρ ha hn h₀ h₁ α β x₀
    obtain ⟨l₁, l₂⟩ := printed_laws (e₀ := e₀) (e₁ := e₁) ρ ha hn h₀ h₁ α β x₀
    rwa [l₁, l₂] at hfin
  have fQ : quadraticTransportSq Q Q' ≠ ∞ := by
    obtain ⟨hfin, -⟩ := printedTransport_eq (e₀ := e₀) (e₁ := e₁) ρ' ha hn h₀ h₁ α' β' x₀
    obtain ⟨l₁, l₂⟩ := printed_laws (e₀ := e₀) (e₁ := e₁) ρ' ha hn h₀ h₁ α' β' x₀
    rwa [l₁, l₂] at hfin
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have b₁ : quadraticTransportSq P Q ≤
      ENNReal.ofReal (n * ((α * ρ - α' * ρ') ^ 2 + (β - β') ^ 2)) := by
    have h := line_law_cost (betaSign_abs_le (a + n)) (Real.sqrt n)
      ((α * ρ) • e₀ + β • e₁) ((α' * ρ') • e₀ + β' • e₁)
    have hv : (α * ρ) • e₀ + β • e₁ - ((α' * ρ') • e₀ + β' • e₁) =
        (α * ρ - α' * ρ') • e₀ + (β - β') • e₁ := by
      rw [sub_smul, sub_smul]
      abel
    rwa [hv, norm_pair_sq h₀ h₁ h₀₁, hsq] at h
  have b₂ : quadraticTransportSq P' Q' ≤ ENNReal.ofReal
      (n * ((α - α') ^ 2 + (β - β') ^ 2 + 2 * |α * α'| * |(ρ' : ℝ) - ρ|)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_total (ρ : ℝ) ρ' with h | h
    · refine (stick_planar_cost_le hs h h₀ h₁ h₀₁ α β α' β' (Real.sqrt n)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hsq, abs_of_nonneg (sub_nonneg.2 h)]
      have h3 : 2 * α * α' * ((ρ' : ℝ) - ρ) ≤ 2 * |α * α'| * ((ρ' : ℝ) - ρ) := by
        nlinarith [le_abs_self (α * α'), sub_nonneg.2 h]
      exact mul_le_mul_of_nonneg_left (by linarith) hn0
    · rw [quadraticTransportSq_comm]
      refine (stick_planar_cost_le hs h h₀ h₁ h₀₁ α' β' α β (Real.sqrt n)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hsq, abs_of_nonpos (sub_nonpos.2 h)]
      have h3 : 2 * α' * α * ((ρ : ℝ) - ρ') ≤ 2 * |α * α'| * ((ρ : ℝ) - ρ') := by
        nlinarith [le_abs_self (α * α'), sub_nonneg.2 h]
      refine mul_le_mul_of_nonneg_left ?_ hn0
      nlinarith
  have hroot {c : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X) (hc : c ≤ ENNReal.ofReal X) :
      c ≠ ∞ ∧ Real.sqrt c.toReal ≤ Real.sqrt X :=
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc,
      Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hX hc)⟩
  obtain ⟨f₁, r₁⟩ := hroot (by positivity) b₁
  obtain ⟨f₂, r₂⟩ := hroot (by positivity) b₂
  have f₁' : quadraticTransportSq Q P ≠ ∞ := by rwa [quadraticTransportSq_comm]
  have f₂' : quadraticTransportSq Q' P' ≠ ∞ := by rwa [quadraticTransportSq_comm]
  obtain ⟨g₁, t₁⟩ := sqrt_transport_triangle fP f₂
  obtain ⟨-, t₂⟩ := sqrt_transport_triangle f₁' g₁
  obtain ⟨g₂, t₃⟩ := sqrt_transport_triangle fQ f₂'
  obtain ⟨-, t₄⟩ := sqrt_transport_triangle f₁ g₂
  rw [quadraticTransportSq_comm Q P] at t₂
  rw [quadraticTransportSq_comm Q' P'] at t₃
  change |Real.sqrt (quadraticTransportSq P P').toReal -
    Real.sqrt (quadraticTransportSq Q Q').toReal| ≤ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem continuousOn_printedAlpha {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ContinuousOn (printedAlpha z) (Set.Icc 0 (Real.sqrt (1 - z))) := by
  have hne : ∀ r ∈ Set.Icc (0 : ℝ) (Real.sqrt (1 - z)), 1 - r ^ 2 ≠ 0 := fun r hr ↦ by
    have h := pow_le_pow_left₀ hr.1 hr.2 2
    rw [Real.sq_sqrt (by linarith)] at h
    linarith
  exact (continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) hne).sqrt

theorem continuousOn_printedBeta {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ContinuousOn (printedBeta z) (Set.Icc 0 (Real.sqrt (1 - z))) :=
  (continuousOn_const.sub ((continuousOn_printedAlpha hz hz1).pow 2)).sqrt





theorem printed_intermediate (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) {w z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hw₀ : 1 - Real.sqrt (1 - z) ≤ w) (hw₁ : w ≤ Real.sqrt z) :
    ∃ ρ : Set.Icc (0 : ℝ) 1, (ρ : ℝ) ^ 2 ≤ 1 - z ∧ ∀ x : Fin n → Bool × Bool,
      let R := signRule ρ ha n
      let Φ : Bool × Bool → H :=
        planar e₀ e₁ (printedAlpha z ρ) signX fun e ↦ printedBeta z ρ * signY e
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
      let σ := Real.sqrt (n / (a + n + 1) * featureVariance q Φ)
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      0 < σ ∧ W = w * σ ∧ R.featureLoss Φ n x = z * σ ^ 2 := by
  have hz' : 0 ≤ 1 - z := by linarith
  set r₁ := Real.sqrt (1 - z) with hr₁
  have hr₁0 : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₁sq : r₁ ^ 2 = 1 - z := Real.sq_sqrt hz'
  have hr₁1 : r₁ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  let S : Set ℝ := Set.Icc 0 r₁
  have hS : ∀ r ∈ S, r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦ ⟨hr.1, hr.2.trans hr₁1⟩
  let proj : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  have hcoe : ∀ r ∈ S, ((proj r : Set.Icc (0 : ℝ) 1) : ℝ) = r := fun r hr ↦ by
    simp only [proj, Set.projIcc_of_mem zero_le_one (hS r hr)]
  have hsq : ∀ r ∈ S, r ^ 2 ≤ 1 - z := fun r hr ↦ by
    have h := pow_le_pow_left₀ hr.1 hr.2 2
    rwa [hr₁sq] at h
  let g : ℝ → ℝ := fun r ↦
    printedTransport a ha n e₀ e₁ (proj r) (printedAlpha z r) (printedBeta z r)
  let m : ℝ → ℝ → ℝ := fun r r' ↦
    Real.sqrt (n * ((printedAlpha z r' * r' - printedAlpha z r * r) ^ 2 +
      (printedBeta z r' - printedBeta z r) ^ 2)) +
    Real.sqrt (n * ((printedAlpha z r' - printedAlpha z r) ^ 2 +
      (printedBeta z r' - printedBeta z r) ^ 2 +
      2 * |printedAlpha z r' * printedAlpha z r| * |r - r'|))
  have hmod : ∀ r ∈ S, ∀ r' ∈ S, |g r' - g r| ≤ m r r' := by
    intro r hr r' hr'
    have h := printedTransport_modulus (e₀ := e₀) (e₁ := e₁) ha hn h₀ h₁ h₀₁ (proj r') (proj r)
      (printedAlpha z r') (printedBeta z r') (printedAlpha z r) (printedBeta z r)
    rw [hcoe r hr, hcoe r' hr'] at h
    exact h
  have hA := continuousOn_printedAlpha hz hz1
  have hBc := continuousOn_printedBeta hz hz1
  have hm0 : ∀ r, m r r = 0 := fun r ↦ by simp [m]
  have hmc : ∀ r, ContinuousOn (m r) S := by
    intro r
    have h1 : ContinuousOn (fun r' : ℝ ↦ printedAlpha z r' * r' - printedAlpha z r * r) S :=
      (hA.mul continuousOn_id).sub continuousOn_const
    have h2 : ContinuousOn (fun r' : ℝ ↦ printedBeta z r' - printedBeta z r) S :=
      hBc.sub continuousOn_const
    have h3 : ContinuousOn (fun r' : ℝ ↦ printedAlpha z r' - printedAlpha z r) S :=
      hA.sub continuousOn_const
    have h4 : ContinuousOn
        (fun r' : ℝ ↦ 2 * |printedAlpha z r' * printedAlpha z r| * |r - r'|) S :=
      (continuousOn_const.mul (hA.mul continuousOn_const).abs).mul
        (continuousOn_const.sub continuousOn_id).abs
    exact ((continuousOn_const.mul ((h1.pow 2).add (h2.pow 2))).sqrt).add
      ((continuousOn_const.mul (((h3.pow 2).add (h2.pow 2)).add h4)).sqrt)
  have hcont : ContinuousOn g S := by
    intro r hr
    have ht : Tendsto (m r) (𝓝[S] r) (𝓝 0) := by
      have h := hmc r r hr
      rwa [ContinuousWithinAt, hm0 r] at h
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ht
    filter_upwards [self_mem_nhdsWithin] with r' hr'
    rw [Real.dist_eq]
    exact hmod r hr r' hr'
  let x₀ : Fin n → Bool × Bool := fun _ ↦ (true, true)
  have hc : (0 : ℝ) < n / (a + n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set σ₀ := Real.sqrt (n / (a + n + 1)) with hσ₀
  have hσ₀pos : 0 < σ₀ := Real.sqrt_pos.2 hc
  have hroot : ∀ t : ℝ, 0 ≤ t →
      Real.sqrt (ENNReal.ofReal (n / (a + n + 1) * t ^ 2)).toReal = t * σ₀ := by
    intro t ht
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul hc.le, Real.sqrt_sq ht, mul_comm]
  have hg0 : g 0 = Real.sqrt z * σ₀ := by
    have hp : proj 0 = ⟨0, le_rfl, zero_le_one⟩ := Set.projIcc_left _
    have hα : printedAlpha z 0 = Real.sqrt z := by simp [printedAlpha]
    obtain ⟨-, hW⟩ := printedTransport_eq (e₀ := e₀) (e₁ := e₁) ⟨0, le_rfl, zero_le_one⟩ ha hn
      h₀ h₁ (printedAlpha z 0) (printedBeta z 0) x₀
    change printedTransport a ha n e₀ e₁ (proj 0) (printedAlpha z 0) (printedBeta z 0) = _
    rw [hp, ← hW, printed_endpoint_zero ha hn h₀ h₁ h₀₁ (printedAlpha z 0) (printedBeta z 0) x₀,
      hα, hroot _ (Real.sqrt_nonneg z)]
  have hr₁S : r₁ ∈ S := ⟨hr₁0, le_rfl⟩
  have hα₁ : printedAlpha z r₁ = 1 := by
    rw [printedAlpha, hr₁sq, sub_sub_cancel, div_self hz.ne', Real.sqrt_one]
  have hβ₁ : printedBeta z r₁ = 0 := by
    rw [printedBeta, hα₁]
    simp
  have hg1 : g r₁ = (1 - r₁) * σ₀ := by
    have hp : proj r₁ = ⟨r₁, hS r₁ hr₁S⟩ := Set.projIcc_of_mem zero_le_one (hS r₁ hr₁S)
    obtain ⟨-, hW⟩ := printedTransport_eq (e₀ := e₀) (e₁ := e₁) ⟨r₁, hS r₁ hr₁S⟩ ha hn
      h₀ h₁ 1 0 x₀
    change printedTransport a ha n e₀ e₁ (proj r₁) (printedAlpha z r₁) (printedBeta z r₁) = _
    rw [hp, hα₁, hβ₁, ← hW, printed_endpoint_top ⟨r₁, hS r₁ hr₁S⟩ ha hn h₀ h₁ h₀₁ 1 x₀]
    change Real.sqrt (ENNReal.ofReal (n / (a + n + 1) * (1 ^ 2 * (1 - r₁) ^ 2))).toReal = _
    rw [one_pow, one_mul, hroot _ (sub_nonneg.2 hr₁1)]
  have hmem : w * σ₀ ∈ Set.Icc (g r₁) (g 0) := by
    rw [hg0, hg1]
    exact ⟨mul_le_mul_of_nonneg_right hw₀ hσ₀pos.le, mul_le_mul_of_nonneg_right hw₁ hσ₀pos.le⟩
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hr₁0 hcont hmem
  have hρ : ((proj r : Set.Icc (0 : ℝ) 1) : ℝ) ^ 2 ≤ 1 - z := by
    rw [hcoe r hr]
    exact hsq r hr
  refine ⟨proj r, hρ, fun x ↦ ?_⟩
  intro R Φ q F L L' σ W
  obtain ⟨hv, hσpos, hΩ⟩ := printed_loss (e₀ := e₀) (e₁ := e₁) (proj r) ha hn h₀ h₁ h₀₁ hz hρ x
  obtain ⟨-, hW⟩ := printedTransport_eq (e₀ := e₀) (e₁ := e₁) (proj r) ha hn h₀ h₁
    (printedAlpha z (proj r)) (printedBeta z (proj r)) x
  have hv' : featureVariance (R.opinion n x) Φ = 1 := hv
  have hσ : σ = σ₀ := by
    change Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ) = _
    rw [hv', mul_one]
  have hW' : W = printedTransport a ha n e₀ e₁ (proj r) (printedAlpha z (proj r))
      (printedBeta z (proj r)) := hW
  refine ⟨hσpos, ?_, hΩ⟩
  rw [hW', hσ, ← hgr]
  change _ = printedTransport a ha n e₀ e₁ (proj r) (printedAlpha z r) (printedBeta z r)
  rw [hcoe r hr]




theorem printed_upper_boundary (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n)
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ 1 signX fun e ↦ 0 * signY e
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance q Φ)
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    σ ^ 2 = n / (a + n + 1) ∧ W = (1 - ρ) * σ ∧ R.featureLoss Φ n x = (1 + ρ) * (σ * W) := by
  intro R Φ q F L L' σ W
  obtain ⟨c₁, c₂⟩ := printed_coordinates (e₀ := e₀) (e₁ := e₁) ρ ha h₀ h₁ h₀₁ 1 0 x
  have hT : quadraticTransportSq L L' =
      ENNReal.ofReal (n / (a + n + 1) * (1 ^ 2 * (1 - ρ) ^ 2)) :=
    printed_endpoint_top ρ ha hn h₀ h₁ h₀₁ 1 x
  have hc : (0 : ℝ) < n / (a + n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hv : featureVariance (R.opinion n x) Φ = 1 := by
    rw [show featureVariance (R.opinion n x) Φ = (1 : ℝ) ^ 2 + 0 ^ 2 from c₁]
    norm_num
  have hσ : σ = Real.sqrt (n / (a + n + 1)) := by
    change Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ) = _
    rw [hv, mul_one]
  have hσ2 : σ ^ 2 = n / (a + n + 1) := by rw [hσ, Real.sq_sqrt hc.le]
  have hW : W = (1 - ρ) * σ := by
    change Real.sqrt (quadraticTransportSq L L').toReal = _
    rw [hT, hσ, ENNReal.toReal_ofReal (by positivity), one_pow, one_mul, Real.sqrt_mul hc.le,
      Real.sqrt_sq (sub_nonneg.2 ρ.2.2), mul_comm]
  refine ⟨hσ2, hW, ?_⟩
  rw [show R.featureLoss Φ n x = n / (a + n + 1) * (1 ^ 2 * (1 - ρ ^ 2)) from c₂, hW, ← hσ2]
  ring





theorem printed_region (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) {w z : ℝ} (hz : 0 < z) (hl : w ^ 2 ≤ z) (hu : z ≤ 2 * w - w ^ 2) :
    ∃ ρ : Set.Icc (0 : ℝ) 1, (ρ : ℝ) ^ 2 ≤ 1 - z ∧ ∀ x : Fin n → Bool × Bool,
      let R := signRule ρ ha n
      let Φ : Bool × Bool → H :=
        planar e₀ e₁ (printedAlpha z ρ) signX fun e ↦ printedBeta z ρ * signY e
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
      let σ := Real.sqrt (n / (a + n + 1) * featureVariance q Φ)
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      0 < σ ∧ W = w * σ ∧ R.featureLoss Φ n x = z * σ ^ 2 := by
  have hz1 : z ≤ 1 := by nlinarith [sq_nonneg (1 - w)]
  have hw0 : 0 ≤ w := by nlinarith [sq_nonneg w]
  have hw₁ : w ≤ Real.sqrt z := by
    rw [← Real.sqrt_sq hw0]
    exact Real.sqrt_le_sqrt hl
  have hw₀ : 1 - Real.sqrt (1 - z) ≤ w := by
    rcases le_total (1 - w) 0 with h | h
    · linarith [Real.sqrt_nonneg (1 - z)]
    · have h2 : (1 - w) ^ 2 ≤ 1 - z := by nlinarith
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq h] at h3
      linarith
  exact printed_intermediate ha hn h₀ h₁ h₀₁ hz hz1 hw₀ hw₁

end CovarianceLoss.TransportRegion
