import CovarianceLoss.QuantilePosterior.ChainMaximal
import CovarianceLoss.QuantilePosterior.Symmetrization
import CovarianceLoss.QuantileUpdate

















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Finset unitInterval
open CovarianceLoss.HilbertCoupling.QuantileProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

 
structure RankPaths {ι : Type*} (h : ι → Ω → Path) (P : Measure Ω) : Prop where
  measurable : ∀ i, Measurable (h i)
  indep : iIndepFun h P
  monotone : ∀ i ω, Monotone (h i ω)
  map_zero : ∀ i ω, h i ω 0 = 0
  map_one : ∀ i ω, h i ω 1 = 1
  integral_eq : ∀ i (u : I), ∫ ω, h i ω u ∂P = u

namespace RankPaths

variable {ι : Type*} {h : ι → Ω → Path}

theorem mem_Icc (H : RankPaths h P) (i : ι) (ω : Ω) (u : I) : h i ω u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(H.map_zero i ω).symm.trans_le (H.monotone i ω u.2.1),
    (H.monotone i ω (show u ≤ 1 from u.2.2)).trans_eq (H.map_one i ω)⟩

theorem measurable_apply (H : RankPaths h P) (i : ι) (u : I) : Measurable fun ω => h i ω u :=
  (ContinuousMap.measurable_iff_eval.1 (H.measurable i)) u

theorem precomp (H : RankPaths h P) {κ : Type*} {g : κ → ι} (hg : Function.Injective g) :
    RankPaths (fun k => h (g k)) P where
  measurable _ := H.measurable _
  indep := H.indep.precomp hg
  monotone _ := H.monotone _
  map_zero _ := H.map_zero _
  map_one _ := H.map_one _
  integral_eq _ := H.integral_eq _

theorem integrable_apply [IsFiniteMeasure P] (H : RankPaths h P) (i : ι) (u : I) :
    Integrable (fun ω => h i ω u) P :=
  Integrable.of_bound (H.measurable_apply i u).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (H.mem_Icc i ω u).1]
    exact (H.mem_Icc i ω u).2)

end RankPaths

section Chain

 
noncomputable def chainMax (t : ℕ → I) (m : ℕ) (x : Path) : ℝ :=
  (range (m + 1)).sup' nonempty_range_add_one fun j => (x (t j) - x (t 0)) ^ 4

variable {t : ℕ → I} {m : ℕ} {x : Path}

theorem le_chainMax {j : ℕ} (hj : j ≤ m) : (x (t j) - x (t 0)) ^ 4 ≤ chainMax t m x :=
  le_sup' (fun j => (x (t j) - x (t 0)) ^ 4) (mem_range.2 (Nat.lt_succ_of_le hj))

theorem chainMax_le {c : ℝ} (h : ∀ j ≤ m, (x (t j) - x (t 0)) ^ 4 ≤ c) : chainMax t m x ≤ c :=
  sup'_le _ _ fun j hj => h j (Nat.le_of_lt_succ (mem_range.1 hj))

theorem chainMax_nonneg : 0 ≤ chainMax t m x :=
  (Even.pow_nonneg (by decide) _).trans (le_chainMax (Nat.zero_le m))

theorem continuous_chainMax (t : ℕ → I) (m : ℕ) : Continuous (chainMax t m) :=
  Continuous.finset_sup'_apply _ fun j _ => by fun_prop

theorem measurable_chainMax (t : ℕ → I) (m : ℕ) : Measurable (chainMax t m) :=
  (continuous_chainMax t m).measurable

theorem chainMax_le_of_abs_le {B : ℝ} (h : ∀ u, |x u| ≤ B) : chainMax t m x ≤ (2 * B) ^ 4 := by
  refine chainMax_le fun j _ => ?_
  rw [← Even.pow_abs (by decide : Even 4)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
  linarith [h (t j), h (t 0)]

end Chain

section Signed

variable {n : ℕ}





theorem sum_chainMax_signs_le (w : Fin n → ℝ) {x y : Fin n → Path} (hx : ∀ i, Monotone (x i))
    (hy : ∀ i, Monotone (y i)) (hx1 : ∀ i u, x i u ∈ Set.Icc (0 : ℝ) 1)
    (hy1 : ∀ i u, y i u ∈ Set.Icc (0 : ℝ) 1) {t : ℕ → I} (ht : Monotone t) (m : ℕ) :
    ∑ e : Fin n → Bool, chainMax t m (∑ i, (coinSign (e i) * w i) • (y i - x i)) ≤
      2 ^ n * 4800 *
        (∑ i, w i ^ 2 * ((x i (t m) - x i (t 0)) + (y i (t m) - y i (t 0)))) ^ 2 := by
  set S : ℕ → (Fin n → Bool) → ℝ :=
    fun j e => (∑ i, (coinSign (e i) * w i) • (y i - x i) : Path) (t j) with hS
  set G : ℕ → ℝ := fun j => ∑ i, w i ^ 2 * (x i (t j) + y i (t j)) with hG
  have hG1 (j k : ℕ) : G k - G j =
      ∑ i, w i ^ 2 * ((x i (t k) - x i (t j)) + (y i (t k) - y i (t j))) := by
    rw [hG, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hG2 : Monotone G := fun j k hjk => by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact add_le_add (hx i (ht hjk)) (hy i (ht hjk))
  have hS1 (j k : ℕ) (e : Fin n → Bool) : S k e - S j e = ∑ i, coinSign (e i) *
      (w i * ((y i (t k) - y i (t j)) - (x i (t k) - x i (t j)))) := by
    simp only [hS, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h1 (j k : ℕ) (hjk : j ≤ k) : ∫ e, ‖S k e - S j e‖ ^ 4 ∂Measure.count ≤
      2 ^ n * 3 * (G k - G j) ^ 2 := by
    rw [integral_count]
    simp only [hS1, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
    refine (sum_signs_pow_four_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) ?_ 2
    rw [hG1]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have a0 : 0 ≤ x i (t k) - x i (t j) := sub_nonneg.2 (hx i (ht hjk))
    have b0 : 0 ≤ y i (t k) - y i (t j) := sub_nonneg.2 (hy i (ht hjk))
    have a1 : x i (t k) - x i (t j) ≤ 1 := by linarith [(hx1 i (t k)).2, (hx1 i (t j)).1]
    have b1 : y i (t k) - y i (t j) ≤ 1 := by linarith [(hy1 i (t k)).2, (hy1 i (t j)).1]
    nlinarith [mul_nonneg a0 b0, mul_nonneg a0 (sub_nonneg.2 a1), mul_nonneg b0 (sub_nonneg.2 b1)]
  obtain ⟨N, -, -, hN, hN2⟩ := exists_dominating_chain (μ := Measure.count) (S := S) hG2
    (by positivity : (0 : ℝ) ≤ 2 ^ n * 3) (fun _ _ => Integrable.of_finite) h1 m 0
  rw [integral_count, zero_add, hG1] at hN2
  calc ∑ e : Fin n → Bool, chainMax t m (∑ i, (coinSign (e i) * w i) • (y i - x i))
      ≤ ∑ e, N e := sum_le_sum fun e _ => chainMax_le fun j hj => by
        have := hN j hj e
        rwa [zero_add, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] at this
    _ ≤ _ := hN2.trans_eq (by ring)

end Signed

section Moments

variable [IsProbabilityMeasure P] {n : ℕ} {h : Fin n → Ω → Path}



theorem RankPaths.integral_sq_increment_le (H : RankPaths h P) (c : Fin n → ℝ) {u v : I}
    (huv : v ≤ u) : ∫ ω, (∑ i, c i * (h i ω u - h i ω v)) ^ 2 ∂P ≤
      (∑ i, c i) ^ 2 * ((u : ℝ) - v) ^ 2 + (∑ i, c i ^ 2) * ((u : ℝ) - v) := by
  set X : Fin n → Ω → ℝ := fun i ω => c i * (h i ω u - h i ω v) with hX
  have h0 (i : Fin n) (ω : Ω) : 0 ≤ h i ω u - h i ω v := sub_nonneg.2 (H.monotone i ω huv)
  have h1 (i : Fin n) (ω : Ω) : h i ω u - h i ω v ≤ 1 := by
    linarith [(H.mem_Icc i ω u).2, (H.mem_Icc i ω v).1]
  have hD (i : Fin n) : Measurable fun ω => h i ω u - h i ω v :=
    (H.measurable_apply i u).sub (H.measurable_apply i v)
  have hDi (i : Fin n) : Integrable (fun ω => h i ω u - h i ω v) P :=
    (H.integrable_apply i u).sub (H.integrable_apply i v)
  have hDm (i : Fin n) : ∫ ω, (h i ω u - h i ω v) ∂P = (u : ℝ) - v := by
    rw [integral_sub (H.integrable_apply i u) (H.integrable_apply i v), H.integral_eq,
      H.integral_eq]
  have hL (i : Fin n) : MemLp (X i) 2 P :=
    MemLp.of_bound ((hD i).const_mul _).aestronglyMeasurable |c i| (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 i ω)]
      exact mul_le_of_le_one_right (abs_nonneg _) (h1 i ω))
  have hS : MemLp (∑ i, X i) 2 P := memLp_finsetSum' _ fun i _ => hL i
  have hE : ∫ ω, (∑ i, X i) ω ∂P = (∑ i, c i) * ((u : ℝ) - v) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two, sum_mul]
    exact sum_congr rfl fun i _ => by rw [hX, integral_const_mul, hDm]
  have hV : Var[∑ i, X i; P] ≤ (∑ i, c i ^ 2) * ((u : ℝ) - v) := by
    rw [IndepFun.variance_sum (fun i _ => hL i) fun i _ j _ hij => ?_, sum_mul]
    · refine sum_le_sum fun i _ => (variance_le_expectation_sq (hL i).aestronglyMeasurable).trans ?_
      have h2 : ∫ ω, (X i ^ 2) ω ∂P = c i ^ 2 * ∫ ω, (h i ω u - h i ω v) ^ 2 ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.pow_apply, hX, mul_pow])
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← hDm i]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hDi i)
        (ae_of_all _ fun ω => ?_)
      change (h i ω u - h i ω v) ^ 2 ≤ h i ω u - h i ω v
      nlinarith [h0 i ω, h1 i ω]
    · have hg (k : Fin n) : Measurable fun x : Path => c k * (x u - x v) := by fun_prop
      exact (H.indep.indepFun hij).comp (hg i) (hg j)
  have h3 := variance_eq_sub hS
  have h4 : ∫ ω, ((∑ i, X i) ^ 2 : Ω → ℝ) ω ∂P = ∫ ω, (∑ i, c i * (h i ω u - h i ω v)) ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.pow_apply, Finset.sum_apply, hX])
  rw [← h4]
  have h5 : ∫ ω, ((∑ i, X i) ^ 2 : Ω → ℝ) ω ∂P =
      Var[∑ i, X i; P] + ((∑ i, c i) * ((u : ℝ) - v)) ^ 2 := by
    rw [h3, hE]
    ring
  rw [h5, mul_pow]
  linarith

 
noncomputable def rankSum (w : Fin n → ℝ) (h : Fin n → Ω → Path) (ω : Ω) : Path :=
  ∑ i, w i • (identityPath - h i ω)

omit [MeasurableSpace Ω] in
theorem rankSum_apply (w : Fin n → ℝ) (h : Fin n → Ω → Path) (ω : Ω) (u : I) :
    rankSum w h ω u = ∑ i, w i * ((u : ℝ) - h i ω u) := by
  simp only [rankSum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rfl

 
noncomputable def pairSum (w : Fin n → ℝ) (p : Fin n → Path × Path) : Path :=
  ∑ i, w i • ((p i).2 - (p i).1)

theorem pairSum_apply (w : Fin n → ℝ) (p : Fin n → Path × Path) (u : I) :
    pairSum w p u = ∑ i, w i * ((p i).2 u - (p i).1 u) := by
  simp only [pairSum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

theorem measurable_pairSum (w : Fin n → ℝ) : Measurable (pairSum w) := by
  unfold pairSum
  fun_prop




theorem RankPaths.integral_chainMax_le (H : RankPaths h P) (w : Fin n → ℝ) {t : ℕ → I}
    (ht : Monotone t) (m : ℕ) : ∫ ω, chainMax t m (rankSum w h ω) ∂P ≤
      19200 * ((∑ i, w i ^ 2) ^ 2 * ((t m : ℝ) - t 0) ^ 2 +
        (∑ i, w i ^ 4) * ((t m : ℝ) - t 0)) := by
  set f : (Fin n → Path × Path) → ℝ := fun p => chainMax t m (pairSum w p) with hf
  have hfm : Measurable f := (measurable_chainMax t m).comp (measurable_pairSum w)
  set J : Ω × Ω → Fin n → Path × Path := fun z i => (h i z.1, h i z.2) with hJ
  have hJm : Measurable J := Measurable.of_eval fun i =>
    ((H.measurable i).comp measurable_fst).prodMk ((H.measurable i).comp measurable_snd)
  have hd (i : Fin n) (z : Ω × Ω) (u : I) : |h i z.2 u - h i z.1 u| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(H.mem_Icc i z.1 u).1, (H.mem_Icc i z.1 u).2, (H.mem_Icc i z.2 u).1,
      (H.mem_Icc i z.2 u).2]
  have hb (v : Fin n → ℝ) (z : Ω × Ω) (u : I) : |pairSum v (J z) u| ≤ ∑ i, |v i| := by
    rw [pairSum_apply]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hd i z u)
  have hint (v : Fin n → ℝ) : Integrable (fun z => chainMax t m (pairSum v (J z))) (P.prod P) :=
    Integrable.of_bound (((measurable_chainMax t m).comp
      (measurable_pairSum v)).comp hJm).aestronglyMeasurable ((2 * ∑ i, |v i|) ^ 4)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg chainMax_nonneg]
          exact chainMax_le_of_abs_le (hb v z))
  have h1 (ω : Ω) : chainMax t m (rankSum w h ω) ≤ ∫ ω', f (J (ω, ω')) ∂P := by
    refine chainMax_le fun j hj => ?_
    have hm (u : I) : Measurable fun ω' => pairSum w (J (ω, ω')) u := by
      simp only [pairSum_apply]
      change Measurable fun ω' => ∑ i, w i * (h i ω' u - h i ω u)
      exact Finset.measurable_sum _ fun i _ =>
        ((H.measurable_apply i u).sub measurable_const).const_mul _
    have hi (u : I) : Integrable (fun ω' => pairSum w (J (ω, ω')) u) P :=
      Integrable.of_bound (hm u).aestronglyMeasurable (∑ i, |w i|)
        (ae_of_all _ fun ω' => hb w (ω, ω') u)
    have he (u : I) : ∫ ω', pairSum w (J (ω, ω')) u ∂P = rankSum w h ω u := by
      simp only [pairSum_apply]
      change ∫ ω', ∑ i, w i * (h i ω' u - h i ω u) ∂P = _
      have hi' (i : Fin n) : Integrable (fun ω' => w i * (h i ω' u - h i ω u)) P :=
        ((H.integrable_apply i u).sub (integrable_const _)).const_mul _
      rw [integral_finsetSum _ fun i _ => hi' i, rankSum_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_sub (H.integrable_apply i u) (integrable_const _),
        H.integral_eq, integral_const, probReal_univ, one_smul]
    have hi4 : Integrable (fun ω' => (pairSum w (J (ω, ω')) (t j) -
        pairSum w (J (ω, ω')) (t 0)) ^ 4) P :=
      Integrable.of_bound (((hm _).sub (hm _)).pow_const 4).aestronglyMeasurable
        ((2 * ∑ i, |w i|) ^ 4) (ae_of_all _ fun ω' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]
          exact (le_chainMax hj).trans (chainMax_le_of_abs_le (m := m) (hb w (ω, ω'))))
    rw [← he, ← he, ← integral_sub (hi _) (hi _)]
    refine (pow_four_integral_le ((hi _).sub (hi _)) hi4).trans ?_
    exact integral_mono hi4 (Integrable.of_bound ((hfm.comp hJm).comp
      measurable_prodMk_left).aestronglyMeasurable ((2 * ∑ i, |w i|) ^ 4) (ae_of_all _ fun ω' => by
        rw [Real.norm_eq_abs, abs_of_nonneg chainMax_nonneg]
        exact chainMax_le_of_abs_le (hb w (ω, ω')))) fun ω' => le_chainMax hj
  have h2 : ∫ ω, chainMax t m (rankSum w h ω) ∂P ≤ ∫ z, f (J z) ∂(P.prod P) := by
    rw [integral_prod _ (hint w)]
    exact integral_mono_of_nonneg (ae_of_all _ fun ω => chainMax_nonneg)
      (hint w).integral_prod_left (ae_of_all _ h1)
  have h3 (e : Fin n → Bool) : ∫ z, f (J z) ∂(P.prod P) =
      ∫ z, chainMax t m (∑ i, (coinSign (e i) * w i) • (h i z.2 - h i z.1)) ∂(P.prod P) := by
    rw [← integral_exchange H.measurable H.indep e hfm]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    refine congrArg (chainMax t m) (sum_congr rfl fun i _ => ?_)
    dsimp only
    cases e i
    · rw [Bool.cond_false, coinSign, Bool.cond_false, neg_one_mul, neg_smul, ← smul_neg, neg_sub]
    · rw [Bool.cond_true, coinSign, Bool.cond_true, one_mul]
  have hint' (e : Fin n → Bool) : Integrable (fun z : Ω × Ω =>
      chainMax t m (∑ i, (coinSign (e i) * w i) • (h i z.2 - h i z.1))) (P.prod P) :=
    hint fun i => coinSign (e i) * w i
  set Z : Ω → ℝ := fun ω => ∑ i, w i ^ 2 * (h i ω (t m) - h i ω (t 0)) with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun i _ =>
    ((H.measurable_apply i _).sub (H.measurable_apply i _)).const_mul _
  have hZ0 (ω : Ω) : 0 ≤ Z ω := sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (H.monotone i ω (ht (Nat.zero_le m))))
  have hZ1 (ω : Ω) : Z ω ≤ ∑ i, w i ^ 2 := sum_le_sum fun i _ => mul_le_of_le_one_right
    (sq_nonneg _) (by linarith [(H.mem_Icc i ω (t m)).2, (H.mem_Icc i ω (t 0)).1])
  have hZi : Integrable (fun ω => Z ω ^ 2) P :=
    Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable ((∑ i, w i ^ 2) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hZ0 ω) (hZ1 ω) 2)
  have h4 : 2 ^ n * ∫ z, f (J z) ∂(P.prod P) ≤
      ∫ z : Ω × Ω, 2 ^ n * 4800 * (2 * Z z.1 ^ 2 + 2 * Z z.2 ^ 2) ∂(P.prod P) := by
    have h5 : 2 ^ n * ∫ z, f (J z) ∂(P.prod P) = ∑ e : Fin n → Bool,
        ∫ z, chainMax t m (∑ i, (coinSign (e i) * w i) • (h i z.2 - h i z.1)) ∂(P.prod P) := by
      rw [← sum_congr rfl fun e _ => h3 e, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    rw [h5, ← integral_finsetSum _ fun e _ => hint' e]
    refine integral_mono (integrable_finsetSum _ fun e _ => hint' e)
      (((hZi.comp_fst P).const_mul 2).add ((hZi.comp_snd P).const_mul 2) |>.const_mul _)
        fun z => ?_
    refine (sum_chainMax_signs_le w (fun i => H.monotone i z.1) (fun i => H.monotone i z.2)
      (fun i => H.mem_Icc i z.1) (fun i => H.mem_Icc i z.2) ht m).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : ∑ i, w i ^ 2 * ((h i z.1 (t m) - h i z.1 (t 0)) + (h i z.2 (t m) - h i z.2 (t 0))) =
        Z z.1 + Z z.2 := by
      rw [hZ, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => mul_add _ _ _
    rw [h6]
    nlinarith [sq_nonneg (Z z.1 - Z z.2)]
  have h7 : ∫ z : Ω × Ω, 2 ^ n * 4800 * (2 * Z z.1 ^ 2 + 2 * Z z.2 ^ 2) ∂(P.prod P) =
      2 ^ n * 4800 * (4 * ∫ ω, Z ω ^ 2 ∂P) := by
    rw [integral_const_mul, integral_add ((hZi.comp_fst P).const_mul 2)
      ((hZi.comp_snd P).const_mul 2), integral_const_mul, integral_const_mul,
      integral_fun_fst (fun ω => Z ω ^ 2), integral_fun_snd (fun ω => Z ω ^ 2), probReal_univ,
      one_smul]
    ring
  have h8 := H.integral_sq_increment_le (fun i => w i ^ 2) (ht (Nat.zero_le m))
  simp only [← pow_mul] at h8
  rw [h7, mul_assoc] at h4
  have h9 := le_of_mul_le_mul_left h4 (by positivity)
  refine h2.trans (h9.trans ?_)
  have h10 : ∫ ω, Z ω ^ 2 ∂P ≤ (∑ i, w i ^ 2) ^ 2 * ((t m : ℝ) - t 0) ^ 2 +
      (∑ i, w i ^ (2 * 2)) * ((t m : ℝ) - t 0) := h8
  norm_num at h10 ⊢
  linarith

end Moments

end CovarianceLoss.QuantilePosterior
