import CovarianceLoss.SpectralCollapse.MaximalInequality
import CovarianceLoss.SpectralCollapse.ShiftedSum
import CovarianceLoss.SpectralCollapse.StateRecursion
import CovarianceLoss.SpectralCollapse.WindowRecursion













namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset CovarianceLoss.GaussianInterval
open scoped ENNReal RealInnerProductSpace

universe u

section CentredTail

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {P : Measure E} [IsProbabilityMeasure P]

 
theorem integral_norm_sub_integral_sq_le {X : E → H} (hX : MemLp X 2 P) :
    ∫ y, ‖X y - ∫ z, X z ∂P‖ ^ 2 ∂P ≤ ∫ y, ‖X y‖ ^ 2 ∂P := by
  have h1 : Integrable X P := hX.integrable one_le_two
  have h2 : Integrable (fun y => ‖X y‖ ^ 2) P := hX.integrable_norm_pow two_ne_zero
  have h3 : Integrable (fun y => ⟪∫ z, X z ∂P, X y⟫) P := h1.const_inner _
  have h4 : Integrable (fun y => ‖X y‖ ^ 2 - 2 * ⟪∫ z, X z ∂P, X y⟫) P :=
    h2.sub (h3.const_mul 2)
  calc ∫ y, ‖X y - ∫ z, X z ∂P‖ ^ 2 ∂P
      = ∫ y, (‖X y‖ ^ 2 - 2 * ⟪∫ z, X z ∂P, X y⟫ + ‖∫ z, X z ∂P‖ ^ 2) ∂P :=
        integral_congr_ae (ae_of_all _ fun y => by
          change ‖X y - ∫ z, X z ∂P‖ ^ 2 = _
          rw [norm_sub_sq_real, real_inner_comm])
    _ = ∫ y, ‖X y‖ ^ 2 ∂P - ‖∫ z, X z ∂P‖ ^ 2 := by
        rw [integral_add h4 (integrable_const _),
          integral_sub h2 (h3.const_mul 2), integral_const_mul, integral_inner h1,
          real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
        ring
    _ ≤ ∫ y, ‖X y‖ ^ 2 ∂P := sub_le_self _ (sq_nonneg _)

variable [StandardBorelSpace E] {g : ∀ n, (Fin n → E) → E → H} {c : ℕ → ℝ} {C : ℝ}

 
theorem measureReal_exists_le_norm_centredSum_le
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2) (hcC : ∀ i, c i ≤ C)
    (hc : ∀ i x y, ‖g i x y‖ ≤ c i) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | ∃ j ≤ n, r ≤ ‖centredSum P g j ω‖} ≤
      (∑ i ∈ range n, c i ^ 2) / r ^ 2 := by
  have : Nonempty E := P.nonempty_of_neZero
  have hC : ∀ n x y, ‖g n x y‖ ≤ C := fun i x y => (hc i x y).trans (hcC i)
  have h1 := (boundedMartingale_centredSum (P := P) hg hC).measure_exists_le_norm_le n hr
  have hvar (i : ℕ) (x : Fin i → E) : nextVariance P g i x ≤ c i ^ 2 := by
    have hm : AEStronglyMeasurable (g i x) P :=
      ((hg i).comp_measurable measurable_prodMk_left).aestronglyMeasurable
    refine (integral_norm_sub_integral_sq_le (MemLp.of_bound hm _ (ae_of_all _ (hc i x)))).trans ?_
    calc ∫ y, ‖g i x y‖ ^ 2 ∂P ≤ ∫ _, c i ^ 2 ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
            (ae_of_all _ fun y => pow_le_pow_left₀ (norm_nonneg _) (hc i x y) 2)
      _ = c i ^ 2 := by simp
  have h2 : ∫ ω, ‖centredSum P g n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∑ i ∈ range n, c i ^ 2 := by
    rw [integral_sq_centredSum hg hC]
    refine sum_le_sum fun i _ => ?_
    calc ∫ ω, nextVariance P g i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P)
        ≤ ∫ _, c i ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => nextVariance_nonneg i _)
            (integrable_const _) (ae_of_all _ fun ω => hvar i _)
      _ = c i ^ 2 := by simp
  have h3 : 0 ≤ (∑ i ∈ range n, c i ^ 2) / r ^ 2 :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal h3 (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  exact div_le_div_of_nonneg_right h2 (sq_nonneg _)

end CentredTail

section Window

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]

 
noncomputable def windowNoise (k i : ℕ) (x : Fin i → E) (y : E) : EuclideanSpace ℝ E :=
  if k ≤ i then (a + i + 1)⁻¹ • R.kernelRow i x y else 0



noncomputable def windowDefect (lam : ℂ) (f : E → ℂ) (k n : ℕ) (M : ℝ) (i : ℕ) (x : Fin i → E)
    (y : E) : ℂ :=
  open Classical in
  if k ≤ i ∧ i < n ∧ √n * l1 (deviation R P i x) ≤ M then
    ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) * defect R lam f i x y
  else 0

variable {R P} {lam : ℂ} {f : E → ℂ} {k n : ℕ} {F M ε κ r t η v : ℝ}

omit [Fintype E] [MeasurableSingletonClass E] in
theorem sum_range_eq_sum_Ico {A : Type*} [AddCommMonoid A] {u : ℕ → A} (hkn : k ≤ n)
    (h : ∀ i < k, u i = 0) : ∑ i ∈ range n, u i = ∑ i ∈ Ico k n, u i := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) hkn,
    sum_eq_zero fun i hi => h i (mem_Ico.1 hi).2, zero_add]

 
theorem measureReal_windowNoise_le (ha : 0 ≤ a) (hk : 0 < a + k) (hkn : k ≤ n) (ht : 0 < t) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ∃ j ≤ n, t ≤ ‖centredSum P (windowNoise R k) j ω‖} ≤ (a + k)⁻¹ / t ^ 2 := by
  have hgain (i : ℕ) : (0 : ℝ) ≤ (a + i + 1)⁻¹ := by positivity
  have hgain1 (i : ℕ) : ((a + i + 1)⁻¹ : ℝ) ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  refine (measureReal_exists_le_norm_centredSum_le (P := P) (g := windowNoise R k)
    (c := fun i => if k ≤ i then (a + i + 1)⁻¹ else 0) (C := 1)
    (fun i => (measurable_of_countable _).stronglyMeasurable) (fun i => ?_) (fun i x y => ?_) n
    ht).trans ?_
  · split_ifs
    exacts [hgain1 i, zero_le_one]
  · unfold windowNoise
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (hgain i)]
      exact mul_le_of_le_one_right (hgain i) (R.norm_kernelRow_le_one i x y)
    · rw [norm_zero]
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [sum_range_eq_sum_Ico hkn fun i hi => by simp [not_le.2 hi]]
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (sum_gain_sq_le hk hkn)
    simp [(mem_Ico.1 hi).1]

 
theorem measureReal_windowDefect_le (ha : 0 ≤ a) (hk : 0 < a + k) (hkn : k ≤ n)
    (h1 : ‖lam‖ ≤ 1) (hκ : a + n + 1 ≤ κ * (a + k)) (hε : 0 ≤ ε)
    (hclose : ∀ i, k ≤ i → i < n → ∀ x : Fin i → E, √n * l1 (deviation R P i x) ≤ M →
      ∀ y, ‖defect R lam f i x y‖ ≤ ε) (hη : 0 < η) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ∃ j ≤ n, η ≤ ‖centredSum P (windowDefect R P lam f k n M) j ω‖} ≤
        κ ^ 3 * ε ^ 2 / η ^ 2 := by
  have hgain (i : ℕ) : (0 : ℝ) ≤ (a + i + 1)⁻¹ := by positivity
  have hgain1 (i : ℕ) : ((a + i + 1)⁻¹ : ℝ) ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hκ0 : 0 < κ := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hk.le
    linarith
  have htransfer (i : ℕ) (hki : k ≤ i) (hin : i < n) : ‖transfer a lam (i + 1) n‖ ≤ κ := by
    refine (norm_transfer_le ha h1 (Nat.succ_le_of_lt hin)).trans ?_
    have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
    rw [div_le_iff₀ (by positivity)]
    refine hκ.trans (mul_le_mul_of_nonneg_left ?_ hκ0.le)
    push_cast
    linarith
  refine (measureReal_exists_le_norm_centredSum_le (P := P) (g := windowDefect R P lam f k n M)
    (c := fun i => if k ≤ i then √n * (a + i + 1)⁻¹ * κ * ε else 0) (C := √n * κ * ε)
    (fun i => (measurable_of_countable _).stronglyMeasurable) (fun i => ?_) (fun i x y => ?_) n
    hη).trans ?_
  · split_ifs
    · calc √n * (a + i + 1)⁻¹ * κ * ε ≤ √n * 1 * κ * ε := by
            gcongr
            exact hgain1 i
        _ = √n * κ * ε := by rw [mul_one]
    · positivity
  · unfold windowDefect
    by_cases hki : k ≤ i
    · rw [ite_eq_left hki]
      split_ifs with hcase
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (hgain i))]
        gcongr
        · exact htransfer i hki hcase.2.1
        · exact hclose i hki hcase.2.1 x hcase.2.2 y
      · rw [norm_zero]
        have := hgain i
        positivity
    · rw [ite_eq_right hki, ite_eq_right fun h => hki h.1, norm_zero]
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [sum_range_eq_sum_Ico hkn fun i hi => by simp [not_le.2 hi]]
    have h2 : ∑ i ∈ Ico k n, (if k ≤ i then √n * (a + i + 1)⁻¹ * κ * ε else 0) ^ 2 =
        n * κ ^ 2 * ε ^ 2 * ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (mem_Ico.1 hi).1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn0]
      ring
    have h3 : (n : ℝ) * (a + k)⁻¹ ≤ κ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hk]
      linarith
    rw [h2]
    calc n * κ ^ 2 * ε ^ 2 * ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) ^ 2
        ≤ n * κ ^ 2 * ε ^ 2 * (a + k)⁻¹ := by
          gcongr
          exact sum_gain_sq_le hk hkn
      _ = n * (a + k)⁻¹ * (κ ^ 2 * ε ^ 2) := by ring
      _ ≤ κ * (κ ^ 2 * ε ^ 2) := by gcongr
      _ = κ ^ 3 * ε ^ 2 := by ring

 
theorem centredSum_windowNoise_succ_sub {i : ℕ} (hki : k ≤ i) (ω : ℕ → E) :
    centredSum P (windowNoise R k) (i + 1) ω - centredSum P (windowNoise R k) i ω =
      (a + i + 1)⁻¹ • (R.kernelRow i (samplePrefix i ω) (ω i) -
        pull R i (samplePrefix i ω) (massVec P)) := by
  have h1 (y : E) : windowNoise R k i (samplePrefix i ω) y =
      (a + i + 1)⁻¹ • R.kernelRow i (samplePrefix i ω) y := ite_eq_left hki
  rw [centredSum_succ_sub, nextMean]
  simp only [h1]
  rw [integral_smul, integral_eq_sum_massVec, ← smul_sub]
  rfl




theorem sqrt_mul_l1_deviation_le (ha : 0 ≤ a) (hk : 0 < a + k) (hn : 0 < n)
    (hκ : a + n + 1 ≤ κ * (a + k)) (hκ0 : 0 ≤ κ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hM : κ * (r + 2 * √(Fintype.card E) * t) ≤ M) {ω : ℕ → E}
    (hlast : √n * l1 (deviation R P n (samplePrefix n ω)) ≤ r)
    (hnoise : ∀ j ≤ n, ‖centredSum P (windowNoise R k) j ω‖ ≤ t / √n) {j : ℕ} (hkj : k ≤ j)
    (hjn : j ≤ n) : √n * l1 (deviation R P j (samplePrefix j ω)) ≤ M := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := mul_le_of_window (l1 (E := E)) ha
    (θ := fun j => deviation R P j (samplePrefix j ω))
    (S := fun j => centredSum P (windowNoise R k) j ω)
    (L := fun j => pull R j (samplePrefix j ω) (deviation R P j (samplePrefix j ω)))
    (k := k) (n := n) (m := 2 * √(Fintype.card E) * (t / √n))
    (fun i hki _ => by
      rw [samplePrefix_succ, deviation_snoc R P ha, centredSum_windowNoise_succ_sub hki])
    (fun i _ _ => l1_pull_le R i _ _)
    (fun i _ hin => by
      calc _ ≤ √(Fintype.card E) * ‖centredSum P (windowNoise R k) i ω -
              centredSum P (windowNoise R k) n ω‖ := l1_le_sqrt_card_mul_norm _
        _ ≤ √(Fintype.card E) * (t / √n + t / √n) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add (hnoise i hin) (hnoise n le_rfl))
        _ = _ := by ring) hkj hjn
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hj : 0 < a + j := by linarith
  have h2 : √n * (t / √n) = t := by field_simp
  have h3 : 0 ≤ r + 2 * √(Fintype.card E) * t := by positivity
  refine le_of_mul_le_mul_left ?_ hj
  calc (a + j) * (√n * l1 (deviation R P j (samplePrefix j ω)))
      = √n * ((a + j) * l1 (deviation R P j (samplePrefix j ω))) := by ring
    _ ≤ √n * ((a + n) * (l1 (deviation R P n (samplePrefix n ω)) +
          2 * √(Fintype.card E) * (t / √n))) := mul_le_mul_of_nonneg_left h1 hsn.le
    _ = (a + n) * (√n * l1 (deviation R P n (samplePrefix n ω)) +
          2 * √(Fintype.card E) * (√n * (t / √n))) := by ring
    _ ≤ (a + n) * (r + 2 * √(Fintype.card E) * t) := by
        rw [h2]
        gcongr
    _ ≤ κ * (a + k) * (r + 2 * √(Fintype.card E) * t) := by
        gcongr
        linarith
    _ = (a + k) * (κ * (r + 2 * √(Fintype.card E) * t)) := by ring
    _ ≤ (a + k) * M := by gcongr
    _ ≤ (a + j) * M := by
        have : 0 ≤ M := (mul_nonneg hκ0 h3).trans hM
        gcongr



theorem sqrt_mul_pairing_deviation_eq (ha : 0 ≤ a) (hkn : k ≤ n) (ω : ℕ → E)
    (hloc : ∀ i, k ≤ i → i < n → √n * l1 (deviation R P i (samplePrefix i ω)) ≤ M) :
    ((√n : ℝ) : ℂ) * pairing (deviation R P n (samplePrefix n ω)) f =
      ((√n : ℝ) : ℂ) * transfer a lam k n * pairing (deviation R P k (samplePrefix k ω)) f +
        ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n * lam) *
          (f (ω i) - ∫ y, f y ∂P) +
        centredSum P (windowDefect R P lam f k n M) n ω -
        ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
          pairing (deviation R P i (samplePrefix i ω)) (defect R lam f i (samplePrefix i ω)) := by
  have h1 := eq_prod_mul_add_sum hkn
    (z := fun i => pairing (deviation R P i (samplePrefix i ω)) f)
    (c := fun i => 1 - lam * ((a + i + 1)⁻¹ : ℝ))
    (w := fun i => ((a + i + 1)⁻¹ : ℝ) * (lam * (f (ω i) - ∫ z, f z ∂P) +
      (defect R lam f i (samplePrefix i ω) (ω i) - ∫ z, defect R lam f i (samplePrefix i ω) z ∂P) -
        pairing (deviation R P i (samplePrefix i ω)) (defect R lam f i (samplePrefix i ω))))
    (fun i _ _ => by rw [samplePrefix_succ, pairing_deviation_snoc R P ha])
  have h2 : centredSum P (windowDefect R P lam f k n M) n ω =
      ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
        (defect R lam f i (samplePrefix i ω) (ω i) -
          ∫ z, defect R lam f i (samplePrefix i ω) z ∂P) := by
    rw [centredSum, sum_range_eq_sum_Ico hkn]
    · refine sum_congr rfl fun i hi => ?_
      have hcase : k ≤ i ∧ i < n ∧ √n * l1 (deviation R P i (samplePrefix i ω)) ≤ M :=
        ⟨(mem_Ico.1 hi).1, (mem_Ico.1 hi).2, hloc i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2⟩
      have h3 (y : E) : windowDefect R P lam f k n M i (samplePrefix i ω) y =
          ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
            defect R lam f i (samplePrefix i ω) y := by
        rw [windowDefect, ite_eq_left hcase]
      rw [nextMean]
      simp only [h3]
      rw [integral_const_mul, mul_sub]
    · intro i hi
      have h3 (y : E) : windowDefect R P lam f k n M i (samplePrefix i ω) y = 0 := by
        rw [windowDefect, ite_eq_right fun h => absurd h.1 (not_le.2 hi)]
      rw [nextMean]
      simp only [h3, integral_zero, sub_zero]
  have h3 : ((√n : ℝ) : ℂ) * ∑ i ∈ Ico k n, transfer a lam (i + 1) n *
      (((a + i + 1)⁻¹ : ℝ) * (lam * (f (ω i) - ∫ z, f z ∂P) +
        (defect R lam f i (samplePrefix i ω) (ω i) -
          ∫ z, defect R lam f i (samplePrefix i ω) z ∂P) -
        pairing (deviation R P i (samplePrefix i ω)) (defect R lam f i (samplePrefix i ω)))) =
      ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n * lam) *
          (f (ω i) - ∫ y, f y ∂P) +
        ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
          (defect R lam f i (samplePrefix i ω) (ω i) -
            ∫ z, defect R lam f i (samplePrefix i ω) z ∂P) -
        ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
          pairing (deviation R P i (samplePrefix i ω)) (defect R lam f i (samplePrefix i ω)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have h4 : pairing (deviation R P n (samplePrefix n ω)) f =
      transfer a lam k n * pairing (deviation R P k (samplePrefix k ω)) f +
      ∑ i ∈ Ico k n, transfer a lam (i + 1) n *
      (((a + i + 1)⁻¹ : ℝ) * (lam * (f (ω i) - ∫ z, f z ∂P) +
        (defect R lam f i (samplePrefix i ω) (ω i) -
          ∫ z, defect R lam f i (samplePrefix i ω) z ∂P) -
        pairing (deviation R P i (samplePrefix i ω)) (defect R lam f i (samplePrefix i ω)))) := h1
  rw [h4, h2, mul_add, h3]
  ring








theorem escape_le (ha : 0 ≤ a) (hk : 0 < a + k) (hkn : k < n) (hF : ∀ y, ‖f y‖ ≤ F)
    (h1 : ‖lam‖ ≤ 1) (hre : lam.re ≤ 1 / 2) (hκ : a + n + 1 ≤ κ * (a + k)) (hr : 0 ≤ r)
    (ht : 0 < t) (hη : 0 < η) (hε : 0 ≤ ε) (hM : κ * (r + 2 * √(Fintype.card E) * t) ≤ M)
    (hclose : ∀ i, k ≤ i → i < n → ∀ x : Fin i → E, √n * l1 (deviation R P i x) ≤ M →
      ∀ y, ‖defect R lam f i x y‖ ≤ ε) (hv : 0 < v)
    (hvar : v ≤ n / (a + n) * ‖lam‖ ^ 2 * Real.log ((a + n + 1) / (a + k + 1)) *
      ∫ y, ‖f y - ∫ z, f z ∂P‖ ^ 2 ∂P) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * l1 (deviation R P n (samplePrefix n ω)) ≤ r} ≤
        κ / t ^ 2 + κ ^ 3 * ε ^ 2 / η ^ 2 +
          (2 * (r * F + η + κ * M * ε) + 120 * F * κ ^ 2 / √n) / √(v / 2) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
  have han : 0 < a + n := by positivity
  obtain ⟨y₀⟩ : Nonempty E := P.nonempty_of_neZero
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF y₀)
  have hκ0 : 0 < κ := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hk.le
    linarith
  have hM0 : 0 ≤ M := (mul_nonneg hκ0.le (by positivity)).trans hM
  have hratio : (n : ℝ) * (a + k)⁻¹ ≤ κ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hk]
    linarith
  have htransfer (i : ℕ) (hki : k ≤ i) (hin : i < n) :
      ‖transfer a lam (i + 1) n‖ ≤ (a + n + 1) / (a + (i + 1 : ℕ) + 1) :=
    norm_transfer_le ha h1 (Nat.succ_le_of_lt hin)
  have htransfer' (i : ℕ) (hki : k ≤ i) (hin : i < n) : ‖transfer a lam (i + 1) n‖ ≤ κ := by
    refine (htransfer i hki hin).trans ?_
    have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
    rw [div_le_iff₀ (by positivity)]
    refine hκ.trans (mul_le_mul_of_nonneg_left ?_ hκ0.le)
    push_cast
    linarith
   
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set c : ℕ → ℂ := fun i => (√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n * lam with hc
  set h : (Fin k → E) → ℂ := fun x => ((√n : ℝ) : ℂ) * transfer a lam k n *
    pairing (deviation R P k x) f with hh
  set ρ := r * F + η + κ * M * ε with hρ
  have hsub : {ω | √n * l1 (deviation R P n (samplePrefix n ω)) ≤ r} ⊆
      ({ω | ∃ j ≤ n, t / √n ≤ ‖centredSum P (windowNoise R k) j ω‖} ∪
        {ω | ∃ j ≤ n, η ≤ ‖centredSum P (windowDefect R P lam f k n M) j ω‖}) ∪
        {ω | ‖h (samplePrefix k ω) + ∑ i ∈ Ico k n, c i * (f (ω i) - ∫ y, f y ∂P)‖ ≤ ρ} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon hω
    obtain ⟨⟨hA, hB⟩, hC⟩ := hcon
    refine absurd hC (not_lt.2 ?_)
    have hloc (i : ℕ) (hki : k ≤ i) (hin : i < n) :
        √n * l1 (deviation R P i (samplePrefix i ω)) ≤ M :=
      sqrt_mul_l1_deviation_le ha hk hn hκ hκ0.le hr ht.le hM hω
        (fun j hj => (hA j hj).le) hki hin.le
    have heq := sqrt_mul_pairing_deviation_eq (R := R) (P := P) (lam := lam) (f := f) ha hkn.le ω
      hloc
    have h2 : h (samplePrefix k ω) + ∑ i ∈ Ico k n, c i * (f (ω i) - ∫ y, f y ∂P) =
        ((√n : ℝ) : ℂ) * pairing (deviation R P n (samplePrefix n ω)) f -
          centredSum P (windowDefect R P lam f k n M) n ω +
          ∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
            pairing (deviation R P i (samplePrefix i ω))
              (defect R lam f i (samplePrefix i ω)) := by
      rw [heq]
      ring
    have h3 : ‖((√n : ℝ) : ℂ) * pairing (deviation R P n (samplePrefix n ω)) f‖ ≤ r * F := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsn.le]
      calc √n * ‖pairing (deviation R P n (samplePrefix n ω)) f‖
          ≤ √n * (l1 (deviation R P n (samplePrefix n ω)) * F) := by
            gcongr
            exact norm_pairing_le _ hF
        _ = √n * l1 (deviation R P n (samplePrefix n ω)) * F := by ring
        _ ≤ r * F := by gcongr
    have h4 : ‖∑ i ∈ Ico k n, ((√n * (a + i + 1)⁻¹ : ℝ) * transfer a lam (i + 1) n) *
        pairing (deviation R P i (samplePrefix i ω)) (defect R lam f i (samplePrefix i ω))‖ ≤
          κ * M * ε := by
      calc _ ≤ ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ * ((a + n + 1) / (a + (i + 1 : ℕ) + 1))) *
            (M * ε) := by
            refine norm_sum_le_of_le _ fun i hi => ?_
            have hki := (mem_Ico.1 hi).1
            have hin := (mem_Ico.1 hi).2
            have hgain : (0 : ℝ) ≤ (a + i + 1)⁻¹ := by positivity
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg hsn.le hgain)]
            calc √n * (a + i + 1)⁻¹ * ‖transfer a lam (i + 1) n‖ *
                  ‖pairing (deviation R P i (samplePrefix i ω))
                    (defect R lam f i (samplePrefix i ω))‖
                ≤ √n * (a + i + 1)⁻¹ * ((a + n + 1) / (a + (i + 1 : ℕ) + 1)) *
                  (l1 (deviation R P i (samplePrefix i ω)) * ε) := by
                  gcongr
                  · exact htransfer i hki hin
                  · exact norm_pairing_le _ (hclose i hki hin _ (hloc i hki hin))
              _ = (a + i + 1)⁻¹ * ((a + n + 1) / (a + (i + 1 : ℕ) + 1)) *
                  (√n * l1 (deviation R P i (samplePrefix i ω)) * ε) := by ring
              _ ≤ _ := by
                  gcongr
                  exact hloc i hki hin
        _ = (∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) * ((a + n + 1) / (a + (i + 1 : ℕ) + 1))) *
            (M * ε) := by rw [sum_mul]
        _ ≤ κ * (M * ε) := by
            gcongr
            refine (sum_gain_mul_le ha hkn.le).trans ?_
            rw [div_le_iff₀ (by positivity)]
            refine hκ.trans (mul_le_mul_of_nonneg_left (by linarith) hκ0.le)
        _ = κ * M * ε := by ring
    rw [h2]
    calc _ ≤ ‖((√n : ℝ) : ℂ) * pairing (deviation R P n (samplePrefix n ω)) f‖ +
          ‖centredSum P (windowDefect R P lam f k n M) n ω‖ + κ * M * ε :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) h4)
      _ ≤ r * F + η + κ * M * ε := by
          gcongr
          exact (hB n le_rfl).le
  have hA : μ.real {ω | ∃ j ≤ n, t / √n ≤ ‖centredSum P (windowNoise R k) j ω‖} ≤
      κ / t ^ 2 := by
    refine (measureReal_windowNoise_le ha hk hkn.le (by positivity)).trans ?_
    rw [div_pow, Real.sq_sqrt hn'.le, div_div_eq_mul_div, mul_comm]
    exact div_le_div_of_nonneg_right hratio (sq_nonneg _)
  have hB : μ.real {ω | ∃ j ≤ n, η ≤ ‖centredSum P (windowDefect R P lam f k n M) j ω‖} ≤
      κ ^ 3 * ε ^ 2 / η ^ 2 :=
    measureReal_windowDefect_le ha hk hkn.le h1 hκ hε hclose hη
  have hC : μ.real {ω | ‖h (samplePrefix k ω) +
      ∑ i ∈ Ico k n, c i * (f (ω i) - ∫ y, f y ∂P)‖ ≤ ρ} ≤
        (2 * ρ + 60 * (2 * F * κ ^ 2 / √n)) / √(v / 2) := by
    have hint : Integrable f P := Integrable.of_finite
    have hmean : ‖∫ y, f y ∂P‖ ≤ F := by
      have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (ae_of_all _ hF)
      rwa [probReal_univ, mul_one] at this
    refine infinitePi_real_norm_add_sum_le P (h := h) (measurable_of_countable _)
      (f := fun y => f y - ∫ z, f z ∂P) (measurable_of_countable _) (B := 2 * F)
      (fun y => (norm_sub_le _ _).trans (by linarith [hF y])) ?_ (c := c) ?_ hv ?_ ?_
    · rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    · intro i hi
      have hki := (mem_Ico.1 hi).1
      have hin := (mem_Ico.1 hi).2
      have hki' : (k : ℝ) ≤ i := by exact_mod_cast hki
      have hgain : (0 : ℝ) ≤ (a + i + 1)⁻¹ := by positivity
      have hgain' : ((a + i + 1)⁻¹ : ℝ) ≤ (a + k)⁻¹ := inv_anti₀ hk (by linarith)
      have h2 : √n * (a + k)⁻¹ ≤ κ / √n := by
        rw [le_div_iff₀ hsn]
        calc √n * (a + k)⁻¹ * √n = √n * √n * (a + k)⁻¹ := by ring
          _ = n * (a + k)⁻¹ := by rw [Real.mul_self_sqrt hn'.le]
          _ ≤ κ := hratio
      have h3 : ‖c i‖ ≤ κ / √n * κ * 1 := by
        rw [hc]
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hsn.le hgain)]
        gcongr
        · exact (mul_le_mul_of_nonneg_left hgain' hsn.le).trans h2
        · exact htransfer' i hki hin
      calc ‖c i‖ * (2 * F) ≤ κ / √n * κ * 1 * (2 * F) := by gcongr
        _ = 2 * F * κ ^ 2 / √n := by ring
    · refine hvar.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
      calc n / (a + n) * ‖lam‖ ^ 2 * Real.log ((a + n + 1) / (a + k + 1))
          ≤ n / (a + n) * ‖lam‖ ^ 2 * ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) := by
            gcongr
            exact log_le_sum_gain ha hkn.le
        _ ≤ ∑ i ∈ Ico k n, ‖c i‖ ^ 2 := by
            rw [mul_sum]
            refine sum_le_sum fun i hi => ?_
            have hi1 : (0 : ℝ) < a + i + 1 := by positivity
            have h2 := le_norm_transfer_sq (a := a) hre (Nat.succ_le_of_lt (mem_Ico.1 hi).2)
              (by push_cast; linarith)
            rw [hc]
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg hsn.le (inv_nonneg.2 hi1.le)), mul_pow, mul_pow,
              mul_pow, Real.sq_sqrt hn'.le]
            calc n / (a + n) * ‖lam‖ ^ 2 * (a + i + 1)⁻¹
                = n * ((a + i + 1)⁻¹) ^ 2 * ((a + (i + 1 : ℕ)) / (a + n)) * ‖lam‖ ^ 2 := by
                  push_cast
                  field_simp
                  ring
              _ ≤ _ := by gcongr
    · positivity
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine add_le_add ((measureReal_union_le _ _).trans (add_le_add hA hB)) (hC.trans (le_of_eq ?_))
  ring

end Window

end CovarianceLoss.SpectralCollapse
