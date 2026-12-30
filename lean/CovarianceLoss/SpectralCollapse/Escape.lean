import CovarianceLoss.SpectralCollapse.EscapeInequality












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter CovarianceLoss.GaussianInterval
open scoped Topology

universe u

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E)



def IsLocalEigenfunction (lam : ℂ) (f : E → ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ x : Fin i → E, ‖deviation R P i x‖ ≤ δ →
    ∀ y, ‖defect R lam f i x y‖ ≤ ε

variable {R P} [IsProbabilityMeasure P] {lam : ℂ} {f : E → ℂ}



theorem tendsto_measureReal_deviation_le (ha : 0 ≤ a) (h0 : lam ≠ 0) (h1 : ‖lam‖ ≤ 1)
    (hre : lam.re ≤ 1 / 2) (hf : 0 < ∫ y, ‖f y - ∫ z, f z ∂P‖ ^ 2 ∂P)
    (hlocal : IsLocalEigenfunction R P lam f) (r : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖deviation R P n (samplePrefix n ω)‖ ≤ r}) atTop (𝓝 0) := by
   
  suffices h : ∀ b > 0, ∀ᶠ n : ℕ in atTop, (Measure.infinitePi fun _ : ℕ => P).real
      {ω | √n * ‖deviation R P n (samplePrefix n ω)‖ ≤ r} ≤ b by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
      measureReal_nonneg, fun b hb => ?_⟩
    filter_upwards [h (b / 2) (by positivity)] with n hn
    linarith
  intro b hb
  obtain ⟨F, hF⟩ : ∃ F, ∀ y, ‖f y‖ ≤ F :=
    ⟨∑ y, ‖f y‖, fun y => Finset.single_le_sum (f := fun y => ‖f y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩
  obtain ⟨y₀⟩ : Nonempty E := P.nonempty_of_neZero
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF y₀)
  have hlam : 0 < ‖lam‖ := norm_pos_iff.2 h0
  set V := ∫ y, ‖f y - ∫ z, f z ∂P‖ ^ 2 ∂P with hV
  set d := √(Fintype.card E) with hd
  set r' := d * max r 0 with hr'
  have hr'0 : 0 ≤ r' := by positivity
  set A := 2 * (r' * F + 1 + 1) + 1 with hA
  have hA0 : 0 < A := by positivity
   
  obtain ⟨L, hL, hL3⟩ : ∃ L : ℕ, (3 * A / b) ^ 2 / (‖lam‖ ^ 2 * V / 4) ≤ Real.log ((L : ℝ) / 2) ∧
      3 ≤ L :=
    (((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const
      two_pos)).eventually_ge_atTop _).and (eventually_ge_atTop 3)).exists
  have hL3' : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hlog : 0 < Real.log ((L : ℝ) / 2) := Real.log_pos (by linarith)
  set κ : ℝ := 2 * L with hκ
  have hκ0 : 0 < κ := by positivity
  set v := ‖lam‖ ^ 2 * V / 2 * Real.log ((L : ℝ) / 2) with hv
  have hv0 : 0 < v := by positivity
  have hthird : A / √(v / 2) ≤ b / 3 := by
    have h2 : (3 * A / b) ^ 2 ≤ v / 2 := by
      rw [div_le_iff₀ (by positivity)] at hL
      linarith
    have h3 : 3 * A / b ≤ √(v / 2) := Real.le_sqrt_of_sq_le h2
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
    calc A = b / 3 * (3 * A / b) := by field_simp
      _ ≤ b / 3 * √(v / 2) := by gcongr
   
  set t := √(3 * κ / b) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hfirst : κ / t ^ 2 = b / 3 := by
    rw [ht, Real.sq_sqrt (by positivity)]
    field_simp
  set M := κ * (r' + 2 * d * t) with hM
  have hM0 : 0 ≤ M := by positivity
   
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ : ∃ ε : ℝ, (κ ^ 3 * ε ^ 2 / 1 ^ 2 < b / 3 ∧ κ * M * ε < 1) ∧ 0 < ε := by
    have h2 : Tendsto (fun ε : ℝ => κ ^ 3 * ε ^ 2 / 1 ^ 2) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => κ ^ 3 * ε ^ 2 / 1 ^ 2 := by fun_prop
      simpa using h.tendsto 0
    have h3 : Tendsto (fun ε : ℝ => κ * M * ε) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => κ * M * ε := by fun_prop
      simpa using h.tendsto 0
    have h4 := ((h2.eventually_lt_const (show (0 : ℝ) < b / 3 by positivity)).and
      (h3.eventually_lt_const one_pos)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (h4.and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, N, hN⟩ := hlocal ε hε
   
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (L * (N + 1)), hsqrt.eventually_ge_atTop (M / δ),
    hsqrt.eventually_ge_atTop (120 * F * κ ^ 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((L : ℝ) * (a + 1)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn1 hn2 hn3 hn4 hn5
  have hLpos : 0 < L := by omega
  set k := n / L with hk
  have hkN : N + 1 ≤ k := (Nat.le_div_iff_mul_le hLpos).2 (by linarith)
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hnk : n < L * (k + 1) := by
    have := Nat.lt_mul_div_succ n hLpos
    simpa [hk] using this
  have hnk' : (n : ℝ) + 1 ≤ L * (k + 1) := by exact_mod_cast hnk
  have hkn' : (L : ℝ) * k ≤ n := by exact_mod_cast Nat.mul_div_le n L
  have hkn : k < n := by
    have h2 : (3 : ℝ) * k ≤ L * k := by gcongr
    have h3 : (k : ℝ) < n := by linarith
    exact_mod_cast h3
  have hn0 : 0 < n := by omega
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0'
  have hratio : a + n + 1 ≤ κ * (a + k) := by
    have h2 : (L : ℝ) ≤ L * k := le_mul_of_one_le_right (by positivity) hk1'
    have h3 : a ≤ L * a := le_mul_of_one_le_left ha (by linarith)
    calc a + n + 1 ≤ 2 * (L * a) + 2 * (L * k) := by linarith
      _ = κ * (a + k) := by rw [hκ]; ring
  have hvar : v ≤ n / (a + n) * ‖lam‖ ^ 2 * Real.log ((a + n + 1) / (a + k + 1)) * V := by
    have h2 : (1 : ℝ) / 2 ≤ n / (a + n) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith
    have h3 : (L : ℝ) / 2 ≤ (a + n + 1) / (a + k + 1) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      calc (L : ℝ) * (a + k + 1) = L * (a + 1) + L * k := by ring
        _ ≤ (a + n + 1) * 2 := by linarith
    have h4 : Real.log ((L : ℝ) / 2) ≤ Real.log ((a + n + 1) / (a + k + 1)) :=
      Real.log_le_log (by positivity) h3
    calc v = 1 / 2 * ‖lam‖ ^ 2 * Real.log ((L : ℝ) / 2) * V := by rw [hv]; ring
      _ ≤ _ := by gcongr
  have hmain := escape_le (R := R) (P := P) (lam := lam) (f := f) (r := r') (η := 1) ha
    (show 0 < a + (k : ℝ) by linarith) hkn hF h1 hre hratio hr'0 ht0 one_pos hε.le le_rfl
    (fun i hki _ x hx y => hN i (by omega) x (by
      refine (norm_le_l1 _).trans ?_
      have h2 : l1 (deviation R P i x) ≤ M / √n := by
        rw [le_div_iff₀ hsn]
        linarith
      refine h2.trans ?_
      rw [div_le_iff₀ hsn]
      rw [div_le_iff₀ hδ] at hn2
      linarith) y) hv0 hvar
  refine le_trans (measureReal_mono fun ω hω => ?_) (hmain.trans ?_)
  · rw [Set.mem_ofPred_eq] at hω ⊢
    calc √n * l1 (deviation R P n (samplePrefix n ω))
        ≤ √n * (d * ‖deviation R P n (samplePrefix n ω)‖) := by
          gcongr
          exact l1_le_sqrt_card_mul_norm _
      _ = d * (√n * ‖deviation R P n (samplePrefix n ω)‖) := by ring
      _ ≤ d * max r 0 := by
          gcongr
          exact hω.trans (le_max_left _ _)
  · have h2 : 120 * F * κ ^ 2 / √n ≤ 1 := (div_le_one₀ hsn).2 hn3
    have h3 : (2 * (r' * F + 1 + κ * M * ε) + 120 * F * κ ^ 2 / √n) / √(v / 2) ≤ A / √(v / 2) := by
      gcongr
      rw [hA]
      linarith
    linarith

end CovarianceLoss.SpectralCollapse
