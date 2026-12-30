import CovarianceLoss.MeanSquareLimit

open MeasureTheory Filter Topology

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U V Θ : Ω → H} {b b' d : Ω → ℝ}

noncomputable def traceVariance (b : Ω → ℝ) (U : Ω → H) (ω : Ω) : ℝ :=
  b ω - ‖U ω‖ ^ 2

noncomputable def tracePotential (b : Ω → ℝ) (U : Ω → H) (c : H) (t : ℝ) (ω : Ω) : ℝ :=
  ‖U ω - c‖ ^ 2 + traceVariance b U ω / t

omit [IsFiniteMeasure μ] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem integrable_traceVariance (hb : Integrable b μ) (hU : MemLp U 2 μ) :
    Integrable (traceVariance b U) μ :=
  hb.sub hU.norm.integrable_sq

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem integrable_tracePotential (hb : Integrable b μ) (hU : MemLp U 2 μ) (c : H) (t : ℝ) :
    Integrable (tracePotential b U c t) μ :=
  ((hU.sub (memLp_const c)).norm.integrable_sq).add
    ((integrable_traceVariance hb hU).div_const t)

theorem conditional_squared_error (hm : m ≤ m₀) (hV : MemLp V 2 μ)
    (hU : U =ᵐ[μ] μ[V | m]) (c : H) :
    μ[fun ω ↦ ‖V ω - c‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖U ω - c‖ ^ 2 + μ[fun ω ↦ ‖V ω - U ω‖ ^ 2 | m] ω := by
  have hU₂ : MemLp U 2 μ := (hV.condExp (by norm_num)).ae_eq hU.symm
  have ha : Integrable (fun ω ↦ ‖U ω - c‖ ^ 2) μ :=
    (hU₂.sub (memLp_const c)).norm.integrable_sq
  have hr : Integrable (fun ω ↦ ‖V ω - U ω‖ ^ 2) μ := (hV.sub hU₂).norm.integrable_sq
  have hma : AEStronglyMeasurable[m] (fun ω ↦ ‖U ω - c‖ ^ 2) μ := by
    have hs : StronglyMeasurable[m] (fun ω ↦ μ[V | m] ω - c) :=
      stronglyMeasurable_condExp.sub stronglyMeasurable_const
    refine (hs.norm.pow 2).aestronglyMeasurable.congr ?_
    filter_upwards [hU] with ω hω
    simp only [hω, Pi.pow_apply]
  have hv : Integrable (fun ω ↦ ‖V ω - c‖ ^ 2) μ :=
    (hV.sub (memLp_const c)).norm.integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hv
    (fun _ _ _ ↦ (ha.add integrable_condExp).integrableOn) ?_
    (hma.add stronglyMeasurable_condExp.aestronglyMeasurable)).symm
  intro s hs _
  simp only [Pi.add_apply]
  rw [integral_add ha.restrict integrable_condExp.restrict, setIntegral_condExp hm hr hs]
  have hu : U =ᵐ[μ.restrict s] (μ.restrict s)[V | m] :=
    (hU.filter_mono ae_restrict_le).trans
      (condExp_restrict_ae_eq_restrict hm hs (hV.integrable (by norm_num))).symm
  rw [orthogonality_cost hm (hV.restrict s) hu c]
  simp only [add_sub_cancel]

theorem conditional_trace_step (hm : m ≤ m₀) (hV : MemLp V 2 μ)
    (hU : U =ᵐ[μ] μ[V | m]) (hb' : Integrable b' μ) (hb : b =ᵐ[μ] μ[b' | m])
    (c : H) {t : ℝ} (ht : 0 < t)
    (hstep : μ[fun ω ↦ ‖V ω - U ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ (traceVariance b U ω - d ω) / t ^ 2) :
    (μ[traceVariance b' V | m] =ᵐ[μ] fun ω ↦
      (1 - 1 / t ^ 2) * traceVariance b U ω + d ω / t ^ 2) ∧
    (μ[tracePotential b' V c (t + 1) | m] =ᵐ[μ] fun ω ↦
      tracePotential b U c t ω - d ω / (t * (t + 1))) := by
  have hvar : μ[traceVariance b' V | m] =ᵐ[μ] fun ω ↦
      (1 - 1 / t ^ 2) * traceVariance b U ω + d ω / t ^ 2 := by
    have hzero := conditional_squared_error hm hV hU 0
    simp only [sub_zero] at hzero
    filter_upwards [condExp_sub hb' hV.norm.integrable_sq m, hb, hzero, hstep]
      with ω hs hbω hz h
    refine hs.trans ?_
    simp only [Pi.sub_apply, hz, ← hbω, h, traceVariance]
    ring
  refine ⟨hvar, ?_⟩
  have ha : Integrable (fun ω ↦ ‖V ω - c‖ ^ 2) μ :=
    (hV.sub (memLp_const c)).norm.integrable_sq
  have hv := integrable_traceVariance hb' hV
  have he : tracePotential b' V c (t + 1) =
      (fun ω ↦ ‖V ω - c‖ ^ 2) + (t + 1)⁻¹ • traceVariance b' V := by
    ext ω
    simp only [tracePotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he]
  filter_upwards [condExp_add ha (hv.smul (t + 1)⁻¹) m, hvar,
    condExp_smul (μ := μ) (t + 1)⁻¹ (traceVariance b' V) m,
    conditional_squared_error hm hV hU c, hstep] with ω hs hvω hmul hc hj
  refine hs.trans ?_
  simp only [Pi.add_apply, hc, hj, hmul, Pi.smul_apply, smul_eq_mul, hvω, tracePotential]
  field_simp
  ring

variable {X : ℕ → Ω → H} {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {ℱ : Filtration ℕ m₀}

theorem projected_tower {W : Ω → H} {m' : MeasurableSpace Ω} (hm : m ≤ m')
    (hm' : m' ≤ m₀) (hU : U =ᵐ[μ] μ[W | m]) (hV : V =ᵐ[μ] μ[W | m']) :
    U =ᵐ[μ] μ[V | m] :=
  hU.trans ((condExp_congr_ae hV).trans (condExp_condExp_of_le hm hm')).symm

theorem tracePotential_limit [TopologicalSpace.SeparableSpace H]
    (hV : MemLp V 2 μ) (hX : ∀ k, X k =ᵐ[μ] μ[V | ℱ k])
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω)))
    (hY : ∀ k, Y k =ᵐ[μ] μ[Z | ℱ k])
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (c : H) :
    Tendsto (fun k ↦ ∫ ω, tracePotential (Y k) (X k) c (t k) ω ∂μ) atTop
      (𝓝 (∫ ω, ‖Θ ω - c‖ ^ 2 ∂μ)) := by
  have hx (k) : X (0 + k) =ᵐ[μ] μ[V | ℱ k] := by rw [zero_add]; exact hX k
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (0 + k) ω) atTop (𝓝 (Θ ω)) := by
    simpa only [zero_add] using hΘ
  have he := terminal_condExp ℱ X 0 Θ hx hl
  have hΘ₂ : MemLp Θ 2 μ := (hV.condExp (by norm_num)).ae_eq he.symm
  have hlim := feature_mean_square_limit ℱ X 0 Θ hV hx hl
  simp only [zero_add] at hlim
  have hcent (u : H) : Tendsto (fun k ↦ ∫ ω, ‖X k ω - u‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, ‖Θ ω - u‖ ^ 2 ∂μ)) := by
    have hs := hlim.const_sub (∫ ω, ‖Θ ω - u‖ ^ 2 ∂μ)
    rw [sub_zero] at hs
    refine hs.congr fun k ↦ ?_
    have hkt := projected_tower (le_iSup ℱ k) (iSup_le ℱ.le) (hX k) he
    simp_rw [norm_sub_rev (X k _ ) (Θ _)]
    rw [orthogonality_cost (ℱ.le k) hΘ₂ hkt u, sub_sub_cancel]
  have hraw := hcent 0
  simp only [sub_zero] at hraw
  have ht' := (hraw.const_sub (∫ ω, Z ω ∂μ)).div_atTop ht
  have hp := (hcent c).add ht'
  rw [add_zero] at hp
  refine hp.congr fun k ↦ ?_
  have hX₂ : MemLp (X k) 2 μ := (hV.condExp (by norm_num)).ae_eq (hX k).symm
  have hY₁ : Integrable (Y k) μ := integrable_condExp.congr (hY k).symm
  have ha : Integrable (fun ω ↦ ‖X k ω - c‖ ^ 2) μ :=
    (hX₂.sub (memLp_const c)).norm.integrable_sq
  simp only [tracePotential]
  rw [integral_add ha ((integrable_traceVariance hY₁ hX₂).div_const _), integral_div]
  unfold traceVariance
  rw [integral_sub hY₁ hX₂.norm.integrable_sq, integral_congr_ae (hY k),
    integral_condExp (ℱ.le k)]

theorem forward_trace_sum [TopologicalSpace.SeparableSpace H]
    (n : ℕ) {a : ℝ} (ha : 0 < a) (c : H) (D : ℕ → Ω → ℝ)
    (hV : MemLp V 2 μ) (hX : ∀ k, X k =ᵐ[μ] μ[V | ℱ k])
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω)))
    (hY : ∀ k, Y k =ᵐ[μ] μ[Z | ℱ k]) (h₀ : X 0 =ᵐ[μ] fun _ ↦ c)
    (hd : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ D (n + k) ω)
    (hstep : ∀ k, μ[fun ω ↦ ‖X (k + 1) ω - X k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ (traceVariance (Y k) (X k) ω - D (n + k) ω) / (a + (n + k : ℕ) + 1) ^ 2) :
    HasSum (fun k : ℕ ↦ (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)))
      ((∫ ω, traceVariance (Y 0) (X 0) ω ∂μ) / (a + n + 1) - ∫ ω, ‖Θ ω - c‖ ^ 2 ∂μ) := by
  let t (k : ℕ) := a + (n + k : ℕ) + 1
  let L (k : ℕ) := tracePotential (Y k) (X k) c (t k)
  let e (k : ℕ) := ∫ ω, L k ω ∂μ
  have hX₂ (k) : MemLp (X k) 2 μ := (hV.condExp (by norm_num)).ae_eq (hX k).symm
  have hY₁ (k) : Integrable (Y k) μ := integrable_condExp.congr (hY k).symm
  have hL (k) : Integrable (L k) μ := integrable_tracePotential (hY₁ k) (hX₂ k) c _
  have ht : Tendsto t atTop atTop := by
    simp only [t, Nat.cast_add]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  have he₀ : e 0 = (∫ ω, traceVariance (Y 0) (X 0) ω ∂μ) / (a + n + 1) := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [h₀] with ω hω
    simp [L, tracePotential, t, hω]
  have he (k : ℕ) : (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)) = e k - e (k + 1) := by
    have hle := ℱ.mono (Nat.le_succ k)
    have hxx := projected_tower hle (ℱ.le _) (hX k) (hX (k + 1))
    have hyy := (hY k).trans ((condExp_congr_ae (hY (k + 1))).trans
      (condExp_condExp_of_le hle (ℱ.le _))).symm
    have hp := (conditional_trace_step (ℱ.le k) (hX₂ (k + 1)) hxx (hY₁ _) hyy c
      (show 0 < t k by unfold t; positivity) (hstep k)).2
    have ht₁ : t k + 1 = t (k + 1) := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    have ht₂ : t k + 1 = a + (n + k : ℕ) + 2 := by unfold t; ring
    unfold e
    rw [← integral_condExp (f := L (k + 1)) (ℱ.le k), ← integral_sub (hL k) integrable_condExp,
      ← integral_div]
    apply integral_congr_ae
    filter_upwards [hp] with ω hω
    rw [← ht₂]
    change _ / (t k * (t k + 1)) = L k ω - μ[L (k + 1) | ℱ k] ω
    unfold L
    rw [← ht₁, hω, sub_sub_cancel]
  rw [← he₀]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦
    div_nonneg (integral_nonneg_of_ae (hd k)) (by positivity)) _).2 ?_
  refine ((tracePotential_limit hV hX hΘ hY ht c).const_sub (e 0)).congr fun k ↦ ?_
  exact (Finset.sum_range_sub' e k).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ (he i).symm)

theorem forward_coupling_cost [TopologicalSpace.SeparableSpace H]
    (n : ℕ) {a : ℝ} (ha : 0 < a) (c : H) (D : ℕ → Ω → ℝ)
    (hV : MemLp V 2 μ) (hX : ∀ k, X k =ᵐ[μ] μ[V | ℱ k])
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω)))
    (hY : ∀ k, Y k =ᵐ[μ] μ[Z | ℱ k]) (h₀ : X 0 =ᵐ[μ] fun _ ↦ c)
    (hd : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ D (n + k) ω)
    (hstep : ∀ k, μ[fun ω ↦ ‖X (k + 1) ω - X k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ (traceVariance (Y k) (X k) ω - D (n + k) ω) / (a + (n + k : ℕ) + 1) ^ 2)
    (hvar : (∫ ω, ‖V ω - c‖ ^ 2 ∂μ) =
      (∫ ω, traceVariance (Y 0) (X 0) ω ∂μ) / (a + n + 1)) :
    (∫ ω, ‖Real.sqrt n • (Θ ω - c) - Real.sqrt n • (V ω - c)‖ ^ 2 ∂μ) =
      n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
        ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)) := by
  have hs := forward_trace_sum n ha c D hV hX hΘ hY h₀ hd hstep
  have he := terminal_condExp ℱ X 0 Θ
    (fun k ↦ by rw [zero_add]; exact hX k) (by simpa only [zero_add] using hΘ)
  rw [rescale_cost, hs.tsum_eq, orthogonality_cost (iSup_le ℱ.le) hV he c, hvar]

end CovarianceLoss.HilbertCoupling
