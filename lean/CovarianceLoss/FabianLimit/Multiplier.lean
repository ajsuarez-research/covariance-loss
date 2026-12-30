import CovarianceLoss.FabianLimit.CentredLimit














namespace CovarianceLoss.FabianLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology RealInnerProductSpace

section Clip

variable {E : Type*} [NormedAddCommGroup E]

 
noncomputable def clip (c : ℝ) (A₀ A : E) : E := if ‖A - A₀‖ ≤ c then A else A₀

theorem clip_eq {c : ℝ} {A₀ A : E} (h : ‖A - A₀‖ ≤ c) : clip c A₀ A = A := ite_eq_left h

theorem norm_clip_sub_le {c : ℝ} (hc : 0 ≤ c) (A₀ A : E) : ‖clip c A₀ A - A₀‖ ≤ c := by
  unfold clip
  split_ifs with h
  · exact h
  · simpa using hc

theorem stronglyMeasurable_clip {Ω : Type*} {m : MeasurableSpace Ω} {A : Ω → E}
    (hA : StronglyMeasurable[m] A) (c : ℝ) (A₀ : E) :
    StronglyMeasurable[m] fun ω => clip c A₀ (A ω) :=
  StronglyMeasurable.ite
    ((hA.sub stronglyMeasurable_const).norm.measurableSet_le stronglyMeasurable_const) hA
    stronglyMeasurable_const

theorem eventually_clip_eq {c : ℝ} (hc : 0 < c) {A₀ : E} {A : ℕ → E}
    (h : Tendsto A atTop (𝓝 A₀)) : ∀ᶠ n in atTop, clip c A₀ (A n) = A n :=
  ((tendsto_iff_norm_sub_tendsto_zero.1 h).eventually_le_const hc).mono fun _ => clip_eq

theorem tendsto_clip {c : ℝ} (hc : 0 < c) {A₀ : E} {A : ℕ → E} (h : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun n => clip c A₀ (A n)) atTop (𝓝 A₀) :=
  h.congr' ((eventually_clip_eq hc h).mono fun _ => Eq.symm)

end Clip

 
theorem NegligibleForcing.mono {γ e y : ℕ → ℝ} (hy : NegligibleForcing γ y) (h0 : ∀ n, 0 ≤ e n)
    (h : ∀ n, e n ≤ y n) : NegligibleForcing γ e :=
  .of_forall_le h0 fun ε hε => ⟨y, hy, fun n => (h n).trans (by linarith)⟩

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]



theorem inner_map_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H)
    (u : H) : ⟪u, T u⟫ = ∑ p : ι × ι, ⟪e p.1, u⟫ * ⟪e p.2, u⟫ / 2 *
      (⟪e p.1 + e p.2, T (e p.1 + e p.2)⟫ - ⟪e p.1, T (e p.1)⟫ - ⟪e p.2, T (e p.2)⟫) := by
  have h1 : ⟪u, T u⟫ = ∑ i, ∑ j, ⟪e i, u⟫ * ⟪e j, u⟫ * ⟪e i, T (e j)⟫ := by
    conv_lhs => rw [← e.sum_repr' u]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, ⟪e i, u⟫ * ⟪e j, u⟫ * ⟪e j, T (e i)⟫ = ⟪u, T u⟫ := by
    rw [h1, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_prod_type]
  calc ⟪u, T u⟫ = (⟪u, T u⟫ + ⟪u, T u⟫) / 2 := by ring
    _ = (∑ i, ∑ j, ⟪e i, u⟫ * ⟪e j, u⟫ * ⟪e i, T (e j)⟫ +
          ∑ i, ∑ j, ⟪e i, u⟫ * ⟪e j, u⟫ * ⟪e j, T (e i)⟫) / 2 := by rw [h2, ← h1]
    _ = _ := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      ring

 
theorem inner_sq_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ H) (v u : H) :
    ⟪u, v⟫ ^ 2 = ∑ p : ι × ι, ⟪e p.1, u⟫ * ⟪e p.2, u⟫ / 2 *
      (⟪e p.1 + e p.2, v⟫ ^ 2 - ⟪e p.1, v⟫ ^ 2 - ⟪e p.2, v⟫ ^ 2) := by
  have h (w : H) : ⟪w, (innerSL ℝ v).smulRight v w⟫ = ⟪w, v⟫ ^ 2 := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
      real_inner_comm w v, sq]
  simpa only [h] using inner_map_eq_sum e ((innerSL ℝ v).smulRight v) u



theorem integral_mul_le_of_condExp_le [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {g y : Ω → ℝ} {c K : ℝ} (hg : StronglyMeasurable[m] g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgc : ∀ ω, g ω ≤ c) (hy : Integrable y μ) (hK : μ[y | m] ≤ᵐ[μ] fun _ => K) :
    ∫ ω, g ω * y ω ∂μ ≤ K * ∫ ω, g ω ∂μ := by
  have hgm : AEStronglyMeasurable[m₀] g μ := (hg.mono hm).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ c := .of_forall fun ω => by
    rw [Real.norm_of_nonneg (hg0 ω)]
    exact hgc ω
  have hi : Integrable (fun ω => g ω * y ω) μ := hy.bdd_mul hgm hb
  have hi2 : Integrable (fun ω => g ω * (μ[y | m]) ω) μ := integrable_condExp.bdd_mul hgm hb
  have hgi : Integrable g μ := Integrable.of_bound hgm c hb
  have h1 : μ[fun ω => g ω * y ω | m] =ᵐ[μ] fun ω => g ω * (μ[y | m]) ω :=
    condExp_mul_of_stronglyMeasurable_left hg hi hy
  rw [← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_mono_ae hi2 (hgi.const_mul K) ?_
  filter_upwards [hK] with ω hω
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left hω (hg0 ω)




structure Innovations (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (γ : ℕ → ℝ) (V : ℕ → Ω → H)
    (Q₀ : H →L[ℝ] H) : Prop where
  measurable : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (V n)
  memLp : ∀ n, MemLp (V n) 2 μ
  centred : ∀ n, μ[V n | 𝒢 n] =ᵐ[μ] 0
  moment_le : ∃ K, ∀ n, μ[fun ω => ‖V n ω‖ ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => K
  variance : ∀ u, Tendsto (fun n =>
    ∫ ω, |(μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω - ⟪u, Q₀ u⟫| ∂μ) atTop (𝓝 0)
  lindeberg : ∀ r > 0, NegligibleForcing γ fun n =>
    ∫ ω in {ω | r ≤ γ n * ‖V n ω‖ ^ 2}, ‖V n ω‖ ^ 2 ∂μ

namespace Innovations

variable {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ} {V : ℕ → Ω → H} {Q₀ : H →L[ℝ] H}

variable [IsProbabilityMeasure μ]

 
theorem exists_moment_bound (h : Innovations μ 𝒢 γ V Q₀) :
    ∃ K, 0 ≤ K ∧ (∀ n, μ[fun ω => ‖V n ω‖ ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => K) ∧
      ∀ n, ∫ ω, ‖V n ω‖ ^ 2 ∂μ ≤ K := by
  obtain ⟨K, hK⟩ := h.moment_le
  have h1 (n : ℕ) : ∫ ω, ‖V n ω‖ ^ 2 ∂μ ≤ K := by
    rw [← integral_condExp (𝒢.le n)]
    refine (integral_mono_ae integrable_condExp (integrable_const K) (hK n)).trans_eq ?_
    simp
  exact ⟨K, (integral_nonneg fun ω => sq_nonneg _).trans (h1 0), hK, h1⟩




theorem exists_variance_bound [FiniteDimensional ℝ H] (h : Innovations μ 𝒢 γ V Q₀) :
    ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ n u,
      ∫ ω, |(μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω - ⟪u, Q₀ u⟫| ∂μ ≤ κ n * ‖u‖ ^ 2 := by
  classical
  set e := stdOrthonormalBasis ℝ H
  set Δ : ℕ → H → Ω → ℝ := fun n u ω =>
    (μ[fun ω => ⟪u, V n ω⟫ ^ 2 | 𝒢 n]) ω - ⟪u, Q₀ u⟫ with hΔ
  have hi (n : ℕ) (u : H) : Integrable (fun ω => ⟪u, V n ω⟫ ^ 2) μ :=
    ((h.memLp n).const_inner u).integrable_sq
  have hΔi (n : ℕ) (u : H) : Integrable (fun ω => |Δ n u ω|) μ :=
    (integrable_condExp.sub (integrable_const _)).abs
  refine ⟨fun n => ∑ p : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H),
    (∫ ω, |Δ n (e p.1 + e p.2) ω| ∂μ + ∫ ω, |Δ n (e p.1) ω| ∂μ + ∫ ω, |Δ n (e p.2) ω| ∂μ) / 2,
    ?_, fun n u => ?_⟩
  · have h1 : Tendsto (fun n => ∑ p : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H),
        (∫ ω, |Δ n (e p.1 + e p.2) ω| ∂μ + ∫ ω, |Δ n (e p.1) ω| ∂μ +
          ∫ ω, |Δ n (e p.2) ω| ∂μ) / 2) atTop
        (𝓝 (∑ _p : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H), (0 + 0 + 0) / 2)) :=
      tendsto_finsetSum _ fun p _ =>
        (((h.variance _).add (h.variance _)).add (h.variance _)).div_const 2
    simpa using h1
  · have h2 : ∀ᵐ ω ∂μ, Δ n u ω = ∑ p : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H),
        ⟪e p.1, u⟫ * ⟪e p.2, u⟫ / 2 *
          (Δ n (e p.1 + e p.2) ω - Δ n (e p.1) ω - Δ n (e p.2) ω) := by
      set X : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H) → Ω → ℝ := fun p =>
        (⟪e p.1, u⟫ * ⟪e p.2, u⟫ / 2) • ((fun ω => ⟪e p.1 + e p.2, V n ω⟫ ^ 2) -
          (fun ω => ⟪e p.1, V n ω⟫ ^ 2) - fun ω => ⟪e p.2, V n ω⟫ ^ 2) with hX
      have h3 : (fun ω => ⟪u, V n ω⟫ ^ 2) = ∑ p, X p := by
        funext ω
        rw [Finset.sum_apply, inner_sq_eq_sum e]
        rfl
      have h4 (p) : Integrable (X p) μ := (((hi n _).sub (hi n _)).sub (hi n _)).smul _
      have h5 (p) : μ[X p | 𝒢 n] =ᵐ[μ] (⟪e p.1, u⟫ * ⟪e p.2, u⟫ / 2) •
          (μ[fun ω => ⟪e p.1 + e p.2, V n ω⟫ ^ 2 | 𝒢 n] -
            μ[fun ω => ⟪e p.1, V n ω⟫ ^ 2 | 𝒢 n] - μ[fun ω => ⟪e p.2, V n ω⟫ ^ 2 | 𝒢 n]) := by
        refine (condExp_smul _ _ _).trans ?_
        filter_upwards [condExp_sub ((hi n (e p.1 + e p.2)).sub (hi n (e p.1)))
          (hi n (e p.2)) (𝒢 n),
          condExp_sub (hi n (e p.1 + e p.2)) (hi n (e p.1)) (𝒢 n)] with ω h6 h7
        simp only [Pi.smul_apply, Pi.sub_apply] at h6 h7 ⊢
        rw [h6, h7]
      have h6 := condExp_finsetSum (m := 𝒢 n) (s := univ) (f := X) (μ := μ) fun p _ => h4 p
      rw [← h3] at h6
      filter_upwards [h6, ae_all_iff.2 h5] with ω h7 h8
      rw [hΔ]
      simp only
      rw [h7, Finset.sum_apply, inner_map_eq_sum e Q₀ u, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [h8 p]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hc (i) : |⟪e i, u⟫| ≤ ‖u‖ := by
      have := abs_real_inner_le_norm (e i) u
      rwa [e.orthonormal.1 i, one_mul] at this
    have h9 : ∀ᵐ ω ∂μ, |Δ n u ω| ≤ ∑ p : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H),
        ‖u‖ ^ 2 / 2 * (|Δ n (e p.1 + e p.2) ω| + |Δ n (e p.1) ω| + |Δ n (e p.2) ω|) := by
      filter_upwards [h2] with ω hω
      rw [hω]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_div, abs_mul, abs_two]
      have h10 : |⟪e p.1, u⟫| * |⟪e p.2, u⟫| ≤ ‖u‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul (hc _) (hc _) (abs_nonneg _) (norm_nonneg _)
      refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h11 (p : Fin (Module.finrank ℝ H) × Fin (Module.finrank ℝ H)) :
        Integrable (fun ω => ‖u‖ ^ 2 / 2 *
          (|Δ n (e p.1 + e p.2) ω| + |Δ n (e p.1) ω| + |Δ n (e p.2) ω|)) μ :=
      (((hΔi n _).add (hΔi n _)).add (hΔi n _)).const_mul _
    refine (integral_mono_ae (hΔi n u) (integrable_finsetSum _ fun p _ => h11 p) h9).trans_eq ?_
    rw [integral_finsetSum _ fun p _ => h11 p, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    have h12 : Integrable (fun ω => |Δ n (e p.1 + e p.2) ω| + |Δ n (e p.1) ω|) μ :=
      (hΔi n _).add (hΔi n _)
    rw [integral_const_mul, integral_add h12 (hΔi n _), integral_add (hΔi n _) (hΔi n _)]
    ring

end Innovations



structure Multiplier (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (F : ℕ → Ω → H →L[ℝ] H)
    (Φ : H →L[ℝ] H) : Prop where
  measurable : ∀ n, StronglyMeasurable[𝒢 n] (F n)
  close : ∀ n ω, ‖F n ω - Φ‖ ≤ 1
  tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 Φ)

 
theorem abs_inner_sq_sub_le [CompleteSpace H] {F Φ : H →L[ℝ] H} (hF : ‖F - Φ‖ ≤ 1) (u v : H) :
    |⟪u, F v⟫ ^ 2 - ⟪ContinuousLinearMap.adjoint Φ u, v⟫ ^ 2| ≤
      ‖u‖ ^ 2 * (2 * ‖Φ‖ + 1) * (‖F - Φ‖ * ‖v‖ ^ 2) := by
  have e2 : ⟪u, F v⟫ ^ 2 - ⟪ContinuousLinearMap.adjoint Φ u, v⟫ ^ 2 =
      ⟪u, (F - Φ) v⟫ * ⟪u, (F + Φ) v⟫ := by
    have e3 : (F - Φ) v = F v - Φ v := by simp
    have e4 : (F + Φ) v = F v + Φ v := by simp
    rw [ContinuousLinearMap.adjoint_inner_left, e3, e4, inner_sub_right, inner_add_right]
    ring
  have b0 : ‖F + Φ‖ ≤ 2 * ‖Φ‖ + 1 := by
    calc ‖F + Φ‖ = ‖(F - Φ) + (Φ + Φ)‖ := by
          congr 1
          abel
      _ ≤ ‖F - Φ‖ + (‖Φ‖ + ‖Φ‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ 2 * ‖Φ‖ + 1 := by linarith
  have b1 : |⟪u, (F - Φ) v⟫| ≤ ‖u‖ * (‖F - Φ‖ * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have b2 : |⟪u, (F + Φ) v⟫| ≤ ‖u‖ * ((2 * ‖Φ‖ + 1) * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ b0 _) (norm_nonneg _))
  rw [e2, abs_mul]
  calc _ ≤ ‖u‖ * (‖F - Φ‖ * ‖v‖) * (‖u‖ * ((2 * ‖Φ‖ + 1) * ‖v‖)) :=
        mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

namespace Multiplier

variable {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ} {V : ℕ → Ω → H} {Q₀ Φ : H →L[ℝ] H}
  {F : ℕ → Ω → H →L[ℝ] H}

theorem norm_le (hF : Multiplier μ 𝒢 F Φ) (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ ‖Φ‖ + 1 := by
  calc ‖F n ω‖ = ‖Φ + (F n ω - Φ)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Φ‖ + 1 := (norm_add_le _ _).trans (by linarith [hF.close n ω])

theorem norm_apply_le (hF : Multiplier μ 𝒢 F Φ) (n : ℕ) (ω : Ω) (v : H) :
    ‖F n ω v‖ ≤ (‖Φ‖ + 1) * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (hF.norm_le n ω) _

theorem norm_apply_sq_le (hF : Multiplier μ 𝒢 F Φ) (n : ℕ) (ω : Ω) (v : H) :
    ‖F n ω v‖ ^ 2 ≤ (‖Φ‖ + 1) ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hF.norm_apply_le n ω v) 2

theorem stronglyMeasurable_apply (hF : Multiplier μ 𝒢 F Φ) (n : ℕ)
    (hV : StronglyMeasurable[𝒢 (n + 1)] (V n)) :
    StronglyMeasurable[𝒢 (n + 1)] fun ω => F n ω (V n ω) := by
  have hc : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  exact hc.comp_stronglyMeasurable (((hF.measurable n).mono (𝒢.mono n.le_succ)).prodMk hV)

theorem stronglyMeasurable_norm_sub (hF : Multiplier μ 𝒢 F Φ) (n : ℕ) :
    StronglyMeasurable[𝒢 n] fun ω => ‖F n ω - Φ‖ :=
  ((hF.measurable n).sub stronglyMeasurable_const).norm

theorem memLp_apply (hF : Multiplier μ 𝒢 F Φ) (h : Innovations μ 𝒢 γ V Q₀) (n : ℕ) :
    MemLp (fun ω => F n ω (V n ω)) 2 μ :=
  MemLp.of_le_mul (h.memLp n)
    ((hF.stronglyMeasurable_apply n (h.measurable n)).mono (𝒢.le _)).aestronglyMeasurable
    (.of_forall fun ω => hF.norm_apply_le n ω _)

variable [IsProbabilityMeasure μ]

theorem tendsto_integral_norm_sub (hF : Multiplier μ 𝒢 F Φ) :
    Tendsto (fun n => ∫ ω, ‖F n ω - Φ‖ ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ ω, ‖F n ω - Φ‖ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hF.stronglyMeasurable_norm_sub n).mono (𝒢.le n)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun ω => ?_) ?_
    · rw [norm_norm]
      exact hF.close n ω
    · filter_upwards [hF.tendsto] with ω hω
      exact tendsto_iff_norm_sub_tendsto_zero.1 hω
  simpa using h1

theorem condExp_apply_eq_zero [CompleteSpace H] (hF : Multiplier μ 𝒢 F Φ)
    (h : Innovations μ 𝒢 γ V Q₀) (n : ℕ) : μ[fun ω => F n ω (V n ω) | 𝒢 n] =ᵐ[μ] 0 := by
  have h1 : μ[fun ω => F n ω (V n ω) | 𝒢 n] =ᵐ[μ] fun ω => F n ω ((μ[V n | 𝒢 n]) ω) :=
    condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (𝒢.le n)
      (hF.measurable n) ((h.memLp n).integrable one_le_two) (‖Φ‖ + 1) (.of_forall (hF.norm_le n))
  filter_upwards [h1, h.centred n] with ω h2 h3
  rw [h2, h3, Pi.zero_apply, map_zero]

omit [IsProbabilityMeasure μ] in
theorem condExp_norm_sq_le (hF : Multiplier μ 𝒢 F Φ) (h : Innovations μ 𝒢 γ V Q₀) {K : ℝ} {n : ℕ}
    (hK : μ[fun ω => ‖V n ω‖ ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => K) :
    μ[fun ω => ‖F n ω (V n ω)‖ ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => (‖Φ‖ + 1) ^ 2 * K := by
  set c : ℝ := (‖Φ‖ + 1) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have h1 : μ[fun ω => ‖F n ω (V n ω)‖ ^ 2 | 𝒢 n] ≤ᵐ[μ] μ[fun ω => c * ‖V n ω‖ ^ 2 | 𝒢 n] :=
    condExp_mono (hF.memLp_apply h n).norm.integrable_sq
      ((h.memLp n).norm.integrable_sq.const_mul c)
      (.of_forall fun ω => hF.norm_apply_sq_le n ω _)
  have h2 : ∀ᵐ ω ∂μ, (μ[fun ω => c * ‖V n ω‖ ^ 2 | 𝒢 n]) ω =
      c * (μ[fun ω => ‖V n ω‖ ^ 2 | 𝒢 n]) ω := condExp_smul c (fun ω => ‖V n ω‖ ^ 2) (𝒢 n)
  clear_value c
  filter_upwards [h1, h2, hK] with ω h3 h4 h5
  exact h3.trans (h4.le.trans (mul_le_mul_of_nonneg_left h5 hc0))

 
theorem integral_abs_condExp_sub_le [CompleteSpace H] (hF : Multiplier μ 𝒢 F Φ)
    (h : Innovations μ 𝒢 γ V Q₀) {K : ℝ} {n : ℕ}
    (hK : μ[fun ω => ‖V n ω‖ ^ 2 | 𝒢 n] ≤ᵐ[μ] fun _ => K) (u : H) :
    ∫ ω, |(μ[fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 -
        ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2 | 𝒢 n]) ω| ∂μ ≤
      ‖u‖ ^ 2 * (2 * ‖Φ‖ + 1) * (K * ∫ ω, ‖F n ω - Φ‖ ∂μ) := by
  have hVi : Integrable (fun ω => ‖V n ω‖ ^ 2) μ := (h.memLp n).norm.integrable_sq
  have i1 : Integrable (fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2) μ :=
    ((hF.memLp_apply h n).const_inner u).integrable_sq
  have i2 : Integrable (fun ω => ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2) μ :=
    ((h.memLp n).const_inner _).integrable_sq
  have hgm := hF.stronglyMeasurable_norm_sub n
  have i3 : Integrable (fun ω => ‖F n ω - Φ‖ * ‖V n ω‖ ^ 2) μ :=
    hVi.bdd_mul (hgm.mono (𝒢.le n)).aestronglyMeasurable (c := 1) (.of_forall fun ω => by
      rw [norm_norm]
      exact hF.close n ω)
  refine (integral_abs_condExp_le _).trans ?_
  calc ∫ ω, |⟪u, F n ω (V n ω)⟫ ^ 2 - ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2| ∂μ
      ≤ ∫ ω, ‖u‖ ^ 2 * (2 * ‖Φ‖ + 1) * (‖F n ω - Φ‖ * ‖V n ω‖ ^ 2) ∂μ :=
        integral_mono (i1.sub i2).abs (i3.const_mul _) fun ω =>
          abs_inner_sq_sub_le (hF.close n ω) u _
    _ = ‖u‖ ^ 2 * (2 * ‖Φ‖ + 1) * ∫ ω, ‖F n ω - Φ‖ * ‖V n ω‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mul_le_of_condExp_le (𝒢.le n) hgm
        (fun ω => norm_nonneg _) (hF.close n) hVi hK) (by positivity)

theorem tendsto_variance [CompleteSpace H] (hF : Multiplier μ 𝒢 F Φ)
    (h : Innovations μ 𝒢 γ V Q₀) (u : H) :
    Tendsto (fun n => ∫ ω, |(μ[fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 | 𝒢 n]) ω -
      ⟪u, (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) u⟫| ∂μ) atTop (𝓝 0) := by
  obtain ⟨K, -, hK, -⟩ := h.exists_moment_bound
  have h1 : Tendsto (fun n => ‖u‖ ^ 2 * (2 * ‖Φ‖ + 1) * (K * ∫ ω, ‖F n ω - Φ‖ ∂μ) +
      ∫ ω, |(μ[fun ω => ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2 | 𝒢 n]) ω -
        ⟪ContinuousLinearMap.adjoint Φ u, Q₀ (ContinuousLinearMap.adjoint Φ u)⟫| ∂μ) atTop
      (𝓝 0) := by
    simpa using ((hF.tendsto_integral_norm_sub.const_mul K).const_mul
      (‖u‖ ^ 2 * (2 * ‖Φ‖ + 1))).add (h.variance (ContinuousLinearMap.adjoint Φ u))
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) h1
  have i1 : Integrable (fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2) μ :=
    ((hF.memLp_apply h n).const_inner u).integrable_sq
  have i2 : Integrable (fun ω => ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2) μ :=
    ((h.memLp n).const_inner _).integrable_sq
  have e5 : ⟪u, (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) u⟫ =
      ⟪ContinuousLinearMap.adjoint Φ u, Q₀ (ContinuousLinearMap.adjoint Φ u)⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  have h4 : ∀ᵐ ω ∂μ, |(μ[fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 | 𝒢 n]) ω -
      ⟪u, (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) u⟫| ≤
      |(μ[fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 -
        ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2 | 𝒢 n]) ω| +
        |(μ[fun ω => ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2 | 𝒢 n]) ω -
          ⟪ContinuousLinearMap.adjoint Φ u, Q₀ (ContinuousLinearMap.adjoint Φ u)⟫| := by
    filter_upwards [condExp_sub i1 i2 (𝒢 n)] with ω hω
    have h5 : (μ[fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 -
        ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2 | 𝒢 n]) ω =
        (μ[fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 | 𝒢 n]) ω -
          (μ[fun ω => ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2 | 𝒢 n]) ω := hω
    rw [h5, e5]
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    ring
  have i4 := (integrable_condExp (μ := μ) (m := 𝒢 n) (f := fun ω => ⟪u, F n ω (V n ω)⟫ ^ 2 -
    ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2)).abs
  have i5 := ((integrable_condExp (μ := μ) (m := 𝒢 n)
    (f := fun ω => ⟪ContinuousLinearMap.adjoint Φ u, V n ω⟫ ^ 2)).sub (integrable_const
      ⟪ContinuousLinearMap.adjoint Φ u, Q₀ (ContinuousLinearMap.adjoint Φ u)⟫)).abs
  refine (integral_mono_ae (integrable_condExp.sub (integrable_const _)).abs
    (i4.add i5) h4).trans ?_
  rw [integral_add' i4 i5]
  exact add_le_add (hF.integral_abs_condExp_sub_le h (hK n) u) le_rfl

omit [IsProbabilityMeasure μ] in
theorem negligibleForcing_lindeberg (hF : Multiplier μ 𝒢 F Φ) (h : Innovations μ 𝒢 γ V Q₀)
    (hγ : ∀ n, 0 ≤ γ n) {r : ℝ} (hr : 0 < r) : NegligibleForcing γ fun n =>
      ∫ ω in {ω | r ≤ γ n * ‖F n ω (V n ω)‖ ^ 2}, ‖F n ω (V n ω)‖ ^ 2 ∂μ := by
  set L : ℝ := ‖Φ‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ((h.lindeberg (r / L ^ 2) (by positivity)).const_mul (L ^ 2)).mono
    (fun n => integral_nonneg fun ω => sq_nonneg _) fun n => ?_
  have i1 : Integrable (fun ω => L ^ 2 * ‖V n ω‖ ^ 2) μ :=
    (h.memLp n).norm.integrable_sq.const_mul _
  have hsub : {ω | r ≤ γ n * ‖F n ω (V n ω)‖ ^ 2} ⊆ {ω | r / L ^ 2 ≤ γ n * ‖V n ω‖ ^ 2} := by
    intro ω hω
    change r / L ^ 2 ≤ γ n * ‖V n ω‖ ^ 2
    rw [div_le_iff₀ (by positivity)]
    calc r ≤ γ n * ‖F n ω (V n ω)‖ ^ 2 := hω
      _ ≤ γ n * (L ^ 2 * ‖V n ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hF.norm_apply_sq_le n ω _) (hγ n)
      _ = γ n * ‖V n ω‖ ^ 2 * L ^ 2 := by ring
  calc ∫ ω in {ω | r ≤ γ n * ‖F n ω (V n ω)‖ ^ 2}, ‖F n ω (V n ω)‖ ^ 2 ∂μ
      ≤ ∫ ω in {ω | r ≤ γ n * ‖F n ω (V n ω)‖ ^ 2}, L ^ 2 * ‖V n ω‖ ^ 2 ∂μ :=
        integral_mono (hF.memLp_apply h n).norm.integrable_sq.integrableOn i1.integrableOn
          fun ω => hF.norm_apply_sq_le n ω _
    _ ≤ ∫ ω in {ω | r / L ^ 2 ≤ γ n * ‖V n ω‖ ^ 2}, L ^ 2 * ‖V n ω‖ ^ 2 ∂μ :=
        setIntegral_mono_set i1.integrableOn (.of_forall fun ω => by positivity)
          (.of_forall hsub)
    _ = _ := integral_const_mul _ _

end Multiplier



theorem Innovations.multiply [IsProbabilityMeasure μ] [CompleteSpace H] {𝒢 : Filtration ℕ m₀}
    {γ : ℕ → ℝ} {V : ℕ → Ω → H} {Q₀ Φ : H →L[ℝ] H} {F : ℕ → Ω → H →L[ℝ] H}
    (h : Innovations μ 𝒢 γ V Q₀) (hF : Multiplier μ 𝒢 F Φ) (hγ : ∀ n, 0 ≤ γ n) :
    Innovations μ 𝒢 γ (fun n ω => F n ω (V n ω))
      (Φ ∘L Q₀ ∘L ContinuousLinearMap.adjoint Φ) := by
  obtain ⟨K, hK⟩ := h.moment_le
  exact
    { measurable := fun n => hF.stronglyMeasurable_apply n (h.measurable n)
      memLp := hF.memLp_apply h
      centred := hF.condExp_apply_eq_zero h
      moment_le := ⟨(‖Φ‖ + 1) ^ 2 * K, fun n => hF.condExp_norm_sq_le h (hK n)⟩
      variance := hF.tendsto_variance h
      lindeberg := fun _ hr => hF.negligibleForcing_lindeberg h hγ hr }

end CovarianceLoss.FabianLimit
