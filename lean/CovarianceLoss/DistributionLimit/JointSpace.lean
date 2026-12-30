import CovarianceLoss.DistributionLimit.LevelCoupling
import CovarianceLoss.DistributionLimit.PosteriorPath
import CovarianceLoss.FixedKernel.DrawRows





















namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule CovarianceLoss.SpectralCollapse
open scoped ENNReal Topology unitInterval

universe u v

attribute [local instance] probabilityMeasure_standardBorel JointPath.law_nonempty

section Extension

variable {Ω Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₂] {P : Measure Ω} {R : Measure Ω₂}
  {β : I → Ω → ℝ}

 
theorem isBridge_comp_measurePreserving (hβ : IsBridge β P) {g : Ω₂ → Ω}
    (hg : MeasurePreserving g R P) : IsBridge (fun t z => β t (g z)) R where
  isGaussianProcess := ⟨fun J => by
    have h1 := hβ.isGaussianProcess.hasGaussianLaw J
    have h2 := h1.isGaussian_map
    have hm : AEMeasurable (fun ω => J.restrict (β · ω)) (R.map g) := by
      rw [hg.map_eq]
      exact h1.aemeasurable
    rw [← hg.map_eq, AEMeasurable.map_map_of_aemeasurable hm hg.measurable.aemeasurable] at h2
    exact h2.hasGaussianLaw (hm.comp_aemeasurable hg.measurable.aemeasurable)⟩
  measurable t := (hβ.measurable t).comp hg.measurable
  continuous z := hβ.continuous (g z)
  integral_eq_zero t := by
    rw [← hβ.integral_eq_zero t, ← hg.map_eq]
    exact (integral_map hg.measurable.aemeasurable
      (hβ.measurable t).aestronglyMeasurable).symm
  covariance_eq s t := by
    rw [← hβ.covariance_eq s t, ← hg.map_eq]
    exact (covariance_map (hβ.measurable s).aestronglyMeasurable
      (hβ.measurable t).aestronglyMeasurable hg.measurable.aemeasurable).symm

end Extension

section Joint





theorem exists_joint_coupling {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] (μ : Measure A) [IsProbabilityMeasure μ]
    (π : ℕ → Measure (A × B)) [∀ n, IsProbabilityMeasure (π n)] (h : ∀ n, (π n).fst = μ) :
    ∃ R : Measure (A × (ℕ → B)), IsProbabilityMeasure R ∧ R.fst = μ ∧
      ∀ n, R.map (fun z => (z.1, z.2 n)) = π n := by
  let κ : Kernel (ℕ × A) B := ⟨fun p => (π p.1).condKernel p.2,
    measurable_from_prod_countable_right fun n => (π n).condKernel.measurable⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun p => show IsProbabilityMeasure ((π p.1).condKernel p.2) from inferInstance⟩
  have hz : Measurable fun (a : A) (j : ℕ) => (j, a) :=
    Measurable.of_eval fun j => measurable_const.prodMk measurable_id
  let ρ : Kernel A (ℕ → B) := (FixedKernel.drawRows κ).comap (fun a j => (j, a)) hz
  refine ⟨μ ⊗ₘ ρ, inferInstance, Measure.fst_compProd _ _, fun n => ?_⟩
  have h1 : μ ⊗ₘ (π n).condKernel = π n := by
    rw [← h n]
    exact (π n).disintegrate _
  have h2 : ρ.map (fun y => y n) = (π n).condKernel := by
    ext a : 1
    rw [Kernel.map_apply _ (measurable_pi_apply n), Kernel.comap_apply, FixedKernel.drawRows_apply]
    exact Measure.infinitePi_map_eval _ n
  rw [← h1, ← h2, Measure.compProd_map (measurable_pi_apply n)]
  rfl



theorem exists_tendsto_zero_of_eventually {p : ℝ → ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, p ε n) (h0 : ∀ n, ∃ ε : ℝ, 0 < ε ∧ p ε n) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, 0 < e n ∧ p (e n) n := by
  have hbdd (n : ℕ) : BddBelow {ε : ℝ | 0 < ε ∧ p ε n} := ⟨0, fun ε hε => hε.1.le⟩
  choose e he helt using fun n : ℕ => exists_lt_of_csInf_lt
    (show {ε : ℝ | 0 < ε ∧ p ε n}.Nonempty from h0 n)
    (lt_add_of_pos_right (sInf {ε : ℝ | 0 < ε ∧ p ε n}) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  refine ⟨e, Metric.tendsto_nhds.2 fun ε hε => ?_, he⟩
  filter_upwards [h (ε / 2) (half_pos hε), (tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ)).eventually_lt_const (half_pos hε)] with n h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_pos (he n).1]
  have h3 : sInf {ε : ℝ | 0 < ε ∧ p ε n} ≤ ε / 2 := csInf_le (hbdd n) ⟨half_pos hε, h1⟩
  linarith [helt n]

end Joint

section Deterministic

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} {β : I → Ω → ℝ} {E : Type u}
  [MeasurableSpace E] [StandardBorelSpace E] {f : E → ℝ}




theorem eventually_path_coupling (hβ : IsBridge β μ) (hf : Measurable f) {F : ℝ → I}
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |(q n).real {x | f x ≤ t} - F t| ≤ ε)
    {s r : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hr0 : ∀ n, 0 ≤ r n) (hrs : ∀ n, r n ≤ s n)
    (hr : Tendsto (fun n => r n / s n) atTop (𝓝 1)) {c : ℕ → ℝ → ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      √(r n) * |(q n).real {x | f x ≤ t} - c n t| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ hn : 0 < s n, ∃ π : Measure (Ω × ProbabilityMeasure E),
      IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = stickLaw (s n) hn (q n) ∧
        π {z | ∃ t, ε < |√(r n) * ((z.2 : Measure E).real {x | f x ≤ t} - c n t) -
          β (F t) z.1|} ≤ ENNReal.ofReal ε := by
  obtain ⟨s₀, δ, hs₀, hδ, h⟩ := exists_level_coupling_of_close.{u, v} hβ hε
  have h1 : Tendsto (fun n => √(r n / s n)) atTop (𝓝 1) := by
    have h2 := (Real.continuous_sqrt.tendsto 1).comp hr
    rwa [Real.sqrt_one] at h2
  filter_upwards [hs.eventually_ge_atTop s₀, hq δ hδ, hc δ hδ,
    h1.eventually_const_le (by linarith : 1 - δ < 1)] with n h2 h3 h4 h5 hn
  obtain ⟨π, hπ, h6, h7, h8⟩ := h (s n) hn h2 (q n) f hf
  refine ⟨π, hπ, h6, h7, ?_⟩
  have h9 := h8 F h3 _ (Real.sqrt_nonneg (r n / s n))
    (Real.sqrt_le_one.2 ((div_le_one hn).2 (hrs n))) h5
    (fun t => √(r n) * ((q n).real {x | f x ≤ t} - c n t)) (fun t => by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact h4 t)
  simp only [sqrt_div_mul_levelPath hn (hr0 n)] at h9
  exact h9





theorem exists_joint_path_coupling (hβ : IsBridge β μ) (hf : Measurable f) {F : ℝ → I}
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |(q n).real {x | f x ≤ t} - F t| ≤ ε)
    {s r : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop atTop) (hr0 : ∀ n, 0 ≤ r n)
    (hrs : ∀ n, r n ≤ s n) (hr : Tendsto (fun n => r n / s n) atTop (𝓝 1)) {c : ℕ → ℝ → ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      √(r n) * |(q n).real {x | f x ≤ t} - c n t| ≤ ε) :
    ∃ R : Measure (Ω × (ℕ → ProbabilityMeasure E)), IsBridge (fun t z => β t z.1) R ∧
      (∀ n, R.map (fun z => z.2 n) = stickLaw (s n) (hs0 n) (q n)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => R {z | ∃ t, ε <
        |√(r n) * ((z.2 n : Measure E).real {x | f x ≤ t} - c n t) - β (F t) z.1|}) atTop
          (𝓝 0) := by
  have := hβ.isProbabilityMeasure
  have : Nonempty E := nonempty_of_isProbabilityMeasure (q 0)
  let bad : ℝ → ℕ → Set (Ω × ProbabilityMeasure E) := fun ε n =>
    {z | ∃ t, ε < |√(r n) * ((z.2 : Measure E).real {x | f x ≤ t} - c n t) - β (F t) z.1|}
  obtain ⟨e, he, h1⟩ := exists_tendsto_zero_of_eventually
    (p := fun ε n => ∃ π : Measure (Ω × ProbabilityMeasure E), IsProbabilityMeasure π ∧
      π.fst = μ ∧ π.snd = stickLaw (s n) (hs0 n) (q n) ∧ π (bad ε n) ≤ ENNReal.ofReal ε)
    (fun ε hε => (eventually_path_coupling hβ hf hq hs hr0 hrs hr hc hε).mono fun n hn =>
      hn (hs0 n))
    (fun n => ⟨1, one_pos, μ.prod (stickLaw (s n) (hs0 n) (q n)), inferInstance,
      Measure.fst_prod, Measure.snd_prod, by
        rw [ENNReal.ofReal_one]
        exact prob_le_one⟩)
  choose π hπ hπ1 hπ2 hπ3 using fun n => (h1 n).2
  obtain ⟨R, hR, hR1, hR2⟩ := exists_joint_coupling μ π hπ1
  have hpair (n : ℕ) : Measurable fun z : Ω × (ℕ → ProbabilityMeasure E) => (z.1, z.2 n) :=
    measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine ⟨R, isBridge_comp_measurePreserving hβ ⟨measurable_fst, hR1⟩, fun n => ?_, fun ε hε => ?_⟩
  · rw [← hπ2 n, ← hR2 n, Measure.snd, Measure.map_map measurable_snd (hpair n)]
    rfl
  · have h2 : Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [he.eventually_le_const hε] with n hn
    calc R {z | ∃ t, ε < |√(r n) * ((z.2 n : Measure E).real {x | f x ≤ t} - c n t) - β (F t) z.1|}
        ≤ R ((fun z => (z.1, z.2 n)) ⁻¹' bad (e n) n) :=
          measure_mono fun z ⟨t, ht⟩ => ⟨t, hn.trans_lt ht⟩
      _ ≤ (R.map fun z => (z.1, z.2 n)) (bad (e n) n) :=
          Measure.le_map_apply (hpair n).aemeasurable _
      _ = π n (bad (e n) n) := by rw [hR2 n]
      _ ≤ ENNReal.ofReal (e n) := hπ3 n

end Deterministic

section Sampling

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {f : E → ℝ} (P : Measure E)
  [IsProbabilityMeasure P]










theorem ae_exists_posterior_space {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
    (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
      (R : Measure Ω) (β : I → Ω → ℝ) (M : ℕ → Ω → ProbabilityMeasure E),
        IsBridge β R ∧ (∀ n, Measurable (M n)) ∧
        (∀ n : ℕ, R.map (M n) = stickLaw (a + n) (by positivity)
          ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ => R {z | ∃ t, ε < |√n * ((M n z : Measure E).real {x | f x ≤ t} -
            (empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t}) -
              β (featureLevel P f t) z|}) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ => R {z | ∃ t, ε < |√n * ((M n z : Measure E).real {x | f x ≤ t} -
            ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)).real {x | f x ≤ t}) -
              β (featureLevel P f t) z|}) atTop (𝓝 0) := by
  obtain ⟨Ω, _, μ, β, hβ⟩ := exists_isBridge
  filter_upwards [ae_uniform_opinion P Q₀ ha hf] with ω hω
  have hshift : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t,
      √n * |((polyaRule Q₀ ha).opinion n (samplePrefix n ω)).real {x | f x ≤ t} -
        (empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t}| ≤ ε := fun ε hε => by
    filter_upwards [(tendsto_sqrt_mul_const_div a ha.le).eventually_le_const hε,
      eventually_gt_atTop 0] with n h1 hn t
    exact (mul_le_mul_of_nonneg_left (abs_real_opinion_sub_le Q₀ ha hn ω
      (measurableSet_le hf measurable_const)) (Real.sqrt_nonneg _)).trans h1
  obtain ⟨R, h1, h2, h3⟩ := exists_joint_path_coupling (s := fun n : ℕ => a + n)
    (r := fun n : ℕ => (n : ℝ)) hβ hf hω (fun n => by positivity)
    (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop) (fun n => Nat.cast_nonneg n)
    (fun n => by linarith) (tendsto_natCast_div_add a) hshift
  refine ⟨_, _, R, _, fun n z => z.2 n, h1, fun n => (measurable_pi_apply n).comp measurable_snd,
    h2, fun ε hε => ⟨h3 ε hε, ?_⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h3 (ε / 2) (half_pos hε))
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hshift (ε / 2) (half_pos hε)] with n hn
  refine measure_mono fun z ⟨t, ht⟩ => ⟨t, ?_⟩
  have h4 := hn t
  rw [← abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), ← abs_mul] at h4
  by_contra h5
  have h6 := not_lt.1 h5
  rw [abs_le] at h4 h6
  refine absurd ht (not_lt.2 (abs_le.2 ⟨?_, ?_⟩))
  · nlinarith
  · nlinarith





theorem ae_exists_bootstrap_space (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
      (R : Measure Ω) (β : I → Ω → ℝ) (M : ℕ → Ω → ProbabilityMeasure E),
        IsBridge β R ∧ (∀ n, Measurable (M n)) ∧
        (∀ n : ℕ, R.map (M n) = stickLaw ((n + 1 : ℕ) : ℝ) (Nat.cast_pos.2 n.succ_pos)
          (empiricalLaw (samplePrefix (n + 1) ω))) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => R {z | ∃ t, ε <
          |√((n + 1 : ℕ) : ℝ) * ((M n z : Measure E).real {x | f x ≤ t} -
            (empiricalLaw (samplePrefix (n + 1) ω)).real {x | f x ≤ t}) -
              β (featureLevel P f t) z|}) atTop (𝓝 0) := by
  obtain ⟨Ω, _, μ, β, hβ⟩ := exists_isBridge
  filter_upwards [ae_uniform_frequencies P hf] with ω hω
  obtain ⟨R, h1, h2, h3⟩ := exists_joint_path_coupling
    (q := fun n => empiricalLaw (samplePrefix (n + 1) ω)) (F := featureLevel P f)
    (s := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (r := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
    (c := fun n t => (empiricalLaw (samplePrefix (n + 1) ω)).real {x | f x ≤ t}) hβ hf
    (fun ε hε => (tendsto_add_atTop_nat 1).eventually (hω ε hε))
    (fun n => Nat.cast_pos.2 n.succ_pos)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (fun n => Nat.cast_nonneg _)
    (fun n => le_rfl) (tendsto_const_nhds.congr fun n => (div_self
      (Nat.cast_ne_zero.2 n.succ_ne_zero)).symm) (fun ε hε => Eventually.of_forall fun n t => by
      rw [sub_self, abs_zero, mul_zero]
      exact hε.le)
  exact ⟨_, _, R, _, fun n z => z.2 n, h1, fun n => (measurable_pi_apply n).comp measurable_snd,
    h2, h3⟩

end Sampling

end CovarianceLoss.DistributionLimit
