import CovarianceLoss.DirectPosterior.IdenticallyDistributed
import CovarianceLoss.StationaryPrediction.Criterion
















namespace CovarianceLoss.StationaryPrediction

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.FixedKernel
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure (ℕ → E)}

section Events

variable [IsProbabilityMeasure P]



theorem isCid_iff_measure_inter : IsCid P ↔ ∀ n, ∀ B : Set (ℕ → E),
    MeasurableSet[prefixFiltration E n] B → ∀ A : Set E, MeasurableSet A →
      P (B ∩ {ω | ω (n + 1) ∈ A}) = P (B ∩ {ω | ω n ∈ A}) := by
  have hpre (n : ℕ) := measurable_samplePrefix (E := E) n
  rw [isCid_iff_adjacent]
  refine forall_congr' fun n => ⟨fun h B hB A hA => ?_, fun h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := hB
    have h1 := congrArg (fun m : Measure ((Fin n → E) × E) => m (S ×ˢ A)) h
    rwa [Measure.map_apply ((hpre n).prodMk (measurable_pi_apply _)) (hS.prod hA),
      Measure.map_apply ((hpre n).prodMk (measurable_pi_apply _)) (hS.prod hA)] at h1
  · refine Measure.ext_prod fun {S A} hS hA => ?_
    rw [Measure.map_apply ((hpre n).prodMk (measurable_pi_apply _)) (hS.prod hA),
      Measure.map_apply ((hpre n).prodMk (measurable_pi_apply _)) (hS.prod hA)]
    exact h _ ⟨S, hS, rfl⟩ A hA

 
theorem measure_inter_eq_of_isCid (h : IsCid P) {n k : ℕ} (hk : n ≤ k) {B : Set (ℕ → E)}
    (hB : MeasurableSet[prefixFiltration E n] B) {A : Set E} (hA : MeasurableSet A) :
    P (B ∩ {ω | ω k ∈ A}) = P (B ∩ {ω | ω n ∈ A}) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [isCid_iff_measure_inter.1 h k B ((prefixFiltration E).mono hk _ hB) A hA, ih]

end Events

section Martingale

variable {Q : ∀ n, Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)]

 
noncomputable def forecast (Q : ∀ n, Kernel (Fin n → E) E) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∫ y, f y ∂Q n (samplePrefix n ω)

variable {f : E → ℝ} {C : ℝ}

omit [∀ n, IsMarkovKernel (Q n)] in
theorem stronglyMeasurable_forecast [∀ n, IsSFiniteKernel (Q n)] (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable[prefixFiltration E n] (forecast Q f n) :=
  (hf.stronglyMeasurable.integral_kernel (κ := Q n)).comp_measurable
    (comap_measurable (samplePrefix n))

theorem abs_forecast_le (hC : ∀ y, |f y| ≤ C) (n : ℕ) (ω : ℕ → E) : |forecast Q f n ω| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := Q n (samplePrefix n ω)) (f := f)
    (ae_of_all _ hC)
  rwa [probReal_univ, mul_one] at h1

variable [IsProbabilityMeasure P]

theorem integrable_forecast (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) (n : ℕ) :
    Integrable (forecast Q f n) P :=
  .of_bound ((stronglyMeasurable_forecast hf n).mono
    ((prefixFiltration E).le n)).aestronglyMeasurable C
      (ae_of_all _ fun ω => abs_forecast_le hC n ω)

omit [∀ n, IsMarkovKernel (Q n)] in
theorem integrable_draw (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) (n : ℕ) :
    Integrable (fun ω : ℕ → E => f (ω n)) P :=
  .of_bound (hf.comp (measurable_pi_apply n)).aestronglyMeasurable C (ae_of_all _ fun ω => hC (ω n))

variable [StandardBorelSpace E] [Nonempty E]

 
theorem condExp_draw (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {n k : ℕ}
    (h : HasCondDistrib (fun ω => ω k) (samplePrefix n) (Q n) P) :
    P[fun ω => f (ω k) | prefixFiltration E n] =ᵐ[P] forecast Q f n :=
  DirectPosterior.condExp_of_condDistrib (measurable_samplePrefix n) (measurable_pi_apply k) h
    (g := fun p => f p.2) (hf.comp measurable_snd).stronglyMeasurable (integrable_draw hf hC k)




theorem isCid_iff_martingale (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) :
    IsCid P ↔ ∀ f : E → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
      Martingale (forecast Q f) (prefixFiltration E) P := by
  constructor
  · rintro hc f hf ⟨C, hC⟩
    refine martingale_nat (fun n => stronglyMeasurable_forecast hf n)
      (integrable_forecast hf hC) fun n => ?_
    have h1 : HasCondDistrib (fun ω => ω (n + 1)) (samplePrefix n) (Q n) P := by
      refine ⟨((measurable_samplePrefix n).prodMk (measurable_pi_apply (n + 1))).aemeasurable, ?_⟩
      rw [hc n (n + 1) n.le_succ]
      exact (h n).map_eq
    calc forecast Q f n =ᵐ[P] P[fun ω => f (ω (n + 1)) | prefixFiltration E n] :=
          (condExp_draw hf hC h1).symm
      _ =ᵐ[P] P[P[fun ω => f (ω (n + 1)) | prefixFiltration E (n + 1)] | prefixFiltration E n] :=
          (condExp_condExp_of_le ((prefixFiltration E).mono n.le_succ)
            ((prefixFiltration E).le _)).symm
      _ =ᵐ[P] P[forecast Q f (n + 1) | prefixFiltration E n] :=
          condExp_congr_ae (condExp_draw hf hC (h (n + 1)))
  · intro hM
    refine isCid_iff_measure_inter.2 fun n B hB A hA => ?_
    have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
    have hC (y : E) : |A.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
      by_cases hy : y ∈ A <;> simp [hy]
    have hm := hM _ hf ⟨1, hC⟩
    have h1 (k : ℕ) (hB : MeasurableSet[prefixFiltration E k] B) :
        ∫ ω in B, forecast Q (A.indicator fun _ => (1 : ℝ)) k ω ∂P =
          P.real (B ∩ {ω | ω k ∈ A}) := by
      have hB0 := (prefixFiltration E).le k _ hB
      have hAk : MeasurableSet {ω : ℕ → E | ω k ∈ A} := measurable_pi_apply k hA
      rw [← setIntegral_congr_ae hB0 ((condExp_draw hf hC (h k)).mono fun ω hω _ => hω),
        setIntegral_condExp ((prefixFiltration E).le k) (integrable_draw hf hC k) hB]
      have h2 : (fun ω : ℕ → E => A.indicator (fun _ => (1 : ℝ)) (ω k)) =
          {ω | ω k ∈ A}.indicator fun _ => 1 := rfl
      rw [h2, integral_indicator_const _ hAk, smul_eq_mul, mul_one, measureReal_restrict_apply hAk,
        Set.inter_comm]
    have h2 := hm.setIntegral_eq n.le_succ hB
    rw [h1 n hB, h1 (n + 1) ((prefixFiltration E).mono n.le_succ _ hB)] at h2
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h2).symm

end Martingale

section Stopping

variable [IsProbabilityMeasure P]

 
theorem measure_stopped_le (h : IsCid P) {τ : (ℕ → E) → ℕ}
    (hτ : ∀ n, MeasurableSet[prefixFiltration E n] {ω | τ ω = n}) {A : Set E}
    (hA : MeasurableSet A) (k : ℕ) :
    P ({ω | τ ω ≤ k} ∩ {ω | ω (τ ω) ∈ A}) = P ({ω | τ ω ≤ k} ∩ {ω | ω k ∈ A}) := by
  have h1 (g : ℕ → ℕ) : {ω : ℕ → E | τ ω ≤ k} ∩ {ω | ω (g (τ ω)) ∈ A} =
      ⋃ n ∈ Finset.range (k + 1), {ω | τ ω = n} ∩ {ω | ω (g n) ∈ A} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨τ ω, Nat.lt_succ_of_le h2, rfl, h3⟩
    · rintro ⟨n, h2, rfl, h3⟩
      exact ⟨Nat.le_of_lt_succ h2, h3⟩
  have h2 (g : ℕ → ℕ) : P ({ω | τ ω ≤ k} ∩ {ω | ω (g (τ ω)) ∈ A}) =
      ∑ n ∈ Finset.range (k + 1), P ({ω | τ ω = n} ∩ {ω | ω (g n) ∈ A}) := by
    rw [h1 g]
    refine measure_biUnion_finset (fun i _ j _ hij => ?_) fun n _ => ?_
    · exact Set.disjoint_left.2 fun ω h3 h4 => hij (h3.1.symm.trans h4.1)
    · exact ((prefixFiltration E).le n _ (hτ n)).inter (measurable_pi_apply (g n) hA)
  refine (h2 fun n => n).trans (Eq.trans ?_ (h2 fun _ => k).symm)
  refine Finset.sum_congr rfl fun n hn => ?_
  exact (measure_inter_eq_of_isCid h (Nat.le_of_lt_succ (Finset.mem_range.1 hn)) (hτ n) hA).symm




theorem isCid_iff_stopping : IsCid P ↔ ∀ τ : (ℕ → E) → ℕ,
    IsStoppingTime (prefixFiltration E) (fun ω => (τ ω : WithTop ℕ)) →
      P.map (fun ω => ω (τ ω)) = P.map fun ω => ω 0 := by
  have heval (τ : (ℕ → E) → ℕ) (hτ : Measurable τ) : Measurable fun ω : ℕ → E => ω (τ ω) := by
    have h1 : Measurable fun p : (ℕ → E) × ℕ => p.1 p.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    exact h1.comp (measurable_id.prodMk hτ)
  constructor
  · intro h τ hs
    have hτ (n : ℕ) : MeasurableSet[prefixFiltration E n] {ω | τ ω = n} := by
      have h1 : {ω | τ ω = n} = {ω | ((τ ω : ℕ) : WithTop ℕ) = n} := by
        ext ω
        exact ⟨fun h2 => congrArg _ h2, fun h2 => by exact_mod_cast h2⟩
      rw [h1]
      exact hs.measurableSet_eq n
    have hτm : Measurable τ := measurable_to_countable' fun n => (prefixFiltration E).le n _ (hτ n)
    ext A hA
    rw [Measure.map_apply (heval τ hτm) hA, Measure.map_apply (measurable_pi_apply 0) hA]
    have h0 (k : ℕ) : P {ω | ω k ∈ A} = P {ω | ω 0 ∈ A} := by
      have h1 := measure_inter_eq_of_isCid h (Nat.zero_le k) (B := Set.univ) MeasurableSet.univ hA
      rwa [Set.univ_inter, Set.univ_inter] at h1
    have hlim : Tendsto (fun k => P {ω | k < τ ω}) atTop (𝓝 0) := by
      have h1 : ⋂ k, {ω : ℕ → E | k < τ ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω =>
          absurd (Set.mem_iInter.1 hω (τ ω)) (lt_irrefl (τ ω))
      rw [← measure_empty (μ := P), ← h1]
      refine tendsto_measure_iInter_atTop (fun k => ?_) (fun i j hij ω hω => ?_)
        ⟨0, measure_ne_top _ _⟩
      · exact (hτm (measurableSet_Ioi (a := k))).nullMeasurableSet
      · exact lt_of_le_of_lt hij hω
    have hsplit (k : ℕ) (T : Set (ℕ → E)) : P T ≤ P ({ω | τ ω ≤ k} ∩ T) + P {ω | k < τ ω} := by
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      rcases le_or_gt (τ ω) k with h1 | h1
      · exact Or.inl ⟨h1, hω⟩
      · exact Or.inr h1
    refine le_antisymm ?_ ?_
    · have h1 (k : ℕ) : P ((fun ω => ω (τ ω)) ⁻¹' A) ≤ P {ω | ω 0 ∈ A} + P {ω | k < τ ω} := by
        refine (hsplit k _).trans (add_le_add ?_ le_rfl)
        exact ((measure_stopped_le h hτ hA k).le.trans (measure_mono Set.inter_subset_right)).trans
          (h0 k).le
      have h2 := hlim.const_add (P {ω | ω 0 ∈ A})
      rw [add_zero] at h2
      exact ge_of_tendsto' h2 h1
    · have h1 (k : ℕ) : P {ω | ω 0 ∈ A} ≤ P ((fun ω => ω (τ ω)) ⁻¹' A) + P {ω | k < τ ω} := by
        refine (h0 k).symm.le.trans ((hsplit k _).trans (add_le_add ?_ le_rfl))
        exact (measure_stopped_le h hτ hA k).symm.le.trans (measure_mono Set.inter_subset_right)
      have h2 := hlim.const_add (P ((fun ω => ω (τ ω)) ⁻¹' A))
      rw [add_zero] at h2
      exact ge_of_tendsto' h2 h1
  · intro h
    refine isCid_iff_measure_inter.2 fun n B hB A hA => ?_
    classical
    have hB0 : MeasurableSet B := (prefixFiltration E).le n _ hB
    have hconst (k : ℕ) : P {ω | ω k ∈ A} = P {ω | ω 0 ∈ A} := by
      have h1 := congrArg (fun m : Measure E => m A) (h (fun _ => k) (isStoppingTime_const _ _))
      rwa [Measure.map_apply (measurable_pi_apply k) hA,
        Measure.map_apply (measurable_pi_apply 0) hA] at h1
    set τ : (ℕ → E) → ℕ := fun ω => if ω ∈ B then n else n + 1 with hτ
    have hτm : Measurable τ := Measurable.ite hB0 measurable_const measurable_const
    have hs : IsStoppingTime (prefixFiltration E) (fun ω => (τ ω : WithTop ℕ)) := by
      intro i
      have h1 : {ω | ((τ ω : ℕ) : WithTop ℕ) ≤ i} = {ω | τ ω ≤ i} := by
        ext ω
        simp
      change MeasurableSet[prefixFiltration E i] {ω | ((τ ω : ℕ) : WithTop ℕ) ≤ i}
      rw [h1]
      rcases lt_trichotomy i n with hi | rfl | hi
      · have h2 : {ω | τ ω ≤ i} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun ω (hω : τ ω ≤ i) => ?_
          simp only [hτ] at hω
          split_ifs at hω <;> omega
        rw [h2]
        exact @MeasurableSet.empty _ (prefixFiltration E i)
      · have h2 : {ω | τ ω ≤ i} = B := by
          ext ω
          simp only [hτ, Set.mem_ofPred_eq]
          split_ifs with h3 <;> simp [h3]
        rwa [h2]
      · have h2 : {ω | τ ω ≤ i} = Set.univ := by
          refine Set.eq_univ_of_forall fun ω => ?_
          simp only [hτ, Set.mem_ofPred_eq]
          split_ifs <;> omega
        rw [h2]
        exact @MeasurableSet.univ _ (prefixFiltration E i)
    have h1 := congrArg (fun m : Measure E => m A) (h τ hs)
    rw [Measure.map_apply (heval τ hτm) hA, Measure.map_apply (measurable_pi_apply 0) hA] at h1
    have hAk (k : ℕ) : MeasurableSet {ω : ℕ → E | ω k ∈ A} := measurable_pi_apply k hA
    have h2 : P ((fun ω => ω (τ ω)) ⁻¹' A) =
        P (B ∩ {ω | ω n ∈ A}) + P (Bᶜ ∩ {ω | ω (n + 1) ∈ A}) := by
      rw [← measure_inter_add_sdiff _ hB0]
      congr 2
      · ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, hτ, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h3, h4⟩
          rw [ite_eq_left h4] at h3
          exact ⟨h4, h3⟩
        · rintro ⟨h4, h3⟩
          rw [ite_eq_left h4]
          exact ⟨h3, h4⟩
      · ext ω
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, hτ, Set.mem_ofPred_eq,
          Set.mem_compl_iff]
        constructor
        · rintro ⟨h3, h4⟩
          rw [ite_eq_right h4] at h3
          exact ⟨h4, h3⟩
        · rintro ⟨h4, h3⟩
          rw [ite_eq_right h4]
          exact ⟨h3, h4⟩
    have h3 : P {ω | ω (n + 1) ∈ A} =
        P (B ∩ {ω | ω (n + 1) ∈ A}) + P (Bᶜ ∩ {ω | ω (n + 1) ∈ A}) := by
      rw [← measure_inter_add_sdiff {ω | ω (n + 1) ∈ A} hB0, Set.inter_comm, Set.sdiff_eq,
        Set.inter_comm _ Bᶜ]
    have h4 : P (B ∩ {ω | ω (n + 1) ∈ A}) + P (Bᶜ ∩ {ω | ω (n + 1) ∈ A}) =
        P (B ∩ {ω | ω n ∈ A}) + P (Bᶜ ∩ {ω | ω (n + 1) ∈ A}) :=
      h3.symm.trans ((hconst (n + 1)).trans (h1.symm.trans h2))
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 h4




theorem isCid_tfae [StandardBorelSpace E] [Nonempty E] {Q : ∀ n, Kernel (Fin n → E) E}
    [∀ n, IsMarkovKernel (Q n)]
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) :
    List.TFAE [IsCid P,
      ∀ n, ∀ᵐ x ∂P.map (samplePrefix n), IsStationaryAt Q n x,
      ∀ f : E → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
        Martingale (forecast Q f) (prefixFiltration E) P,
      ∀ τ : (ℕ → E) → ℕ, IsStoppingTime (prefixFiltration E) (fun ω => (τ ω : WithTop ℕ)) →
        P.map (fun ω => ω (τ ω)) = P.map fun ω => ω 0] := by
  tfae_have 1 ↔ 2 := isCid_iff_adjacent.trans
    (forall_congr' fun n => adjacent_iff_stationary h n)
  tfae_have 1 ↔ 3 := isCid_iff_martingale h
  tfae_have 1 ↔ 4 := isCid_iff_stopping
  tfae_finish



theorem martingale_workingLaw [StandardBorelSpace E] [Nonempty E] {a : ℝ} (ha : 0 ≤ a)
    (R : HarmonicRule E a) {f : E → ℝ} (hf : Measurable f) (hC : ∃ C, ∀ y, |f y| ≤ C) :
    Martingale (forecast R.opinion f) (prefixFiltration E) R.workingLaw :=
  (isCid_iff_martingale R.workingLaw_predicts).1 (isCid_workingLaw ha R) f hf hC

end Stopping

end CovarianceLoss.StationaryPrediction
