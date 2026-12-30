import CovarianceLoss.Intervention.OffDiagonal
import CovarianceLoss.Intervention.PolicyRule




















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Intervention
open scoped ENNReal




theorem exists_isClosed_not_measurableSet_image :
    ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F ∧ ¬MeasurableSet (Prod.fst '' F) := by
  obtain ⟨b, hbc, -, hb⟩ :=
    TopologicalSpace.exists_countable_basis ((ℕ → ℕ) × (ℕ → ℕ))
  obtain ⟨O, hO⟩ : ∃ O : ℕ → Set ((ℕ → ℕ) × (ℕ → ℕ)), insert ∅ b = range O :=
    (hbc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hopen (k : ℕ) : IsOpen (O k) := by
    rcases (hO ▸ mem_range_self k : O k ∈ insert ∅ b) with h | h
    · rw [h]
      exact isOpen_empty
    · exact hb.isOpen h
  have huniv (U : Set ((ℕ → ℕ) × (ℕ → ℕ))) (hU : IsOpen U) : ∃ c : ℕ → ℕ, U = ⋃ n, O (c n) := by
    have h1 : {k | O k ⊆ U}.Nonempty := by
      obtain ⟨k, hk⟩ : ∅ ∈ range O := hO ▸ mem_insert _ _
      exact ⟨k, by simp [hk]⟩
    obtain ⟨c, hc⟩ := (to_countable {k | O k ⊆ U}).exists_eq_range h1
    refine ⟨c, Subset.antisymm (fun z hz => ?_) (iUnion_subset fun n => ?_)⟩
    · obtain ⟨V, hV, hzV, hVU⟩ := hb.exists_subset_of_mem_open hz hU
      obtain ⟨k, hk⟩ : V ∈ range O := hO ▸ mem_insert_of_mem _ hV
      obtain ⟨n, hn⟩ : k ∈ range c := hc ▸ (show O k ⊆ U from hk ▸ hVU)
      exact mem_iUnion.2 ⟨n, by rw [hn, hk]; exact hzV⟩
    · exact (hc ▸ mem_range_self n : c n ∈ {k | O k ⊆ U})
  refine ⟨{p | ∀ n, p ∉ O (p.1 n)}, ?_, fun hD => ?_⟩
  · have h1 : {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ n, p ∉ O (p.1 n)} =
        (⋃ n, ⋃ k, {p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 n = k} ∩ O k)ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, not_exists, not_and]
      exact ⟨fun h n k hk => hk ▸ h n, fun h n => h n _ rfl⟩
    rw [h1, isClosed_compl_iff]
    refine isOpen_iUnion fun n => isOpen_iUnion fun k => IsOpen.inter ?_ (hopen k)
    have h2 : Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 n :=
      (continuous_apply n).comp continuous_fst
    exact (isOpen_discrete ({k} : Set ℕ)).preimage h2
  · obtain ⟨G, hG, h2⟩ : ∃ G : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed G ∧ ∀ z,
        z ∈ (Prod.fst '' {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ n, p ∉ O (p.1 n)})ᶜ ↔ ∃ y, (z, y) ∈ G := by
      have h3 := hD.compl.analyticSet
      rw [AnalyticSet] at h3
      rcases h3 with h3 | ⟨f, hf, h3⟩
      · exact ⟨∅, isClosed_empty, fun z => by rw [h3]; simp⟩
      · refine ⟨{p | f p.2 = p.1}, isClosed_eq (hf.comp continuous_snd) continuous_fst,
          fun z => ?_⟩
        rw [← h3]
        rfl
    obtain ⟨c, hc⟩ := huniv Gᶜ hG.isOpen_compl
    have h4 (y : ℕ → ℕ) : (c, y) ∈ G ↔ ∀ n, (c, y) ∉ O (c n) := by
      rw [← not_iff_not, ← mem_compl_iff, hc]
      simp
    have h5 : c ∈ Prod.fst '' {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ n, p ∉ O (p.1 n)} ↔
        ∃ y, (c, y) ∈ G := by
      constructor
      · rintro ⟨⟨z, y⟩, hp, rfl⟩
        exact ⟨y, (h4 y).2 hp⟩
      · rintro ⟨y, hy⟩
        exact ⟨(c, y), (h4 y).1 hy, rfl⟩
    exact iff_not_self (h5.trans (h2 c).symm)

universe u

variable {E : Type u} [MeasurableSpace E]

section Policy

open Classical in


noncomputable def nullMove {X : Type*} [MeasurableSpace X] (B : Set (X × E)) (e : E)
    (Q : Kernel X E) (p : X × E) : E :=
  if p ∈ B ∧ Q p.1 (Prod.mk p.1 ⁻¹' B) = 0 then e else p.2

theorem measurable_nullMove {X : Type*} [MeasurableSpace X] {B : Set (X × E)}
    (hB : MeasurableSet B) (e : E) (Q : Kernel X E) [IsMarkovKernel Q] :
    Measurable (nullMove B e Q) := by
  classical
  have h1 : MeasurableSet {p : X × E | Q p.1 (Prod.mk p.1 ⁻¹' B) = 0} :=
    ((Kernel.measurable_kernel_prodMk_left hB).comp measurable_fst) (measurableSet_singleton 0)
  have h2 : MeasurableSet {p : X × E | p ∈ B ∧ Q p.1 (Prod.mk p.1 ⁻¹' B) = 0} := by
    rw [ofPred_and]
    exact hB.inter h1
  exact Measurable.ite h2 measurable_const measurable_snd

theorem nullMove_ae_eq {X : Type*} [MeasurableSpace X] (B : Set (X × E)) (e : E)
    (Q : Kernel X E) (h : X) : (fun x => nullMove B e Q (h, x)) =ᵐ[Q h] id := by
  by_cases h0 : Q h (Prod.mk h ⁻¹' B) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    exact ite_eq_right fun h1 => hx h1.1
  · exact ae_of_all _ fun x => ite_eq_right fun h1 => h0 h1.2

theorem nullMove_of_notMem {X : Type*} [MeasurableSpace X] {B : Set (X × E)} (e : E)
    (Q : Kernel X E) {p : X × E} (hp : p ∉ B) : nullMove B e Q p = p.2 :=
  ite_eq_right fun h1 => hp h1.1



theorem nullMove_ne_iff {X : Type*} [MeasurableSpace X] {B : Set (X × E)} {e : E}
    {Q : Kernel X E} {h : X} (h0 : Q h (Prod.mk h ⁻¹' B) = 0) (he : (h, e) ∉ B) (x : E) :
    nullMove B e Q (h, x) ≠ x ↔ (h, x) ∈ B := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    exact h1 (nullMove_of_notMem e Q h2)
  · rw [nullMove, ite_eq_left ⟨h1, h0⟩]
    rintro rfl
    exact he h1

open Classical in



noncomputable def movePolicy (B : ∀ n, Set ((Fin n → E) × E)) (hB : ∀ n, MeasurableSet (B n))
    (e : E) : Policy E where
  kernel n Q := if hQ : IsMarkovKernel Q then
      Kernel.deterministic (nullMove (B n) e Q) (measurable_nullMove (hB n) e Q)
    else Kernel.deterministic Prod.snd measurable_snd
  markov n Q hQ := by
    rw [dite_eq_left hQ]
    infer_instance
  invariant n Q hQ h := by
    rw [dite_eq_left hQ]
    have h1 : (Kernel.deterministic (nullMove (B n) e Q) (measurable_nullMove (hB n) e Q)).sectR h =
        Kernel.deterministic (fun x => nullMove (B n) e Q (h, x))
          ((measurable_nullMove (hB n) e Q).comp measurable_prodMk_left) := by
      ext x : 1
      rw [Kernel.sectR_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]
    rw [h1, Measure.deterministic_comp_eq_map, Measure.map_congr (nullMove_ae_eq (B n) e Q h),
      Measure.map_id]

theorem movePolicy_kernel_apply (B : ∀ n, Set ((Fin n → E) × E)) (hB : ∀ n, MeasurableSet (B n))
    (e : E) (n : ℕ) (Q : Kernel (Fin n → E) E) [hQ : IsMarkovKernel Q] (p : (Fin n → E) × E) :
    (movePolicy B hB e).kernel n Q p = Measure.dirac (nullMove (B n) e Q p) := by
  have h1 : (movePolicy B hB e).kernel n Q =
      Kernel.deterministic (nullMove (B n) e Q) (measurable_nullMove (hB n) e Q) :=
    dite_eq_left hQ
  rw [h1, Kernel.deterministic_apply]

end Policy

section Supremum

theorem dirac_compl_singleton_ne_zero [MeasurableSingletonClass E] (x y : E) :
    (Measure.dirac x : Measure E) {y}ᶜ ≠ 0 ↔ x ≠ y := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton y).compl]
  simp







theorem exists_not_measurable_iSup_moves [StandardBorelSpace E] [Uncountable E] (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 ≤ a) :
    ∃ (R : HarmonicRule E a) (w : Weights E), (∀ x, R.opinion 0 x = Q₀) ∧
      (∀ i x y, R.smoothing i (x, y) {y}ᶜ ≤ ENNReal.ofReal (w.toFun i x)) ∧
      (∀ n x, w.used n x ≤ 1) ∧
      ¬Measurable fun x : Fin 1 → E => ⨆ y, R.smoothing 1 (x, y) {y}ᶜ := by
  have hunc : Uncountable (ℝ × (ℕ → ℕ)) :=
    (Prod.mk_left_injective (0 : ℕ → ℕ)).uncountable
  obtain ⟨θ⟩ : Nonempty (E ≃ᵐ ℝ × (ℕ → ℕ)) :=
    ⟨PolishSpace.measurableEquivOfNotCountable (not_countable_iff.2 inferInstance)
      (not_countable_iff.2 hunc)⟩
  obtain ⟨F, hF, hD⟩ := exists_isClosed_not_measurableSet_image
  have hθ : Measurable fun x : E => (θ x).1 := measurable_fst.comp θ.measurable
  have hθ2 : Measurable fun x : E => (θ x).2 := measurable_snd.comp θ.measurable
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Q₀ {x | (θ x).1 = c} = 0 := by
    by_contra! h1
    have h2 : {t : ℝ | 0 < Q₀ {x | (θ x).1 = t}}.Countable :=
      Measure.countable_meas_level_set_pos hθ
    rw [eq_univ_of_forall (s := {t : ℝ | 0 < Q₀ {x | (θ x).1 = t}})
      fun t => pos_iff_ne_zero.2 (h1 t)] at h2
    exact not_countable_univ h2
  obtain ⟨B, hBdef⟩ : ∃ B : ∀ n, Set ((Fin n → E) × E), ∀ n p, p ∈ B n ↔
      (θ p.2).1 = c ∧ ∃ i : Fin n, ((θ (p.1 i)).2, (θ p.2).2) ∈ F ∧ n = 1 :=
    ⟨fun n => {p | (θ p.2).1 = c ∧ ∃ i : Fin n, ((θ (p.1 i)).2, (θ p.2).2) ∈ F ∧ n = 1},
      fun n p => Iff.rfl⟩
  have hB (n : ℕ) : MeasurableSet (B n) := by
    have h1 : B n = {p | (θ p.2).1 = c} ∩
        ⋃ i : Fin n, {p | ((θ (p.1 i)).2, (θ p.2).2) ∈ F} ∩ {p | n = 1} := by
      ext p
      rw [hBdef]
      simp
    rw [h1]
    refine ((hθ.comp measurable_snd) (measurableSet_singleton c)).inter
      (MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ (MeasurableSet.const _))
    exact ((hθ2.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      (hθ2.comp measurable_snd)) hF.measurableSet
  have hB1 (n : ℕ) (hn : n ≠ 1) (p : (Fin n → E) × E) : p ∉ B n := by
    rw [hBdef]
    rintro ⟨-, i, -, h1⟩
    exact hn h1
  obtain ⟨e, he⟩ : ∃ e : E, (θ e).1 ≠ c := ⟨θ.symm (c + 1, 0), by simp⟩
  obtain ⟨R, hR⟩ : ∃ R : HarmonicRule E a, R = (movePolicy B hB e).rule Q₀ ha := ⟨_, rfl⟩
  have hK (n : ℕ) (p : (Fin n → E) × E) :
      R.smoothing n p = Measure.dirac (nullMove (B n) e (R.opinion n) p) := by
    have h1 : IsMarkovKernel ((movePolicy B hB e).opinion Q₀ a n) :=
      (movePolicy B hB e).isMarkovKernel_opinion Q₀ ha n
    rw [hR]
    exact movePolicy_kernel_apply B hB e n _ p
  have hK1 (n : ℕ) (hn : n ≠ 1) (p : (Fin n → E) × E) :
      R.smoothing n p = Measure.dirac p.2 := by
    rw [hK, nullMove_of_notMem e _ (hB1 n hn p)]
  have h0 (x : Fin 0 → E) : R.opinion 0 x = Q₀ := by
    rw [hR]
    rfl
  refine ⟨R, Weights.const (fun i => if i = 1 then 1 else 0) (fun i => by split_ifs <;> simp)
    (fun i => by split_ifs <;> simp), h0, fun i x y => ?_, fun n x => ?_, fun hmeas => hD ?_⟩
  · by_cases hi : i = 1
    · have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (if i = 1 then 1 else 0) := by simp [hi]
      exact prob_le_one.trans h1.le
    · rw [hK1 i hi, Measure.dirac_apply' _ (measurableSet_singleton y).compl]
      simp
  · change ∑ i : Fin n, (if (i : ℕ) = 1 then (1 : ℝ) else 0) ≤ 1
    rw [Finset.sum_boole]
    have h1 : (Finset.univ.filter fun i : Fin n => (i : ℕ) = 1).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj => Fin.ext
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    exact_mod_cast h1
  · have hs : Measurable fun z : ℕ → ℕ => (fun _ => θ.symm (c + 1, z) : Fin 1 → E) :=
      Measurable.of_eval fun _ => θ.symm.measurable.comp measurable_prodMk_left
    have h1 := (hmeas.comp hs) (measurableSet_singleton 0).compl
    refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp h1
    have hq : R.opinion 1 (fun _ => θ.symm (c + 1, z)) {x | (θ x).1 = c} = 0 := by
      have h2 : (fun _ => θ.symm (c + 1, z) : Fin 1 → E) =
          Fin.snoc (α := fun _ => E) (fun _ : Fin 0 => e) (θ.symm (c + 1, z)) := by
        funext i
        rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last]
      have h3 : MeasurableSet {x | (θ x).1 = c} := hθ (measurableSet_singleton c)
      rw [h2, R.update, h0, hK1 0 (by simp), add_apply, smul_apply, smul_apply, hc,
        Measure.dirac_apply' _ h3]
      simp
    have hnull : R.opinion 1 (fun _ => θ.symm (c + 1, z))
        (Prod.mk (fun _ => θ.symm (c + 1, z)) ⁻¹' B 1) = 0 :=
      measure_mono_null (fun x hx => ((hBdef 1 _).1 hx).1) hq
    have h3 (y : E) : R.smoothing 1 (fun _ => θ.symm (c + 1, z), y) {y}ᶜ ≠ 0 ↔
        (θ y).1 = c ∧ (z, (θ y).2) ∈ F := by
      rw [hK, dirac_compl_singleton_ne_zero,
        nullMove_ne_iff hnull (fun h4 => he ((hBdef 1 _).1 h4).1), hBdef]
      simp
    change (⨆ y, R.smoothing 1 (fun _ => θ.symm (c + 1, z), y) {y}ᶜ) ≠ 0 ↔ _
    rw [Ne, ENNReal.iSup_eq_zero, not_forall]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(z, (θ y).2), ((h3 y).1 hy).2, rfl⟩
    · rintro ⟨⟨z', y⟩, hy, rfl⟩
      exact ⟨θ.symm (c, y), (h3 _).2 (by simpa using hy)⟩

 
theorem measurable_iSup_moves [Countable E] [MeasurableSingletonClass E] {a : ℝ}
    (R : HarmonicRule E a) (n : ℕ) :
    Measurable fun x : Fin n → E => ⨆ y, R.smoothing n (x, y) {y}ᶜ :=
  Measurable.iSup fun y => ((R.smoothing n).measurable_coe (measurableSet_singleton y).compl).comp
    measurable_prodMk_right

 
theorem forall_measurable_iSup_moves_iff [StandardBorelSpace E] {a : ℝ} (ha : 0 ≤ a) :
    (∀ (R : HarmonicRule E a) (n : ℕ),
      Measurable fun x : Fin n → E => ⨆ y, R.smoothing n (x, y) {y}ᶜ) ↔ Countable E := by
  refine ⟨fun h => ?_, fun h R n => measurable_iSup_moves R n⟩
  by_contra h1
  have : Uncountable E := not_countable_iff.1 h1
  obtain ⟨x⟩ : Nonempty E := inferInstance
  obtain ⟨R, -, -, -, -, h2⟩ := exists_not_measurable_iSup_moves (Measure.dirac x) ha
  exact h2 (h R 1)

end Supremum

end CovarianceLoss.GaussianInterval
