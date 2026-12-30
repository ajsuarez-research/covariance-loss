import CovarianceLoss.ShiftedQuantileTail

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X S : ℕ → Ω → E}

def OrderedTails (X S : ℕ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ j : ℕ, ∀ᵐ ω ∂P, Tendsto (fun m ↦ ∑ l ∈ Finset.range m, X (j + l) ω)
    atTop (𝓝 (S (j + 1) ω))

theorem OrderedTails.block (h : OrderedTails X S P) (n k : ℕ) :
    (fun ω ↦ ∑ i ∈ Finset.range k, X (n + i) ω) =ᵐ[P] S (n + 1) - S (n + k + 1) := by
  filter_upwards [h n, h (n + k)] with ω h₁ h₂
  have ht : Tendsto (fun m ↦ k + m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m ↦ Nat.le_add_left m k) tendsto_id
  have ha := h₁.comp ht
  simp only [Function.comp_def, Finset.sum_range_add, ← Nat.add_assoc] at ha
  exact eq_sub_iff_add_eq.mpr (tendsto_nhds_unique (h₂.const_add _) ha)

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem OrderedTails.factor (h : OrderedTails X S P) (hm : ∀ i, Measurable (X i)) (N : ℕ) :
    ∃ g : (Ici N → E) → E, Measurable g ∧
      g ∘ (fun ω (i : Ici N) ↦ X i ω) =ᵐ[P] S (N + 1) := by
  let Y := fun ω (i : Ici N) ↦ X i ω
  have hY : Measurable Y := Measurable.of_eval fun i ↦ hm i
  let f : ℕ → (Ici N → E) → E := fun m u ↦
    ∑ j ∈ Finset.range m, u ⟨N + j, Nat.le_add_right _ _⟩
  have hf (m : ℕ) : Measurable (f m) := by unfold f; fun_prop
  have hlim : ∀ᵐ u ∂P.map Y, ∃ y, Tendsto (fun m ↦ f m u) atTop (𝓝 y) :=
    (ae_map_iff hY.aemeasurable (measurableSet_exists_tendsto hf)).2 <|
      (h N).mono fun ω hω ↦ ⟨S (N + 1) ω, hω⟩
  obtain ⟨g, hg, hconv⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun m ↦ (hf m).aemeasurable) hlim
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_of_ae_map hY.aemeasurable hconv, h N] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

theorem OrderedTails.indep (h : OrderedTails X S P) (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {n N : ℕ} (hn : n ≤ N) :
    IndepFun (S (n + 1) - S (N + 1)) (S (N + 1)) P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨g, hg, he⟩ := h.factor hm (n + k)
  have hd : Disjoint (Ico n (n + k)) (Ici (n + k)) :=
    disjoint_left.mpr fun _ hi hj ↦ (not_le_of_gt hi.2) hj
  let p : (Ico n (n + k) → E) → E := fun u ↦
    ∑ i : Fin k, u ⟨n + i.val, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt n⟩
  have hp : Measurable p := by unfold p; fun_prop
  refine ((hind.indepFun_set _ _ hd hm).comp hp hg).congr ?_ he
  refine EventuallyEq.trans ?_ (h.block n k)
  filter_upwards with ω
  exact Fin.sum_univ_eq_sum_range (fun j ↦ X (n + j) ω) k

end CovarianceLoss.HilbertCoupling.QuantileProcess
