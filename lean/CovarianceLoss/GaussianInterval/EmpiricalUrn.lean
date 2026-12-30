import CovarianceLoss.GaussianInterval.BootstrapProcess
import CovarianceLoss.SpectralCollapse.CredibleBall











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u

 
theorem continuation_congr {H H' E : Type u} [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace E] {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
    {q' : (k : ℕ) → Kernel (History H' E k) E} [∀ k, IsMarkovKernel (q' k)] {h : H} {h' : H'}
    (hq : ∀ k (z : Fin k → E), q k (h, z) = q' k (h', z)) :
    continuation q h = continuation q' h' := by
  have h0 : q 0 (start h) = q' 0 (start h') := hq 0 Fin.elim0
  have h1 : (fun k => (q (k + 1)).comap (extendStart h k) (measurable_extendStart h k)) =
      fun k => (q' (k + 1)).comap (extendStart h' k) (measurable_extendStart h' k) := by
    funext k
    ext z : 1
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact hq (k + 1) _
  unfold continuation
  congr 1

section Empirical

variable {E : Type u} [MeasurableSpace E]

theorem measurable_empiricalLaw (n : ℕ) : Measurable (empiricalLaw (E := E) (n := n)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [empiricalLaw, weightedAtoms, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun i _ => ((Kernel.id.measurable_coe hs).comp
    (measurable_pi_apply i)).const_mul _

 
theorem empiricalLaw_snoc {n : ℕ} (x : Fin n → E) (y : E) :
    empiricalLaw (Fin.snoc (α := fun _ => E) x y) =
      ∑ i, ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • Measure.dirac (x i) +
        ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • Measure.dirac y := by
  rw [empiricalLaw, weightedAtoms, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one]

 
noncomputable def empiricalOpinion (Q₀ : Measure E) : (n : ℕ) → Kernel (Fin n → E) E
  | 0 => Kernel.const _ Q₀
  | n + 1 => ⟨empiricalLaw, measurable_empiricalLaw (n + 1)⟩

theorem empiricalOpinion_eq (Q₀ : Measure E) (n : ℕ) [NeZero n] (x : Fin n → E) :
    empiricalOpinion Q₀ n x = empiricalLaw x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rfl

namespace HarmonicRule

 
noncomputable def empiricalRule (Q₀ : Measure E) [IsProbabilityMeasure Q₀] : HarmonicRule E 0 where
  opinion := empiricalOpinion Q₀
  smoothing _ := Kernel.id.comap Prod.snd measurable_snd
  markov_opinion n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact inferInstanceAs (IsMarkovKernel (Kernel.const _ Q₀))
    · have : NeZero n := ⟨hn.ne'⟩
      exact ⟨fun x => by rw [empiricalOpinion_eq]; infer_instance⟩
  markov_smoothing _ := inferInstance
  invariant n x := by
    have h : (Kernel.id.comap Prod.snd measurable_snd : Kernel ((Fin n → E) × E) E).sectR x =
        Kernel.id := by
      ext y : 1
      rw [Kernel.sectR_apply, Kernel.comap_apply]
    rw [h]
    exact Measure.id_comp
  update n x y := by
    have hy : (Kernel.id.comap Prod.snd measurable_snd : Kernel ((Fin n → E) × E) E) (x, y) =
        Measure.dirac y := by rw [Kernel.comap_apply, Kernel.id_apply]
    have h0 : (0 : ℝ) < n + 1 := by positivity
    rw [empiricalOpinion_eq, empiricalLaw_snoc, hy, zero_add]
    refine congrArg (· + _) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : NeZero n := ⟨hn.ne'⟩
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have h1 : 0 ≤ 1 - ((n : ℝ) + 1)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith
        [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      have h2 : (1 - ((n : ℝ) + 1)⁻¹) * (n : ℝ)⁻¹ = ((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [empiricalOpinion_eq, empiricalLaw, weightedAtoms, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← ENNReal.ofReal_mul h1, h2]

theorem empiricalRule_opinion (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (n : ℕ) [NeZero n]
    (x : Fin n → E) : (empiricalRule Q₀).opinion n x = empiricalLaw x :=
  empiricalOpinion_eq Q₀ n x

end HarmonicRule

end Empirical

namespace HarmonicRule

section Restart

variable {E : Type u} [MeasurableSpace E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {n : ℕ}
  [NeZero n] (x : Fin n → E)



theorem continuation_empiricalRule [MeasurableSingletonClass E] :
    continuation ((empiricalRule Q₀).future n) x =
      continuation ((polyaRule (empiricalLaw x) (Nat.cast_pos.2 (NeZero.pos n))).future 0)
        Fin.elim0 := by
  refine continuation_congr fun k z => ?_
  have : NeZero (n + k) := ⟨by have := NeZero.pos n; omega⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h1 : 0 ≤ (n : ℝ) / (n + k) := by positivity
  have h2 : (n : ℝ) / (n + k) * (n : ℝ)⁻¹ = ((n : ℝ) + k)⁻¹ := by field_simp
  change (empiricalRule Q₀).opinion (n + k) (Fin.append x z) =
    (polyaRule (empiricalLaw x) hn).opinion (0 + k) (Fin.append Fin.elim0 z)
  rw [empiricalRule_opinion, polyaRule_opinion, empiricalLaw, weightedAtoms, Fin.sum_univ_add,
    Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    Nat.cast_add]
  refine congrArg (· + _) ?_
  rw [empiricalLaw, weightedAtoms, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← ENNReal.ofReal_mul h1, h2]

variable [StandardBorelSpace E] [Nonempty E]

theorem workingLaw_eq_continuation {a : ℝ} (R : HarmonicRule E a) :
    R.workingLaw = continuation (R.future 0) Fin.elim0 := by
  have h : joinedPath (Fin.elim0 : Fin 0 → E) = id := by
    funext y i
    have h1 := joinedPath_tail (Fin.elim0 : Fin 0 → E) y i
    rwa [Nat.zero_add] at h1
  rw [workingLaw, specifiedContinuation_apply, h, Measure.map_id]

 
theorem continuation_empiricalRule_eq :
    continuation ((empiricalRule Q₀).future n) x =
      drawSequence E ∘ₘ stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x) := by
  rw [continuation_empiricalRule, ← workingLaw_eq_continuation, workingLaw_polyaRule]

 
theorem ae_mem_range_empiricalRule :
    ∀ᵐ y ∂(continuation ((empiricalRule Q₀).future n) x), ∀ k, y k ∈ range x := by
  set ν := stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x) with hν
  have hr : MeasurableSet (range x) := (finite_range x).measurableSet
  have h1 : evaluation E ∘ₘ ν = empiricalLaw x := by
    have h2 := congrArg (fun κ : Kernel Unit E => κ ()) (stickKernel_mean
      (Nat.cast_pos.2 (NeZero.pos n)) (Kernel.const Unit (empiricalLaw x)))
    rw [Kernel.comp_apply] at h2
    exact h2
  have h3 : empiricalLaw x (range x)ᶜ = 0 := by
    simp only [empiricalLaw, weightedAtoms, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ hr.compl,
      indicator_of_notMem (notMem_compl_iff.2 (mem_range_self i)), mul_zero]
  rw [continuation_empiricalRule_eq, ← hν, ae_all_iff]
  intro k
  have hk : Measurable fun y : ℕ → E => y k := measurable_pi_apply k
  have h4 : (drawSequence E ∘ₘ ν).map (fun y => y k) = empiricalLaw x := by
    rw [Measure.map_comp _ _ hk, ← h1]
    congr 1
    ext m : 1
    rw [Kernel.map_apply _ hk, drawSequence_apply]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (m : Measure E)) k).map_eq
  refine ae_of_ae_map (p := fun e => e ∈ range x) hk.aemeasurable ?_
  rw [h4]
  exact h3

 
theorem ae_repeat_empiricalRule (x : Fin 1 → E) :
    ∀ᵐ y ∂(continuation ((empiricalRule Q₀).future 1) x), ∀ k, y k = x 0 := by
  filter_upwards [ae_mem_range_empiricalRule Q₀ x] with y hy k
  obtain ⟨i, hi⟩ := hy k
  rw [← hi, Subsingleton.elim i 0]

 
theorem ae_repeat_workingLaw : ∀ᵐ y ∂(empiricalRule Q₀).workingLaw, ∀ k, y k = y 0 := by
  rw [← (empiricalRule Q₀).continuation_mixture 1]
  have hm : MeasurableSet {y : ℕ → E | ∀ k, y k = y 0} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply 0)
  refine Measure.ae_comp_of_ae_ae hm (ae_of_all _ fun x => ?_)
  have hx : Measurable (joinedPath x) := (measurable_joinedPath 1).comp measurable_prodMk_left
  rw [specifiedContinuation_apply, ae_map_iff hx.aemeasurable hm]
  filter_upwards [ae_repeat_empiricalRule Q₀ x] with y hy k
  have h0 : joinedPath x y 0 = x 0 := by simp [joinedPath]
  rw [h0]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (joinedPath_tail x y j).trans (hy j)

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem ae_occupation_joinedPath {a : ℝ} (R : HarmonicRule E a) {n : ℕ} (x : Fin n → E)
    (m : ProbabilityMeasure E) :
    ∀ᵐ y ∂(drawSequence E m), R.occupation (joinedPath x y) = m := by
  have h1 : ∀ᵐ y ∂(drawSequence E m),
      Tendsto (fun k => empiricalProbability k (joinedPath x y)) atTop (𝓝 m) := by
    refine ae_weak_of_ae_mass (ν := fun _ => m) fun A hA => ?_
    have hg : Measurable (A.indicator fun _ : E => (1 : ℝ)) :=
      measurable_const.indicator hA.measurableSet
    have hi : Integrable (A.indicator fun _ : E => (1 : ℝ)) (m : Measure E) :=
      (integrable_const _).indicator hA.measurableSet
    rw [drawSequence_apply]
    filter_upwards [empiricalFeature_iid (m : Measure E) hg hi] with y hy
    have h2 := (tendsto_average_joinedPath x y hy.1).comp (tendsto_add_atTop_nat 1)
    rw [show ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(m : Measure E) = (m : Measure E).real A from
      integral_indicator_one hA.measurableSet] at h2
    simp_rw [empiricalProbability_mass _ _ hA.measurableSet]
    exact h2
  filter_upwards [h1] with y hy
  exact occupationLimit_eq _ hy



theorem occupationPosterior_empiricalRule :
    (empiricalRule Q₀).occupationPosterior n x =
      stickLaw n (Nat.cast_pos.2 (NeZero.pos n)) (empiricalLaw x) := by
  have hm : Measurable ((empiricalRule Q₀).occupation ∘ joinedPath x) :=
    (empiricalRule Q₀).measurable_occupation.comp
      ((measurable_joinedPath n).comp measurable_prodMk_left)
  have h : (drawSequence E).map ((empiricalRule Q₀).occupation ∘ joinedPath x) = Kernel.id := by
    ext m : 1
    have h1 : (empiricalRule Q₀).occupation ∘ joinedPath x =ᵐ[drawSequence E m] fun _ => m :=
      ae_occupation_joinedPath (empiricalRule Q₀) x m
    rw [Kernel.map_apply _ hm, Measure.map_congr h1, Measure.map_const, measure_univ, one_smul,
      Kernel.id_apply]
  rw [occupationPosterior_apply, continuation_empiricalRule_eq, Measure.map_comp _ _ hm, h,
    Measure.id_comp]

end Restart

section PointMass

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : E → H) (z : E)

omit [StandardBorelSpace E] [Nonempty E] in
theorem empiricalLaw_const : empiricalLaw (fun _ : Fin n => z) = Measure.dirac z := by
  rw [empiricalLaw, weightedAtoms, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n), nat_mul_inv_self, ENNReal.ofReal_one, one_smul]

 
theorem ae_terminalFeature_const :
    ∀ᵐ y ∂(continuation ((empiricalRule Q₀).future n) fun _ => z),
      (empiricalRule Q₀).terminalFeature Φ n (fun _ => z) y = Φ z := by
  filter_upwards [ae_mem_range_empiricalRule Q₀ fun _ : Fin n => z] with y hy
  have h1 (k : ℕ) : y k = z := by
    obtain ⟨_, hi⟩ := hy k
    exact hi.symm
  have h2 (k : ℕ) : ∫ v, Φ v ∂((empiricalRule Q₀).future n k (withStart (fun _ => z) k y)) =
      Φ z := by
    have : NeZero (n + k) := ⟨by have := NeZero.pos n; omega⟩
    have h3 : Fin.append (fun _ : Fin n => z) (fun i : Fin k => y i) = fun _ => z := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right, h1]
    change ∫ v, Φ v ∂((empiricalRule Q₀).opinion (n + k)
      (Fin.append (fun _ : Fin n => z) fun i : Fin k => y i)) = Φ z
    rw [h3, empiricalRule_opinion, empiricalLaw_const, integral_dirac]
  rw [terminalFeature]
  simp only [h2]
  exact tendsto_const_nhds.limUnder_eq

 
theorem credibleRadius_const {α : ℝ} (hα : 0 ≤ α) :
    (empiricalRule Q₀).credibleRadius Φ α n (fun _ => z) = 0 := by
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, ?_⟩) (credibleRadius_nonneg _ _ _ _ _)
  have h1 : ∀ᵐ y ∂(continuation ((empiricalRule Q₀).future n) fun _ => z),
      y ∈ {y | ‖(empiricalRule Q₀).terminalFeature Φ n (fun _ => z) y -
        ∫ v, Φ v ∂((empiricalRule Q₀).opinion n fun _ => z)‖ ≤ 0} := by
    filter_upwards [ae_terminalFeature_const Q₀ Φ z] with y hy
    rw [hy, empiricalRule_opinion, empiricalLaw_const, integral_dirac, sub_self, norm_zero]
  have h2 := (measure_congr (eventuallyEqSet_univ.2 h1)).trans measure_univ
  refine le_trans ?_ (congrArg ENNReal.toReal h2).ge
  rw [ENNReal.toReal_one]
  linarith



theorem ae_credibleBall_dirac {α : ℝ} (hα : 0 ≤ α) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac z),
      (empiricalRule Q₀).credibleRadius Φ α n x = 0 ∧
        ∫ v, Φ v ∂(Measure.dirac z) ∈ (empiricalRule Q₀).credibleBall Φ α n x := by
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac z), x = fun _ => z := by
    have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.dirac z), ∀ i, x i = z := by
      refine ae_all_iff.2 fun i => ?_
      refine (measurePreserving_eval (fun _ : Fin n => Measure.dirac z) i).quasiMeasurePreserving.ae
        (p := fun e => e = z) ?_
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [h2] with x hx
    exact funext hx
  filter_upwards [h1] with x hx
  rw [hx]
  refine ⟨credibleRadius_const Q₀ Φ z hα, ?_⟩
  change ‖_ - _‖ ≤ _
  rw [credibleRadius_const Q₀ Φ z hα, empiricalRule_opinion, empiricalLaw_const, sub_self,
    norm_zero]

end PointMass

end HarmonicRule

end CovarianceLoss.GaussianInterval
