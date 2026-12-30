import CovarianceLoss.GaussianInterval.WindowDraws












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal

universe u

section Interleave

variable {E : Type*}



def interleave (ξ : ℕ → Bool) (u v : ℕ → E) (i : ℕ) : E :=
  if ξ i = true then u (Nat.count (fun l => ξ l = true) i)
  else v (Nat.count (fun l => ξ l = false) i)

 
def place (ξ : ℕ → Bool) (i : ℕ) : ℕ ⊕ ℕ :=
  if ξ i = true then Sum.inl (Nat.count (fun l => ξ l = true) i)
  else Sum.inr (Nat.count (fun l => ξ l = false) i)

theorem interleave_eq (ξ : ℕ → Bool) (u v : ℕ → E) (i : ℕ) :
    interleave ξ u v i = Sum.elim u v (place ξ i) := by
  rw [interleave, place]
  split_ifs <;> rfl

theorem place_injective (ξ : ℕ → Bool) : Function.Injective (place ξ) := by
  intro i j h
  rw [place, place] at h
  by_cases hi : ξ i = true <;> by_cases hj : ξ j = true
  · rw [ite_eq_left hi, ite_eq_left hj] at h
    exact Nat.count_injective hi hj (Sum.inl.inj h)
  · rw [ite_eq_left hi, ite_eq_right hj] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [ite_eq_right hi, ite_eq_left hj] at h
    exact (Sum.inr_ne_inl h).elim
  · rw [ite_eq_right hi, ite_eq_right hj] at h
    exact Nat.count_injective (Bool.eq_false_iff.2 hi) (Bool.eq_false_iff.2 hj) (Sum.inr.inj h)

theorem count_false_eq (ξ : ℕ → Bool) (i : ℕ) :
    Nat.count (fun l => ξ l = false) i + Nat.count (fun l => ξ l = true) i = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.count_succ, Nat.count_succ]
    cases h : ξ i <;> simp <;> omega

variable [MeasurableSpace E]

theorem measurableSet_apply_eq (b : Bool) (i : ℕ) : MeasurableSet {ξ : ℕ → Bool | ξ i = b} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem measurable_count_eq (b : Bool) (i : ℕ) :
    Measurable fun ξ : ℕ → Bool => Nat.count (fun l => ξ l = b) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [Nat.count_succ]
    exact ih.add (Measurable.ite (measurableSet_apply_eq b i) measurable_const measurable_const)

theorem measurable_interleave :
    Measurable fun t : (ℕ → Bool) × (ℕ → E) × (ℕ → E) => interleave t.1 t.2.1 t.2.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun w : (ℕ → E) × ℕ => w.1 w.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  refine Measurable.ite ?_ ?_ ?_
  · exact measurable_fst (measurableSet_apply_eq true i)
  · exact h1.comp (measurable_snd.fst.prodMk ((measurable_count_eq true i).comp measurable_fst))
  · exact h1.comp (measurable_snd.snd.prodMk ((measurable_count_eq false i).comp measurable_fst))

instance isProbabilityMeasure_sumElim {ι κ : Type*} (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (i : ι ⊕ κ) :
    IsProbabilityMeasure (Sum.elim (fun _ => μ) (fun _ => ν) i : Measure E) := by
  cases i with
  | inl i => exact ‹IsProbabilityMeasure μ›
  | inr i => exact ‹IsProbabilityMeasure ν›

 
theorem map_sumElim_infinitePi (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (fun w => (Sum.elim w.1 w.2 : ℕ ⊕ ℕ → E)) =
      Measure.infinitePi fun i : ℕ ⊕ ℕ => (Sum.elim (fun _ => μ) (fun _ => ν) i : Measure E) := by
  have hm : Measurable fun w : (ℕ → E) × (ℕ → E) => (Sum.elim w.1 w.2 : ℕ ⊕ ℕ → E) := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have h1 : (fun w : (ℕ → E) × (ℕ → E) => (Sum.elim w.1 w.2 : ℕ ⊕ ℕ → E)) ⁻¹' Set.pi s t =
      (Set.pi s.toLeft fun i => t (Sum.inl i)) ×ˢ (Set.pi s.toRight fun i => t (Sum.inr i)) := by
    ext w
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_toLeft,
      Finset.mem_toRight, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht), h1, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i hi => ht _ (Finset.mem_toLeft.1 hi),
    Measure.infinitePi_pi _ fun i hi => ht _ (Finset.mem_toRight.1 hi),
    ← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]
  simp

 
theorem map_interleave_fixed (ξ : ℕ → Bool) (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (fun w => interleave ξ w.1 w.2) =
      Measure.infinitePi fun i => (Sum.elim (fun _ => μ) (fun _ => ν) (place ξ i) : Measure E) := by
  have hm : Measurable fun w : (ℕ → E) × (ℕ → E) => (Sum.elim w.1 w.2 : ℕ ⊕ ℕ → E) := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  rw [← Measure.map_infinitePi_infinitePi_of_inj (place_injective ξ),
    ← map_sumElim_infinitePi μ ν, Measure.map_map (by fun_prop) hm]
  exact congrArg (fun g => Measure.map g _)
    (funext fun w => funext fun i => interleave_eq ξ w.1 w.2 i)

end Interleave

section Coin

 
noncomputable def coin (w : ℝ) : ProbabilityMeasure Bool := combine w (atom true) (atom false)

theorem measurable_coin : Measurable coin :=
  measurable_combine measurable_id measurable_const measurable_const

 
noncomputable def coinSequence : Kernel ℝ (ℕ → Bool) :=
  (drawSequence Bool).comap coin measurable_coin

instance isMarkovKernel_coinSequence : IsMarkovKernel coinSequence := by
  unfold coinSequence
  infer_instance

theorem coinSequence_apply (w : ℝ) :
    coinSequence w = Measure.infinitePi fun _ : ℕ => (coin w : Measure Bool) := by
  rw [coinSequence, Kernel.comap_apply, drawSequence_apply]

variable {E : Type*} [MeasurableSpace E]

theorem combine_apply (w : ℝ) (m m' : ProbabilityMeasure E) (s : Set E) :
    (combine w m m' : Measure E) s =
      (1 - retained w) * (m' : Measure E) s + retained w * (m : Measure E) s := by
  change ((1 - retained w) • (m' : Measure E) + retained w • (m : Measure E)) s = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

theorem lintegral_coin (w : ℝ) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(coin w : Measure Bool) = (1 - retained w) * f false + retained w * f true := by
  change ∫⁻ b, f b ∂((1 - retained w) • Measure.dirac false + retained w • Measure.dirac true) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, smul_eq_mul, smul_eq_mul]

variable [StandardBorelSpace E] [Nonempty E]




theorem drawSequence_combine (w : ℝ) (m m' : ProbabilityMeasure E) :
    drawSequence E (combine w m m') =
      ((coinSequence w).prod ((drawSequence E m).prod (drawSequence E m'))).map
        (fun t => interleave t.1 t.2.1 t.2.2) := by
  rw [drawSequence_apply]
  refine (Measure.eq_infinitePi _ fun s t ht => ?_).symm
  have hs : MeasurableSet (Set.pi (s : Set ℕ) t) := MeasurableSet.pi s.countable_toSet ht
  rw [Measure.map_apply measurable_interleave hs, Measure.prod_apply (measurable_interleave hs)]
  have h1 (ξ : ℕ → Bool) : ((drawSequence E m).prod (drawSequence E m'))
      (Prod.mk ξ ⁻¹' ((fun t : (ℕ → Bool) × (ℕ → E) × (ℕ → E) => interleave t.1 t.2.1 t.2.2) ⁻¹'
        Set.pi s t)) = ∏ i ∈ s, if ξ i = true then (m : Measure E) (t i)
          else (m' : Measure E) (t i) := by
    have h2 := congrArg (fun μ : Measure (ℕ → E) => μ (Set.pi s t))
      (map_interleave_fixed ξ (m : Measure E) (m' : Measure E))
    have h6 : Measurable fun w : (ℕ → E) × (ℕ → E) => interleave ξ w.1 w.2 :=
      measurable_interleave.comp measurable_prodMk_left
    rw [Measure.map_apply h6 hs, Measure.infinitePi_pi _ ht] at h2
    rw [drawSequence_apply, drawSequence_apply]
    refine h2.trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [place]
    split_ifs <;> rfl
  simp only [h1]
  rw [coinSequence_apply]
  have h3 : iIndepFun (fun (i : ℕ) (ξ : ℕ → Bool) => if ξ i = true then (m : Measure E) (t i)
      else (m' : Measure E) (t i)) (Measure.infinitePi fun _ : ℕ => (coin w : Measure Bool)) :=
    iIndepFun_infinitePi (X := fun i b => if b = true then (m : Measure E) (t i)
      else (m' : Measure E) (t i)) fun i => measurable_of_countable _
  have h4 (i : ℕ) : Measurable fun ξ : ℕ → Bool => if ξ i = true then (m : Measure E) (t i)
      else (m' : Measure E) (t i) :=
    (measurable_of_countable fun b : Bool => if b = true then (m : Measure E) (t i)
      else (m' : Measure E) (t i)).comp (measurable_pi_apply i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ h3 h4]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h5 : ∫⁻ ξ : ℕ → Bool, (if ξ i = true then (m : Measure E) (t i)
      else (m' : Measure E) (t i)) ∂(Measure.infinitePi fun _ : ℕ => (coin w : Measure Bool)) =
      ∫⁻ b, (if b = true then (m : Measure E) (t i) else (m' : Measure E) (t i))
        ∂(coin w : Measure Bool) := by
    have h6 := Measure.infinitePi_map_eval (fun _ : ℕ => (coin w : Measure Bool)) i
    conv_rhs => rw [← h6]
    exact (lintegral_map (measurable_of_countable fun b : Bool => if b = true then
      (m : Measure E) (t i) else (m' : Measure E) (t i))
        (measurable_pi_apply (X := fun _ : ℕ => Bool) i)).symm
  rw [h5, lintegral_coin, combine_apply]
  simp

end Coin

section Urns

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

 
theorem prod_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν]
    (κ : Kernel α γ) [IsSFiniteKernel κ] (η : Kernel β δ) [IsSFiniteKernel η] :
    (κ ∘ₘ μ).prod (η ∘ₘ ν) = (κ ∥ₖ η) ∘ₘ (μ.prod ν) := by
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.id_parallelComp_comp_parallelComp_id]




noncomputable def twoUrns {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (q p : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    Measure ((ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E)) :=
  (betaMeasure s r ⊗ₘ coinSequence).prod
    ((drawSequence E ∘ₘ stickLaw s hs q).prod (drawSequence E ∘ₘ stickLaw r hr p))

variable {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (q p : Measure E) [IsProbabilityMeasure q]
  [IsProbabilityMeasure p]

instance isProbabilityMeasure_twoUrns : IsProbabilityMeasure (twoUrns hs hr q p) := by
  have := isProbabilityMeasureBeta hs hr
  unfold twoUrns
  infer_instance



theorem map_interleave_twoUrns (v : Measure E) [IsProbabilityMeasure v]
    (hv : ENNReal.ofReal (s + r) • v = ENNReal.ofReal s • q + ENNReal.ofReal r • p) :
    (twoUrns hs hr q p).map (fun t => interleave t.1.2 t.2.1 t.2.2) =
      drawSequence E ∘ₘ stickLaw (s + r) (add_pos hs hr) v := by
  have := isProbabilityMeasureBeta hs hr
  have hm : Measurable fun t : ℝ × ProbabilityMeasure E × ProbabilityMeasure E =>
      combine t.1 t.2.1 t.2.2 :=
    measurable_combine measurable_fst measurable_snd.fst measurable_snd.snd
  have h1 : (twoUrns hs hr q p).map (Prod.map Prod.snd id) =
      (coinSequence ∥ₖ (drawSequence E ∥ₖ drawSequence E)) ∘ₘ
        ((betaMeasure s r).prod ((stickLaw s hs q).prod (stickLaw r hr p))) := by
    have h3 : (betaMeasure s r ⊗ₘ coinSequence).map Prod.snd = coinSequence ∘ₘ betaMeasure s r :=
      Measure.snd_compProd _ _
    rw [twoUrns, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id, h3,
      ← prod_comp_prod, ← prod_comp_prod]
  have h2 : (fun t : (ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E) => interleave t.1.2 t.2.1 t.2.2) =
      (fun t : (ℕ → Bool) × (ℕ → E) × (ℕ → E) => interleave t.1 t.2.1 t.2.2) ∘
        Prod.map Prod.snd id := rfl
  rw [h2, ← Measure.map_map measurable_interleave (measurable_snd.prodMap measurable_id), h1,
    ← stickLaw_add hs hr q p v hv]
  ext A hA
  rw [Measure.map_apply measurable_interleave hA,
    Measure.bind_apply (measurable_interleave hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map ((drawSequence E).measurable_coe hA) hm]
  refine lintegral_congr fun t => ?_
  rw [drawSequence_combine, Measure.map_apply measurable_interleave hA, Kernel.parallelComp_apply,
    Kernel.parallelComp_apply]

end Urns

end CovarianceLoss.GaussianInterval
