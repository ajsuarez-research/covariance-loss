import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.Interior.HybridLaw
import CovarianceLoss.Intervention.SingleRefresh









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

variable {E E' : Type u} [MeasurableSpace E] [MeasurableSpace E'] {a a' : ℝ}

theorem comp_fin_append {A B : Type*} (g : A → B) {n k : ℕ} (x : Fin n → A) (z : Fin k → A) :
    (fun i => g (Fin.append x z i)) = Fin.append (fun i => g (x i)) fun i => g (z i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

 
theorem map_continuation (R : HarmonicRule E a) (R' : HarmonicRule E' a') {g : E' → E}
    (hg : Measurable g)
    (h : ∀ m (z : Fin m → E'), (R'.opinion m z).map g = R.opinion m fun i => g (z i)) (n : ℕ)
    (x : Fin n → E') : (continuation (R'.future n) x).map (fun y k => g (y k)) =
      continuation (R.future n) fun i => g (x i) := by
  have hm : Measurable fun (y : ℕ → E') k => g (y k) :=
    Measurable.of_eval fun k => hg.comp (measurable_pi_apply k)
  refine eq_of_map_samplePrefix fun k => ?_
  rw [Measure.map_map (measurable_samplePrefix k) hm]
  induction k with
  | zero =>
    have h1 : (samplePrefix 0 : (ℕ → E) → _) = fun _ => Fin.elim0 :=
      funext fun _ => Subsingleton.elim _ _
    have h2 : (samplePrefix 0 : (ℕ → E) → _) ∘ (fun (y : ℕ → E') k => g (y k)) =
        fun _ => Fin.elim0 := funext fun _ => Subsingleton.elim _ _
    rw [h2, h1, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ k ih =>
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    obtain ⟨G, hG⟩ : ∃ G : (Fin k → E) × E → ℝ≥0∞,
      G = fun q => φ (Fin.snoc (α := fun _ => E) q.1 q.2) := ⟨_, rfl⟩
    have hGm : Measurable G := by
      rw [hG]
      exact hφ.comp (Interior.measurable_snoc k)
    obtain ⟨U, hU⟩ : ∃ U : (Fin k → E) → ℝ≥0∞, U = fun q => ∫⁻ z, G (q, z)
      ∂(R.opinion (n + k) (Fin.append (fun i => g (x i)) q)) := ⟨_, rfl⟩
    have ha : Measurable fun q : Fin k → E => Fin.append (fun i => g (x i)) q :=
      (measurable_fin_append n k).comp measurable_prodMk_left
    have hUm : Measurable U := by
      rw [hU]
      exact hGm.lintegral_kernel_prod_right'
        (κ := (R.opinion (n + k)).comap (Fin.append fun i => g (x i)) ha)
    have hq : Measurable fun q : (Fin k → E') × E' => ((fun i => g (q.1 i)), g q.2) :=
      (Measurable.of_eval fun i => hg.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        (hg.comp measurable_snd)
    rw [lintegral_map hφ ((measurable_samplePrefix (k + 1)).comp hm),
      lintegral_map hφ (measurable_samplePrefix (k + 1))]
    have h1 (y : ℕ → E) : φ (samplePrefix (k + 1) y) = G (samplePrefix k y, y k) := by
      rw [hG, samplePrefix_succ]
    have h2 (y : ℕ → E') : φ ((samplePrefix (k + 1) ∘ fun (y : ℕ → E') k => g (y k)) y) =
        G ((fun i => g (samplePrefix k y i)), g (y k)) := h1 fun k => g (y k)
    simp only [h1, h2]
    have h3 := lintegral_continuation_draw R' n k x
      (g := fun q => G ((fun i => g (q.1 i)), g q.2)) (hGm.comp hq)
    have h4 := lintegral_continuation_draw R n k (fun i => g (x i)) hGm
    have h5 (y : ℕ → E') : ∫⁻ z, G ((fun i => g (samplePrefix k y i)), g z)
        ∂(R'.opinion (n + k) (Fin.append x (samplePrefix k y))) =
          U (samplePrefix k fun k => g (y k)) := by
      have h6 := lintegral_map (hGm.comp (measurable_prodMk_left
        (x := fun i => g (samplePrefix k y i)))) hg
        (μ := R'.opinion (n + k) (Fin.append x (samplePrefix k y)))
      rw [h, comp_fin_append] at h6
      rw [hU]
      exact h6.symm
    simp only at h3
    rw [h3, h4]
    simp only [h5]
    have h7 := congrArg (fun μ => ∫⁻ q, U q ∂μ) ih
    rw [lintegral_map hUm ((measurable_samplePrefix k).comp hm),
      lintegral_map hUm (measurable_samplePrefix k)] at h7
    rw [hU] at h7 ⊢
    exact h7

end CovarianceLoss.Intervention
