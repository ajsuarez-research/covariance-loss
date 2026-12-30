import CovarianceLoss.HilbertCoupling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Convergence

open MeasureTheory Filter Topology
open scoped NNReal

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {V : Ω → H}

theorem uniformIntegrable_condExp (ℱ : Filtration ℕ m₀) (hV : Integrable V μ) :
    UniformIntegrable (fun k ↦ μ[V | ℱ k]) 1 μ := by
  have h := hV.norm.uniformIntegrable_condExp ℱ.le
  constructor
  · refine unifIntegrable_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hs⟩ := unifIntegrable_iff.1 h.unifIntegrable ε hε
    refine ⟨δ, hδ, fun k s hμs ↦ le_trans ?_ (hs k s hμs)⟩
    exact eLpNorm_mono_ae_real integrable_condExp.1.restrict
      ((norm_condExp_le (μ := μ) (m := ℱ k) V).filter_mono ae_restrict_le)
  · exact lt_of_le_of_lt (iSup_le fun k ↦ eLpNorm_condExp_le_eLpNorm V le_rfl)
      (memLp_one_iff_integrable.2 hV).eLpNorm_lt_top

theorem feature_martingale (ℱ : Filtration ℕ m₀) (Q : ℕ → Ω → H) (n : ℕ)
    (hmeas : ∀ k, StronglyMeasurable[ℱ k] (Q (n + k)))
    (hQ : ∀ k, Q (n + k) =ᵐ[μ] μ[V | ℱ k]) :
    Martingale (fun k ↦ Q (n + k)) ℱ μ where
  stronglyAdapted := hmeas
  condExp_ae_eq {i j} hij := (condExp_congr_ae (hQ j)).trans
    (((martingale_condExp V ℱ μ).condExp_ae_eq hij).trans (hQ i).symm)

variable [TopologicalSpace.SeparableSpace H]

theorem tendsto_ae_condExp_of_terminal (ℱ : Filtration ℕ m₀) (hV : Integrable V μ)
    (hm : StronglyMeasurable[⨆ k, ℱ k] V) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[V | ℱ k] ω) atTop (𝓝 (V ω)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  let g (i : ℕ) (ω : Ω) := ‖V ω - d i‖
  have h₁ : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ μ[g i | ℱ k] ω) atTop (𝓝 (g i ω)) := by
    refine ae_all_iff.2 fun i ↦ Integrable.tendsto_ae_condExp (ℱ := ℱ) ?_ ?_
    · exact (hV.sub (integrable_const (d i))).norm
    · exact (hm.sub stronglyMeasurable_const).norm
  have h₂ : ∀ᵐ ω ∂μ, ∀ i k, ‖μ[V | ℱ k] ω - d i‖ ≤ μ[g i | ℱ k] ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ ?_
    have he := condExp_sub hV (integrable_const (d i)) (ℱ k)
    rw [condExp_const (ℱ.le k)] at he
    filter_upwards [he, norm_condExp_le (μ := μ) (m := ℱ k) (V - fun _ ↦ d i)] with ω heq hle
    rw [heq] at hle
    exact hle
  filter_upwards [h₁, h₂] with ω hlim hb
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := hd.exists_dist_lt (V ω) (half_pos hε)
  have hi' : g i ω < ε / 2 := by simpa only [g, dist_eq_norm] using hi
  filter_upwards [(hlim i).eventually (gt_mem_nhds hi')] with k hk
  have hk' : dist (μ[V | ℱ k] ω) (d i) < ε / 2 :=
    (dist_eq_norm _ _).trans_lt ((hb i k).trans_lt hk)
  exact lt_of_le_of_lt (dist_triangle_right _ _ (d i))
    ((add_lt_add hk' hi).trans_eq (add_halves ε))

theorem tendsto_ae_condExp (ℱ : Filtration ℕ m₀) (V : Ω → H) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[V | ℱ k] ω) atTop (𝓝 (μ[V | ⨆ k, ℱ k] ω)) := by
  have htop : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  have he : ∀ᵐ ω ∂μ, ∀ k, μ[μ[V | ⨆ j, ℱ j] | ℱ k] ω = μ[V | ℱ k] ω :=
    ae_all_iff.2 fun k ↦ condExp_condExp_of_le (le_iSup (fun j ↦ ℱ j) k) htop
  filter_upwards [he, tendsto_ae_condExp_of_terminal ℱ
    (integrable_condExp (μ := μ) (f := V) (m := ⨆ k, ℱ k)) stronglyMeasurable_condExp]
    with ω heq ht
  exact ht.congr heq

theorem tendsto_L1_condExp (ℱ : Filtration ℕ m₀) (hV : Integrable V μ) :
    Tendsto (fun k ↦ eLpNorm (μ[V | ℱ k] - μ[V | ⨆ j, ℱ j]) 1 μ) atTop (𝓝 0) := by
  have hui := uniformIntegrable_condExp ℱ hV
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (memLp_one_iff_integrable.2 integrable_condExp)
    hui.unifIntegrable (tendsto_ae_condExp ℱ V)

theorem terminal_condExp (ℱ : Filtration ℕ m₀) (Q : ℕ → Ω → H) (n : ℕ) (Θ : Ω → H)
    (hQ : ∀ k, Q (n + k) =ᵐ[μ] μ[V | ℱ k])
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Q (n + k) ω) atTop (𝓝 (Θ ω))) :
    Θ =ᵐ[μ] μ[V | ⨆ k, ℱ k] := by
  filter_upwards [ae_all_iff.2 hQ, hΘ, tendsto_ae_condExp (μ := μ) ℱ V] with ω he ht hu
  exact tendsto_nhds_unique (ht.congr he) hu

theorem feature_convergence (ℱ : Filtration ℕ m₀) (hV : Integrable V μ)
    (Q : ℕ → Ω → H) (n : ℕ) (hQ : ∀ k, Q (n + k) =ᵐ[μ] μ[V | ℱ k]) :
    UniformIntegrable (fun k ↦ Q (n + k)) 1 μ ∧
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ Q (n + k) ω) atTop (𝓝 (μ[V | ⨆ k, ℱ k] ω))) ∧
    Tendsto (fun k ↦ eLpNorm (Q (n + k) - μ[V | ⨆ j, ℱ j]) 1 μ) atTop (𝓝 0) := by
  refine ⟨(uniformIntegrable_condExp ℱ hV).ae_eq (fun k ↦ (hQ k).symm), ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hQ, tendsto_ae_condExp (μ := μ) ℱ V] with ω he ht
    exact ht.congr (fun k ↦ (he k).symm)
  · exact (tendsto_L1_condExp ℱ hV).congr fun k ↦
      eLpNorm_congr_ae ((hQ k).symm.sub EventuallyEq.rfl)

section ConvexOrder

variable {m : MeasurableSpace Ω} {ψ : H → ℝ} {K : ℝ≥0}

omit [NormedSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem integrable_lipschitz (hV : Integrable V μ) (hψ : LipschitzWith K ψ) :
    Integrable (ψ ∘ V) μ := by
  refine ((hV.norm.const_mul (K : ℝ)).add (integrable_const ‖ψ 0‖)).mono'
    (hψ.continuous.comp_aestronglyMeasurable hV.1) ?_
  filter_upwards with ω
  have h := hψ.dist_le_mul (V ω) 0
  rw [dist_eq_norm, dist_zero_right] at h
  exact (norm_le_norm_sub_add (ψ (V ω)) (ψ 0)).trans (add_le_add_left h _)

omit [TopologicalSpace.SeparableSpace H] in
theorem convex_order {U : Ω → H} (hm : m ≤ m₀) (hV : Integrable V μ)
    (hU : U =ᵐ[μ] μ[V | m]) (hc : ConvexOn ℝ Set.univ ψ) (hψ : LipschitzWith K ψ) :
    (∫ ω, ψ (U ω) ∂μ) ≤ ∫ ω, ψ (V ω) ∂μ := by
  have hi := integrable_lipschitz hV hψ
  have hj := hc.map_condExp_le_univ hm hψ.continuous.lowerSemicontinuous hV hi
  refine le_trans ?_ (integral_condExp (μ := μ) (f := ψ ∘ V) hm).le
  refine integral_mono_ae (integrable_lipschitz (integrable_condExp.congr hU.symm) hψ)
    integrable_condExp ?_
  filter_upwards [hU, hj] with ω hu h
  rw [hu]
  exact h

end ConvexOrder

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {X Y : Ω → G}

theorem scaled_convex_order {m : MeasurableSpace Ω} {ψ : G → ℝ} {K : ℝ≥0}
    (hm : m ≤ m₀) (hX : Integrable X μ) (hY : Y =ᵐ[μ] μ[X | m])
    (a : G) (n : ℕ) (hc : ConvexOn ℝ Set.univ ψ) (hψ : LipschitzWith K ψ) :
    (∫ ω, ψ (Real.sqrt n • (Y ω - a)) ∂μ) ≤ ∫ ω, ψ (Real.sqrt n • (X ω - a)) ∂μ :=
  convex_order hm ((hX.sub (integrable_const a)).smul (Real.sqrt n))
    (centered_condExp hm hX hY a (Real.sqrt n)) hc hψ

end CovarianceLoss.HilbertCoupling
