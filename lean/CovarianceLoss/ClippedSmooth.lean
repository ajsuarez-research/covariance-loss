import CovarianceLoss.ClippedDerivativeStep

open Set Filter Topology
open scoped Real

namespace CovarianceLoss.GaussianInterval.Clipped

inductive HeatTerm : (ℝ → ℝ → ℝ) → Prop
  | cdf (b : ℝ) : HeatTerm (fun t x => stdCDF (argument b t x))
  | gaussian {b : ℝ} {f} (hf : GaussianTerm b f) : HeatTerm f
  | sub {f g} (hf : HeatTerm f) (hg : HeatTerm g) : HeatTerm (fun t x => f t x - g t x)

variable {b : ℝ} {f : ℝ → ℝ → ℝ}

theorem continuousAt_argument (b : ℝ) {t x : ℝ} (ht : t < 1) :
    ContinuousAt (fun p : ℝ × ℝ => argument b p.1 p.2) (t,x) :=
  (continuousAt_snd.add continuousAt_const).div (continuousAt_const.sub continuousAt_fst).sqrt
    (Real.sqrt_pos.mpr (by linarith : 0 < 1-t)).ne'

theorem GaussianTerm.continuousAt (hf : GaussianTerm b f) {t x : ℝ} (ht : t < 1) :
    ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (t,x) := by
  have hs : 0 < 1-t := by linarith
  have h : ContinuousAt (fun p : ℝ × ℝ => inverseScale p.1) (t,x) :=
    (continuousAt_const.sub continuousAt_fst).sqrt.inv₀ (Real.sqrt_pos.mpr hs).ne'
  have ha := continuousAt_argument b (x := x) ht
  induction hf with
  | density => exact continuous_stdPDF.continuousAt.comp ha
  | scale r _ ih => exact continuousAt_const.mul ih
  | shift _ ih => exact ha.mul ih
  | inv _ ih => exact h.mul ih
  | add _ _ ih ig => exact ih.add ig

theorem HeatTerm.continuousAt (hf : HeatTerm f) {t x : ℝ} (ht : t < 1) :
    ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (t,x) := by
  induction hf with
  | cdf b => exact continuous_stdCDF.continuousAt.comp (continuousAt_argument b ht)
  | gaussian hf => exact hf.continuousAt ht
  | sub _ _ ih ig => exact ih.sub ig

theorem HeatTerm.uniform_bound (hf : HeatTerm f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ t x : ℝ, t ≤ 1-ε → |f t x| ≤ C := by
  induction hf with
  | cdf b =>
    refine ⟨1, fun t x _ => ?_⟩
    rw [abs_of_pos (stdCDF_pos _)]
    exact (stdCDF_lt_one _).le
  | gaussian hf =>
    obtain ⟨C,hC⟩ := hf.weighted_bound he 0
    exact ⟨C, fun t x ht => by simpa only [pow_zero, one_mul] using hC t x ht⟩
  | sub _ _ ih ig =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ig
    exact ⟨C+D, fun t x ht => (abs_sub _ _).trans (add_le_add (hC t x ht) (hD t x ht))⟩

theorem HeatTerm.partial_deriv (hf : HeatTerm f) (d : Axis) :
    ∃ g, HeatTerm g ∧ HasPartial d f g := by
  induction hf with
  | cdf b =>
    cases d with
    | time =>
      refine ⟨_, .gaussian ((GaussianTerm.density (b := b)).shift.inv.inv.scale (1/2)), ?_⟩
      intro t x ht
      refine ((hasDerivAt_stdCDF _).comp t (argument_time ht b x)).congr_deriv ?_
      ring
    | space =>
      refine ⟨_, .gaussian (GaussianTerm.density (b := b)).inv, ?_⟩
      intro t x ht
      refine ((hasDerivAt_stdCDF _).comp x (argument_space t b x)).congr_deriv ?_
      ring
  | gaussian hf =>
    cases d with
    | time =>
      obtain ⟨g,hg,hd⟩ := hf.time_deriv
      exact ⟨g,.gaussian hg,hd⟩
    | space =>
      obtain ⟨g,hg,hd⟩ := hf.space_deriv
      exact ⟨g,.gaussian hg,hd⟩
  | sub _ _ ih ig =>
    obtain ⟨g,hg,hd⟩ := ih
    obtain ⟨k,hk,he⟩ := ig
    refine ⟨_, hg.sub hk, ?_⟩
    intro t x ht
    cases d <;> exact (hd t x ht).fun_sub (he t x ht)

theorem heat_first_partial (c : ℝ) (d : Axis) :
    ∃ f, HeatTerm f ∧ HasPartial d (fun t => heat c (1-t)) f := by
  cases d with
  | space =>
    refine ⟨_, (HeatTerm.cdf c).sub (.cdf (-c)), ?_⟩
    intro t x ht
    exact hasDerivAt_heat c (by linarith : 0 < 1-t) x
  | time =>
    refine ⟨_, (HeatTerm.gaussian ((GaussianTerm.density (b := c)).inv.scale (-1/2))).sub
      (.gaussian ((GaussianTerm.density (b := -c)).inv.scale (-1/2))), ?_⟩
    intro t x ht
    refine ((heat_equation c (by linarith : 0 < 1-t) x).comp t
      ((hasDerivAt_id' t).const_sub 1)).congr_deriv ?_
    simp only [curvature, heatDensity, inverseScale, argument, sub_eq_add_neg]
    ring

theorem heat_mixed_partials (c : ℝ) (d : Axis) (ds : List Axis) :
    ∃ f, HasPartials (d :: ds) (fun t => heat c (1-t)) f ∧
      (∀ t x : ℝ, t < 1 → ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (t,x)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t x : ℝ, t ≤ 1-ε → |f t x| ≤ C := by
  have h (l : List Axis) {F : ℝ → ℝ → ℝ} (hF : HeatTerm F) :
      ∃ f, HeatTerm f ∧ HasPartials l F f := by
    induction l generalizing F with
    | nil => exact ⟨F,hF,rfl⟩
    | cons a l ih =>
      obtain ⟨g,hg,hd⟩ := hF.partial_deriv a
      obtain ⟨f,hf,hp⟩ := ih hg
      exact ⟨f,hf,g,hd,hp⟩
  obtain ⟨g,hg,hd⟩ := heat_first_partial c d
  obtain ⟨f,hf,hp⟩ := h ds hg
  exact ⟨f, ⟨g,hd,hp⟩, fun _ _ ht => hf.continuousAt ht, fun _ he => hf.uniform_bound he⟩

end CovarianceLoss.GaussianInterval.Clipped
