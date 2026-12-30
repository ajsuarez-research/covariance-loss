import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

open Set

namespace Agreement.Probability

theorem strictAntiOn_symmetric_window {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x)
    (hf : ∀ {x y : ℝ}, x ^ 2 < y ^ 2 → f y < f x)
    {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (fun x ↦ F (x + ρ) - F (x - ρ)) (Ici 0) := by
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hw : Continuous fun x ↦ F (x + ρ) - F (x - ρ) :=
    (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hw.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hd : HasDerivAt (fun x ↦ F (x + ρ) - F (x - ρ))
      (f (x + ρ) - f (x - ρ)) x :=
    ((hF (x + ρ)).comp_add_const x ρ).sub ((hF (x - ρ)).comp_sub_const x ρ)
  rw [hd.deriv]
  exact sub_neg.mpr (hf (by nlinarith))

end Agreement.Probability
