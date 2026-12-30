import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.ENNReal.Real

open scoped ENNReal

namespace Agreement.Probability

theorem edist_sq_eq_ofReal {H : Type*} [NormedAddCommGroup H] (x y : H) :
    edist x y ^ 2 = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]

end Agreement.Probability
