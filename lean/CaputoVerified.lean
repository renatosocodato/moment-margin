import CaputoMomentAssembly
import CaputoUniformLink

/-! Analytic sample enclosures and the uniform-grid determinant bracket. -/

open Set BoundaryRealization CaputoRational
open CaputoMomentAssembly CaputoUniformLink

namespace CaputoVerified

noncomputable section

/-- The five evaluations of exp(j) erfc(√j), where erfc is defined by the
Gaussian integral. The positive-time Caputo readings are one minus these. -/
def moments : Five ℝ :=
  ⟨caputoSample 1, caputoSample 2, caputoSample 3, caputoSample 4, caputoSample 5⟩

/-- The exact analytic samples give the manuscript's open interval for
half the least positive uniform-grid Hankel singularity. -/
theorem analytic_half_radius :
    ∃ r : ℝ,
      IsLeast {t : ℝ | 0 < t ∧
        (hankel 3 (SharpBoundary.moments (n := 2) (freeReadings moments) t)).det = 0} r ∧
      (2375392080 / 10000000000000 : ℝ) < r/2 ∧
      r/2 < (23753920805 / 100000000000000 : ℝ) := by
  obtain ⟨r, hl, hu, hleast⟩ := first_uniform_singularity moments caputo_moment_box
  exact ⟨r, hleast, half_distance_bracket ⟨hl, hu⟩⟩

#print axioms analytic_half_radius

end
end CaputoVerified
