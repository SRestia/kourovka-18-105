import WilsonDeformedExtension
import WilsonLinearSubst

namespace Kourovka18105

/-- The affirmative answer to Wilson's Kourovka Notebook problem 18.105,
for the full ring of arbitrary coefficient families and abstract ideal powers. -/
theorem wilson_solution : Statement := by
  intro p hp
  apply atPrime_of_deformed_extension p hp
  intro f s hs
  exact (deformed_extension_of_linear_slice p hp
    (fun n ↦ ⟨tailRename p n, linearHead p n, tailRename_X p n,
      parameterSlice_linearSeries p n⟩) f s hs).countable

#print axioms wilson_solution

end Kourovka18105
