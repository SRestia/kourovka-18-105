import WilsonDeformedAssembly
import WilsonSopExtension

/-! Finite exceptions for inserting a relation into the actual unordered family. -/

namespace Kourovka18105

open FiniteSlices

open Classical in
theorem deformed_extension_of_linear_slice (p : ℕ) (hp : p.Prime)
    (shape : ∀ n : ℕ, ∃
      (φ : PowerSeries (ZMod p) →+* MvPowerSeries (Fin n ⊕ Unit) (ZMod p))
      (head : (Fin n → ZMod p) → MvPowerSeries (Fin n ⊕ Unit) (ZMod p)),
      φ PowerSeries.X = MvPowerSeries.X (.inr ()) ∧ ∀ b : ℕ → ZMod p,
        parameterSlice _ n (linearSeries p b) =
          head (fun i ↦ b i) + φ (tailSeries (ZMod p) n b))
    (f : augIdeal p) (s : Finset (Series p)) (hs : DeformedUsable p s) :
    {b : ℕ → ZMod p | ¬ DeformedUsable p (insert (linearRelation p hp f b).val s)}.Finite := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, d, v, l, aux, hl, hnodup, hdim, hrad⟩ := hs
  obtain ⟨φ, head, hφ, hshape⟩ := shape n
  have hzero (b : ℕ → ZMod p) : MvPowerSeries.constantCoeff (f.val - linearSeries p b ^ p) = 0 :=
    (linearRelation p hp f b).property
  have hfull := finite_bad_for_head_tail_witness p n d v (MvPowerSeries.X 0) f.val l aux
    (linearSeries p) φ head hφ hshape hzero
    (hrad.trans (ker_constantCoeff_eq_maximalIdeal _ _))
  apply hfull.subset
  intro b hb hw
  apply hb
  let g := (linearRelation p hp f b).val
  by_cases hg : g ∈ s
  · change DeformedUsable p (insert g s)
    rw [Finset.insert_eq_of_mem hg]
    exact ⟨n, d, v, l, aux, hl, hnodup, hdim, hrad⟩
  · obtain ⟨N, v', aux', hlen, hpar⟩ := hw
    refine ⟨N, d+1, v', g :: l, aux', ?_, ?_, ?_, ?_⟩
    · intro x
      simp [hl, g]
    · exact List.nodup_cons.mpr ⟨fun h ↦ hg ((hl g).mp h), hnodup⟩
    · simp only [List.length_cons]
      omega
    · exact hpar.trans (ker_constantCoeff_eq_maximalIdeal _ _).symm

end Kourovka18105
