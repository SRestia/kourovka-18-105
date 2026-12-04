import WilsonAssembly
import WilsonFiniteSlices
import Mathlib.RingTheory.PowerSeries.PiTopology

namespace Kourovka18105

open FiniteSlices
open scoped BigOperators MvPowerSeries.WithPiTopology

noncomputable def linearHead (p n : ℕ) (c : Fin n → ZMod p) :
    MvPowerSeries (Fin n ⊕ Unit) (ZMod p) :=
  ∑ i, c i • MvPowerSeries.X (Sum.inl i)

noncomputable def tailRename (p n : ℕ) :
    PowerSeries (ZMod p) →+* MvPowerSeries (Fin n ⊕ Unit) (ZMod p) :=
  (MvPowerSeries.rename (Sum.inr : Unit → Fin n ⊕ Unit)).toRingHom

@[simp] theorem tailRename_X (p n : ℕ) :
    tailRename p n PowerSeries.X = MvPowerSeries.X (.inr ()) := by
  change MvPowerSeries.rename _ (MvPowerSeries.X ()) = _
  simp

private theorem linear_hasSum (p : ℕ) [UniformSpace (ZMod p)] [DiscreteUniformity (ZMod p)]
    (b : ℕ → ZMod p) :
    HasSum (fun i => b i • (MvPowerSeries.X i : Series p)) (linearSeries p b) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  by_cases h : ∃ i, d = Finsupp.single i 1
  · obtain ⟨j, rfl⟩ := h
    convert hasSum_single j (f := fun i => MvPowerSeries.coeff (Finsupp.single j 1)
      (b i • (MvPowerSeries.X i : Series p))) ?_ using 1
    · simp
    · intro i hi
      simp [MvPowerSeries.coeff_index_single_X, Ne.symm hi]
  · have hz : ∀ i, MvPowerSeries.coeff d (b i • (MvPowerSeries.X i : Series p)) = 0 := by
      intro i
      have hne : d ≠ Finsupp.single i 1 := fun he => h ⟨i, he⟩
      simp [MvPowerSeries.coeff_X, hne]
    simp only [hz, MvPowerSeries.coeff_apply, linearSeries,
      if_neg (mt (Finsupp.sum_eq_one_iff d).mp h)]
    exact hasSum_zero

private theorem tail_hasSum (p n : ℕ) [UniformSpace (ZMod p)] [DiscreteUniformity (ZMod p)]
    (b : ℕ → ZMod p) :
    HasSum (fun i : ℕ => b (n+i) • ((PowerSeries.X : PowerSeries (ZMod p)) ^ (i+1)))
      (tailSeries (ZMod p) n b) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  cases d with
  | zero => simp [PowerSeries.coeff_X_pow, tailSeries]
  | succ j =>
    convert hasSum_single j (f := fun i => PowerSeries.coeff (j+1)
      (b (n+i) • ((PowerSeries.X : PowerSeries (ZMod p)) ^ (i+1)))) ?_ using 1
    · simp [tailSeries]
    · intro i hi
      simp [PowerSeries.coeff_X_pow, Ne.symm hi]

set_option maxHeartbeats 1200000 in
/-- Exact head and tail evaluation in the full ring before any old finite
homomorphism is applied. Composing with that homomorphism is unrestricted. -/
theorem parameterSlice_linearSeries (p n : ℕ) (b : ℕ → ZMod p) :
    parameterSlice (ZMod p) n (linearSeries p b) =
      linearHead p n (fun i => b i) + tailRename p n (tailSeries (ZMod p) n b) := by
  classical
  let : UniformSpace (ZMod p) := ⊥
  let D := parameterSlice (ZMod p) n
  let E := MvPowerSeries.rename (R := ZMod p) (Sum.inr : Unit → Fin n ⊕ Unit)
  let u (i : ℕ) := b i • (MvPowerSeries.X i : Series p)
  let v (i : ℕ) := b (n+i) • ((PowerSeries.X : PowerSeries (ZMod p)) ^ (i+1))
  have hu : HasSum u (linearSeries p b) := linear_hasSum p b
  have hv : HasSum v (tailSeries (ZMod p) n b) := tail_hasSum p n b
  have sD : Summable (fun i => D (u i)) := by
    simpa only [D, parameterSlice, MvPowerSeries.coe_substAlgHom] using
      (MvPowerSeries.summable_subst hu.summable (sliceCoordinates_hasSubst (ZMod p) n))
  have eqD : D (linearSeries p b) = ∑' i, D (u i) := by
    rw [← hu.tsum_eq]
    simpa only [D, parameterSlice, MvPowerSeries.coe_substAlgHom] using
      (MvPowerSeries.subst_tsum hu.summable (sliceCoordinates_hasSubst (ZMod p) n))
  have eqE : E (tailSeries (ZMod p) n b) = ∑' i, E (v i) := by
    rw [← hv.tsum_eq]
    simp only [E, MvPowerSeries.rename_eq_subst]
    exact MvPowerSeries.subst_tsum hv.summable (MvPowerSeries.HasSubst.X_comp _)
  change D _ = _ + E _
  rw [eqD, eqE, ← sD.sum_add_tsum_nat_add n]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [D, u, sliceCoordinates, i.isLt]
  · apply tsum_congr
    intro i
    simp [D, E, u, v, sliceCoordinates, Nat.add_comm, PowerSeries.X]

#print axioms parameterSlice_linearSeries

end Kourovka18105
