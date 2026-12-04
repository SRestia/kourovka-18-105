import WilsonAssembly

namespace Kourovka18105

/-- Only finitely many original coordinates are retained. Their images may be
deformed in a finite-dimensional power series ring with a different number of variables. -/
def DeformedUsable (p : ℕ) (s : Finset (Series p)) : Prop :=
  ∃ (n d : ℕ)
    (v : MvPowerSeries (Fin n) (ZMod p) →ₐ[ZMod p] MvPowerSeries (Fin d) (ZMod p))
    (l : List (Series p)) (h : List (MvPowerSeries (Fin d) (ZMod p))),
    (∀ x, x ∈ l ↔ x ∈ s) ∧ l.Nodup ∧ d = 1 + l.length + h.length ∧
      (Ideal.ofList (((MvPowerSeries.X 0 :: l).map (fun x ↦ v (project p n x))) ++ h)).radical =
        RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d) (R := ZMod p))

theorem deformedUsable_empty (p : ℕ) (hp : p.Prime) : DeformedUsable p ∅ := by
  obtain ⟨n,l,h,hl,hu,hn,hr⟩ := sopUsable_empty p hp
  refine ⟨n,n,AlgHom.id _ _,l,h,hl,hu,hn,?_⟩
  simpa using hr

/-- The radical of a parameter ideal protects the image of the anchor in the
target. Pulling this non-membership back protects its undeformed projection as well. -/
theorem deformedUsable_separates (p : ℕ) (hp : p.Prime) (s : Finset (Series p))
    (hs : DeformedUsable p s) :
    ∃ n, project p n (MvPowerSeries.X 0) ∉ Ideal.span (project p n '' (s : Set (Series p))) := by
  obtain ⟨n,d,v,l,h,hl,_,hn,hr⟩ := hs
  let u := fun x : Series p ↦ v (project p n x)
  have hlen : d = (l.map u ++ h).length + 1 := by
    simp [hn, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hkeep := anchor_survives_parameters p d hp (u (MvPowerSeries.X 0)) (l.map u ++ h)
    hlen (by simpa [u] using hr)
  refine ⟨n, fun hm ↦ hkeep ?_⟩
  have inclusion : (Ideal.span (project p n '' (s : Set (Series p)))).map v.toRingHom ≤
      Ideal.ofList (l.map u ++ h) := by
    rw [Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    apply Ideal.subset_span
    exact List.mem_append_left _ (List.mem_map_of_mem ((hl x).mpr hx))
  exact inclusion (Ideal.mem_map_of_mem _ hm)

open Classical in
/-- The sole remaining input is geometric extension within DeformedUsable.
The ordinal selection, anchor separation and generation of I modulo I² are proved. -/
theorem atPrime_of_deformed_extension (p : ℕ) (hp : p.Prime)
    (extend : ∀ (f : augIdeal p) (s : Finset (Series p)), DeformedUsable p s →
      {b : ℕ → ZMod p | ¬ DeformedUsable p (insert ((linearRelation p hp f b).val) s)}.Countable) :
    AtPrime p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let r (f : augIdeal p) (b : ℕ → ZMod p) := (linearRelation p hp f b).val
  obtain ⟨sel, hall⟩ := exists_good_series_relations (ZMod p) (augIdeal p : Set (Series p)) r
    (DeformedUsable p) (deformedUsable_empty p hp) extend
  apply atPrime_of_finite_projections p hp fun f ↦ ⟨linearSeries p (sel f), linearSeries_mem _ _⟩
  intro s hs
  exact deformedUsable_separates p hp s
    (good_on_finite_range (fun f ↦ r f (sel f)) (DeformedUsable p) hall s hs)

end Kourovka18105
