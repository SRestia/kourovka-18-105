import WilsonRecursion
import WilsonStatement
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Assembly of the transfinite argument in Wilson's original ring. -/

namespace Kourovka18105

open Cardinal Set
open scoped Cardinal

/-- The linear form with the given sequence of coefficients, including
arbitrarily many nonzero coefficients in total degree one. -/
noncomputable def linearSeries (p : ℕ) (b : ℕ → ZMod p) : Series p :=
  fun d => if d.sum (fun _ n => n) = 1 then d.sum (fun i n => n • b i) else 0

@[simp] theorem linearSeries_coeff_single (p : ℕ) (b : ℕ → ZMod p) (i : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (linearSeries p b) = b i := by
  simp [MvPowerSeries.coeff_apply, linearSeries]

@[simp] theorem linearSeries_mem (p : ℕ) (b : ℕ → ZMod p) :
    linearSeries p b ∈ augIdeal p := by
  change linearSeries p b 0 = 0
  simp [linearSeries]

noncomputable def linearRelation (p : ℕ) (hp : p.Prime) (f : augIdeal p) (b : ℕ → ZMod p) :
    augIdeal p :=
  ⟨f.val - linearSeries p b ^ p, (augIdeal p).sub_mem f.property
    (Ideal.pow_le_self hp.ne_zero (Ideal.pow_mem_pow (linearSeries_mem p b) p))⟩

/-- The protected element is the last member, so a witness implies that it
survives in the quotient by the unprotected members of the projected list. -/
def SliceUsable (p : ℕ) (l : List (augIdeal p)) : Prop :=
  ∃ n : ℕ, RingTheory.Sequence.IsRegular (MvPowerSeries (Fin n) (ZMod p))
    (l.map (fun x => project p n x.val) ++ [project p n (MvPowerSeries.X 0)])

theorem sliceUsable_nil (p : ℕ) (hp : p.Prime) : SliceUsable p [] := by
  let : Fact p.Prime := ⟨hp⟩
  let v : MvPowerSeries (Fin 1) (ZMod p) := MvPowerSeries.X 0
  have hx : project p 1 (MvPowerSeries.X 0) = v :=
    MvPowerSeries.killCompl_X (e := Fin.valEmbedding (n := 1)) (0 : Fin 1)
  have hn : v ≠ 0 := by
    intro h
    have hcoeff := congrArg (MvPowerSeries.coeff (R := ZMod p)
      (Finsupp.single (0 : Fin 1) 1)) h
    simp [v] at hcoeff
  refine ⟨1, ?_⟩
  simp only [List.map_nil, List.nil_append, hx]
  constructor
  · apply (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro x hx
    exact (mul_eq_zero.mp hx).resolve_left hn
  · intro ht
    have hunit : IsUnit v := Ideal.span_singleton_eq_top.mp
      (by simpa [Ideal.ofList_singleton, Ideal.smul_eq_mul] using ht.symm)
    have hc := MvPowerSeries.isUnit_constantCoeff _ hunit
    simp [v] at hc

/-- A single extension lemma on finite-variable polynomial slices implies
Wilson's assertion at p. No enumerations or infinite choices occur as premises. -/
theorem atPrime_of_slice_extension (p : ℕ) (hp : p.Prime)
    (extend : ∀ (f : augIdeal p) (l : List (augIdeal p)), SliceUsable p l →
      {b : ℕ → ZMod p | ¬ SliceUsable p (linearRelation p hp f b :: l)}.Countable) :
    AtPrime p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨size, space⟩ := full_series_candidate_cardinals (ZMod p)
    (augIdeal p : Set (Series p))
  obtain ⟨sel, all⟩ := exists_good_ordering size space (linearRelation p hp)
    (SliceUsable p) (sliceUsable_nil p hp) extend
  let z (f : augIdeal p) : augIdeal p := ⟨linearSeries p (sel f), linearSeries_mem _ _⟩
  let r (f : augIdeal p) : Series p := f.val - (z f).val ^ p
  let separated (s : Finset (Series p)) : Prop := ∃ n, project p n (MvPowerSeries.X 0) ∉
    Ideal.span (project p n '' (s : Set (Series p)))
  apply atPrime_of_finite_projections p hp z
  apply good_on_finite_range r separated
  intro s
  obtain ⟨l, hl, _, n, regular⟩ := all s
  refine ⟨n, ?_⟩
  have hn := not_mem_of_regular_append regular
  have heq : (project p n '' ((s.image r : Finset _) : Set _)) =
      {y | y ∈ (l.map fun i => linearRelation p hp i (sel i)).map
        (fun x => project p n x.val)} := by
    ext x
    simp [← hl, r, z, linearRelation, List.map_map, Function.comp_def]
  rw [heq]
  exact hn

/-- The remaining premise quantifies precisely over the primes and finite lists. -/
theorem statement_of_slice_extension
    (extend : ∀ (p : ℕ) (hp : p.Prime) (f : augIdeal p) (l : List (augIdeal p)),
      SliceUsable p l → {b : ℕ → ZMod p | ¬ SliceUsable p (linearRelation p hp f b :: l)}.Finite) :
    Statement :=
  fun p hp => atPrime_of_slice_extension p hp fun f l hl => (extend p hp f l hl).countable

/-- A finite set of relations completed by auxiliary parameters at some
finite-variable projection. The constant-coefficient kernel is the maximal
ideal over a field. The anchor is included among the n parameters. -/
def SopUsable (p : ℕ) (s : Finset (Series p)) : Prop :=
  ∃ (n : ℕ) (l : List (Series p)) (h : List (MvPowerSeries (Fin n) (ZMod p))),
    (∀ x, x ∈ l ↔ x ∈ s) ∧ l.Nodup ∧ n = 1 + l.length + h.length ∧
    (Ideal.ofList (project p n (MvPowerSeries.X 0) :: (l.map (project p n) ++ h))).radical =
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ZMod p))

theorem sopUsable_empty (p : ℕ) (hp : p.Prime) : SopUsable p ∅ := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨1, [], [], by simp, by simp, rfl, ?_⟩
  let c := MvPowerSeries.constantCoeff (σ := Fin 1) (R := ZMod p)
  have hx : project p 1 (MvPowerSeries.X 0) =
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) (ZMod p)) :=
    MvPowerSeries.killCompl_X (e := Fin.valEmbedding (n := 1)) (0 : Fin 1)
  have principal : Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) (ZMod p))} =
      RingHom.ker c := by
    ext g
    rw [Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff]
    constructor
    · intro hz
      exact hz 0 rfl
    · intro hz m hm
      have heq : m = 0 := by
        apply Finsupp.ext
        intro j
        rw [Subsingleton.elim j (0 : Fin 1)]
        exact hm
      exact heq ▸ hz
  simp only [List.map_nil, List.nil_append, hx, Ideal.ofList_singleton, principal]
  exact (RingHom.ker_isPrime c).isRadical.radical

/-- The parameter-ideal deletion lemma used as an interface for the Krull
height calculation on finite-variable rings. -/
def SopDeletesAnchor (p : ℕ) : Prop :=
  ∀ (n : ℕ) (a : MvPowerSeries (Fin n) (ZMod p)) (xs : List (MvPowerSeries (Fin n) (ZMod p))),
    n = xs.length + 1 → (Ideal.ofList (a :: xs)).radical =
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ZMod p)) →
    a ∉ Ideal.ofList xs

theorem sopUsable_separates (p : ℕ) (delete : SopDeletesAnchor p)
    (s : Finset (Series p)) (hs : SopUsable p s) :
    ∃ n, project p n (MvPowerSeries.X 0) ∉
      Ideal.span (project p n '' (s : Set (Series p))) := by
  obtain ⟨n, l, h, hl, _, hlen, hrad⟩ := hs
  have hcount : n = (l.map (project p n) ++ h).length + 1 := by
    simp [hlen, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  refine ⟨n, ?_⟩
  intro hmem
  apply delete n _ _ hcount hrad
  apply (Ideal.span_le.mpr ?_ : Ideal.span (project p n '' (s : Set (Series p))) ≤
    Ideal.ofList (l.map (project p n) ++ h)) hmem
  rintro _ ⟨x, hx, rfl⟩
  apply Ideal.subset_span
  exact List.mem_append_left _ (List.mem_map_of_mem ((hl x).mpr hx))

open Classical in
/-- Unordered parameter witnesses and the cardinal selection imply the original
question. The two geometric inputs concern only finite lists of parameters. -/
theorem atPrime_of_sop_extension (p : ℕ) (hp : p.Prime) (delete : SopDeletesAnchor p)
    (extend : ∀ (f : augIdeal p) (s : Finset (Series p)), SopUsable p s →
      {b : ℕ → ZMod p | ¬ SopUsable p
        (insert ((linearRelation p hp f b).val) s)}.Countable) : AtPrime p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let r (f : augIdeal p) (b : ℕ → ZMod p) := (linearRelation p hp f b).val
  have ⟨sel, hall⟩ := exists_good_series_relations (ZMod p) (augIdeal p : Set (Series p)) r
    (SopUsable p) (sopUsable_empty p hp) extend
  apply atPrime_of_finite_projections p hp fun f => ⟨linearSeries p (sel f), linearSeries_mem _ _⟩
  intro s hs
  exact sopUsable_separates p delete s (good_on_finite_range (fun f => r f (sel f))
    (SopUsable p) hall s hs)

#print axioms linearSeries_coeff_single
#print axioms sliceUsable_nil
#print axioms atPrime_of_slice_extension
#print axioms statement_of_slice_extension
#print axioms sopUsable_empty
#print axioms sopUsable_separates
#print axioms atPrime_of_sop_extension

end Kourovka18105
