import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.MvPowerSeries.Basic

/-! Transfinite selection with countably many exceptions per finite history. -/

namespace Kourovka18105

open Cardinal Set
open scoped Cardinal

universe u

/-- No regularity hypothesis on the cardinal of candidates is needed. -/
theorem choose_away_from_countable {A B : Type u}
    (hA : #A < #B) (hB : ℵ₀ < #B)
    (bad : List A → Set B) (small : ∀ t, (bad t).Countable) :
    ∃ b : B, ∀ t, b ∉ bad t := by
  classical
  have hlist : #(List A) < #B :=
    (mk_list_le_max A).trans_lt (max_lt hB hA)
  have hsmall : #(⋃ t, bad t) < #B := calc
    #(⋃ t, bad t) ≤ #(List A) * ⨆ t, #(bad t) := mk_iUnion_le bad
    _ ≤ #(List A) * ℵ₀ := by
      gcongr
      exact ciSup_le' fun t => le_aleph0_iff_set_countable.mpr (small t)
    _ ≤ max #(List A) ℵ₀ := mul_le_max_of_aleph0_le_right le_rfl
    _ < #B := max_lt hlist hB
  by_contra! hall
  have heq : (⋃ t, bad t) = Set.univ :=
    Set.eq_univ_of_forall fun b => Set.mem_iUnion.mpr (hall b)
  simp [heq] at hsmall

/-- At stage i, avoid the forbidden set for every finite list of earlier stages,
using the choices already made at those stages. The lists can be empty or repeated. -/
theorem exists_avoiding_history {A B : Type u} [LinearOrder A] [WellFoundedLT A]
    (past : ∀ i : A, #(Set.Iio i) < #B) (space : ℵ₀ < #B)
    (bad : A → List (A × B) → Set B) (small : ∀ i t, (bad i t).Countable) :
    ∃ sel : A → B, ∀ i (t : List (Set.Iio i)),
      sel i ∉ bad i (t.map fun j => (j.1, sel j.1)) := by
  classical
  let stage (i : A) (prev : (j : A) → j < i → B) (t : List (Set.Iio i)) :=
    bad i (t.map fun j => (j.1, prev j.1 j.2))
  have avail (i : A) (prev : (j : A) → j < i → B) :
      ∃ b : B, ∀ t, b ∉ stage i prev t :=
    choose_away_from_countable (past i) space _ fun t => small i _
  let step (i : A) (prev : (j : A) → j < i → B) := (avail i prev).choose
  let sel := wellFounded_lt.fix step
  refine ⟨sel, ?_⟩
  intro i t
  have heq : sel i = step i (fun j _ => sel j) := wellFounded_lt.fix_eq step i
  exact heq ▸ (avail i (fun j _ => sel j)).choose_spec t

/-- The initial ordinal of any cardinal supplies a well order with small proper
initial segments, including at a singular cardinal. -/
theorem exists_avoiding_initial {B : Type u} (κ : Cardinal.{u}) (hκ : κ ≤ #B)
    (space : ℵ₀ < #B) (bad : κ.ord.ToType → List (κ.ord.ToType × B) → Set B)
    (small : ∀ i t, (bad i t).Countable) :
    ∃ sel : κ.ord.ToType → B, ∀ i (t : List (Set.Iio i)),
      sel i ∉ bad i (t.map fun j => (j.1, sel j.1)) := by
  apply exists_avoiding_history _ space bad small
  intro i
  have h : #(Set.Iio i) < κ := by simpa using mk_Iio_lt i
  exact h.trans_le hκ

/-- When each good history excludes countably many extensions, a choice for
every input makes every finite set of inputs good in some order. The given
operation appends the latest relation on the left of the list. -/
theorem exists_good_ordering {A B R : Type u} [DecidableEq A]
    (size : #A ≤ #B) (space : ℵ₀ < #B) (rel : A → B → R) (good : List R → Prop)
    (empty : good []) (extend : ∀ (i : A) (l : List R), good l →
      {b : B | ¬ good (rel i b :: l)}.Countable) :
    ∃ sel : A → B, ∀ s : Finset A, ∃ l : List A, l.toFinset = s ∧ l.Nodup ∧
      good (l.map fun i => rel i (sel i)) := by
  classical
  let O := (#A).ord.ToType
  let e : O ≃ A := (Cardinal.eq.mp (mk_ord_toType (#A))).some
  let vals (t : List (O × B)) := t.map fun (i, b) => rel (e i) b
  let bad (i : O) (t : List (O × B)) : Set B :=
    if good (vals t) then {b | ¬good (rel (e i) b :: vals t)} else ∅
  have hbad (i : O) (t : List (O × B)) : (bad i t).Countable := by
    dsimp only [bad]
    split_ifs with h
    · exact extend _ _ h
    · exact Set.countable_empty
  obtain ⟨sel, avoids⟩ := exists_avoiding_initial (#A) size space bad hbad
  let val (i : O) := rel (e i) (sel i)
  have valid (l : List O) (hl : l.Pairwise (· > ·)) : good (l.map val) := by
    induction l with
    | nil => exact empty
    | cons i l ih =>
      have hlt := List.pairwise_cons.mp hl
      have tail := ih hlt.2
      let earlier : List (Set.Iio i) := l.attachWith (· ∈ Set.Iio i) hlt.1
      have h := avoids i earlier
      have hid : vals (earlier.map fun j => (j.1, sel j.1)) = l.map val := by
        simp [earlier, vals, val, List.map_map, Function.comp_def]
        exact congrArg (List.map val) (List.unattach_attachWith
          (p := (· ∈ Set.Iio i)) (l := l) (H := hlt.1))
      dsimp only [bad] at h
      rw [hid, if_pos tail] at h
      exact Classical.byContradiction h
  refine ⟨fun i => sel (e.symm i), ?_⟩
  intro s
  let l := (s.map e.symm.toEmbedding).sort (· ≥ ·)
  have hsort : l.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
  refine ⟨l.map e, ?_, ?_, ?_⟩
  · ext x
    simp [l]
    exact ⟨fun ⟨j, hj, he⟩ => he ▸ hj,
      fun hx => ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩
  · exact (Finset.sort_nodup _ _).map e.injective
  · simpa [val, List.map_map, Function.comp_def] using valid l hsort

/-- Unordered formulation for ideals generated by finite sets of relations. -/
theorem exists_good_finite_images {A B R : Type u} [DecidableEq A] [DecidableEq R]
    (size : #A ≤ #B) (space : ℵ₀ < #B) (rel : A → B → R) (good : Finset R → Prop)
    (empty : good ∅) (extend : ∀ (i : A) (s : Finset R), good s →
      {b : B | ¬ good (insert (rel i b) s)}.Countable) :
    ∃ sel : A → B, ∀ s : Finset A, good (s.image fun i => rel i (sel i)) := by
  classical
  obtain ⟨sel, h⟩ := exists_good_ordering size space rel (fun l => good l.toFinset) empty
    (fun i l hl => by simpa using extend i l.toFinset hl)
  refine ⟨sel, ?_⟩
  intro s
  obtain ⟨l, rfl, _, hl⟩ := h s
  have heq : (l.map fun i => rel i (sel i)).toFinset =
      l.toFinset.image (fun i => rel i (sel i)) := by
    ext x
    simp
  exact heq ▸ hl

/-- The actual inputs may be any subset of the full coefficient ring, while the
candidates are all countably indexed coefficient sequences (the linear forms). -/
theorem full_series_candidate_cardinals (k : Type) [Nontrivial k]
    (S : Set (MvPowerSeries ℕ k)) :
    #S ≤ #(ℕ → k) ∧ ℵ₀ < #(ℕ → k) := by
  have hk : 1 < #k := one_lt_iff_nontrivial.mpr inferInstance
  constructor
  · refine (mk_set_le S).trans ?_
    change #((ℕ →₀ ℕ) → k) ≤ #(ℕ → k)
    simpa only [mk_arrow, lift_id, mk_nat] using
      power_le_power_left (ne_of_gt (lt_trans zero_lt_one hk))
        (mk_le_aleph0 (α := ℕ →₀ ℕ))
  · simpa only [mk_arrow, lift_id, mk_nat] using cantor' ℵ₀ hk

/-- Specialization of the recursion to the full series and linear-form index
types. Even finite witness rings need only provide a countability bound. -/
theorem exists_good_series_relations (k : Type) [Nontrivial k]
    (S : Set (MvPowerSeries ℕ k)) {R : Type} [DecidableEq S] [DecidableEq R]
    (rel : S → (ℕ → k) → R) (good : Finset R → Prop)
    (empty : good ∅) (extend : ∀ i s, good s →
      {b : ℕ → k | ¬good (insert (rel i b) s)}.Countable) :
    ∃ sel : S → (ℕ → k), ∀ s : Finset S, good (s.image fun i => rel i (sel i)) := by
  obtain ⟨size, space⟩ := full_series_candidate_cardinals k S
  exact exists_good_finite_images size space rel good empty extend

/-- Translate an index-based certificate into the finite subsets of the range
used by the ideal-span criterion. Repeated relation values cause no problem. -/
theorem good_on_finite_range {A R : Type u} [DecidableEq R]
    (f : A → R) (good : Finset R → Prop) (all : ∀ s : Finset A, good (s.image f))
    (t : Finset R) (ht : (t : Set R) ⊆ Set.range f) : good t := by
  classical
  suffices h : ∃ s : Finset A, s.image f = t by
    obtain ⟨s, rfl⟩ := h
    exact all s
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, rfl⟩
  | insert r t hr ih =>
    obtain ⟨a, ha⟩ := ht (Finset.mem_insert_self r t)
    obtain ⟨s, hs⟩ := ih (fun _ hx => ht (Finset.mem_insert_of_mem hx))
    exact ⟨insert a s, by simp [hs, ha]⟩

#print axioms choose_away_from_countable
#print axioms exists_avoiding_history
#print axioms exists_avoiding_initial
#print axioms exists_good_ordering
#print axioms exists_good_finite_images
#print axioms full_series_candidate_cardinals
#print axioms exists_good_series_relations
#print axioms good_on_finite_range

end Kourovka18105
