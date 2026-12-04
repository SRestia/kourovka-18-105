import WilsonFiniteSlices
import WilsonRadicalGlue

/-! Extension of a parameter witness by a relation with a chosen linear p-th power. -/

namespace Kourovka18105

open FiniteSlices

/-- A homomorphism between local k-algebras is local whenever the target has
a k-valued augmentation. This uses the surjective composite with that augmentation. -/
theorem maps_to_maximal_of_split_residue {k R T : Type*} [Field k] [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] [Algebra k R] [Algebra k T] (v : R →ₐ[k] T)
    (ε : T →ₐ[k] k) {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) :
    v x ∈ IsLocalRing.maximalIdeal T := by
  have h1 : Function.Surjective ε := fun y ↦ ⟨algebraMap k T y, by simp⟩
  have h2 : Function.Surjective (ε.comp v) := fun y ↦ ⟨algebraMap k R y, by simp⟩
  rw [← IsLocalRing.ker_eq_maximalIdeal (ε.comp v).toRingHom h2] at hx
  rw [← IsLocalRing.ker_eq_maximalIdeal ε.toRingHom h1]
  exact hx

theorem deformed_image_mem_maximal {k σ τ : Type*} [Field k]
    (D : MvPowerSeries σ k →ₐ[k] PowerSeries (MvPowerSeries τ k))
    {x : MvPowerSeries σ k} (hx : MvPowerSeries.constantCoeff x = 0) :
    D x ∈ IsLocalRing.maximalIdeal (PowerSeries (MvPowerSeries τ k)) := by
  let ε : PowerSeries (MvPowerSeries τ k) →ₐ[k] k :=
    { toRingHom := MvPowerSeries.constantCoeff.comp PowerSeries.constantCoeff
      commutes' := by
        intro a
        change MvPowerSeries.constantCoeff (PowerSeries.constantCoeff
          (PowerSeries.C (MvPowerSeries.C (σ := τ) a))) = a
        simp }
  apply maps_to_maximal_of_split_residue D ε
  intro hu
  simpa [hx] using MvPowerSeries.isUnit_constantCoeff x hu

/-- Transport a finite parameter list along a change of presentation of the target ring. -/
theorem map_parameter_list_of_ringEquiv {T V : Type*} [CommRing T] [IsLocalRing T]
    [CommRing V] [IsLocalRing V] (e : T ≃+* V) (l : List T)
    (h : (Ideal.ofList l).radical = IsLocalRing.maximalIdeal T) :
    (Ideal.ofList (l.map e)).radical = IsLocalRing.maximalIdeal V := by
  have hker : RingHom.ker e.toRingHom ≤ Ideal.ofList l := by
    intro x hx
    have hzero : e x = 0 := hx
    have hx0 : x = 0 := e.injective (hzero.trans (map_zero e).symm)
    simp [hx0]
  have eq := Ideal.map_radical_of_surjective e.surjective hker
  rw [h, IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,
    Ideal.map_ofList] at eq
  exact eq.symm

/-- Finite exceptions after retaining every old parameter relation. -/
theorem finite_bad_over_prior_ideal (p n : ℕ) [Fact p.Prime]
    {T : Type*} [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    (J : Ideal T) (φ : PowerSeries (ZMod p) →+* T) (head : (Fin n → ZMod p) → T) (f : T)
    (hparam : (J ⊔ Ideal.span {φ PowerSeries.X}).radical = IsLocalRing.maximalIdeal T)
    (hin : ∀ b : ℕ → ZMod p, f - (head (fun i ↦ b i) + φ (tailSeries (ZMod p) n b)) ^ p ∈
      IsLocalRing.maximalIdeal T) :
    {b : ℕ → ZMod p | (J ⊔ Ideal.span
      ({f - (head (fun i ↦ b i) + φ (tailSeries (ZMod p) n b)) ^ p} : Set T)).radical ≠
      IsLocalRing.maximalIdeal T}.Finite := by
  let M := IsLocalRing.maximalIdeal T
  let q := Ideal.Quotient.mk J
  have hJ : J ≤ M := (le_sup_left (b := Ideal.span {φ PowerSeries.X})).trans
    (Ideal.le_radical.trans hparam.le)
  let : Nontrivial (T ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (lt_of_le_of_lt hJ (IsLocalRing.maximalIdeal.isMaximal T).lt_top).ne
  let : IsLocalRing (T ⧸ J) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hq : (Ideal.span {q (φ PowerSeries.X)}).radical = IsLocalRing.maximalIdeal (T ⧸ J) :=
    (quotient_parameter_radical J M (φ PowerSeries.X) hparam).trans
      (IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective)
  refine (finite_bad_in_parameter_ring p n (q.comp φ) (q ∘ head) (q f) hq).subset ?_
  intro b hb hgood
  apply hb
  apply radical_sup_of_quotient_parameter J M (φ PowerSeries.X) _ hJ (hin b) hparam
  let a := head (fun i : Fin n ↦ b i) + φ (tailSeries (ZMod p) n b)
  have hval : q (f-a^p) = -(q (a^p-f)) := by simp
  rw [hval, ← Ideal.span_singleton_neg]
  simpa only [neg_neg, a, map_sub, map_pow, map_add, RingHom.comp_apply, Function.comp_apply] using hgood

/-- Extend a finite list of source relations and carry its auxiliary target
parameters forward. The result already uses a finite source and can serve as
the witness at the next recursion stage. -/
theorem finite_extension_failure_for_list (p n : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] [IsLocalRing S] [Algebra (ZMod p) S]
    [IsLocalRing (PowerSeries S)] [IsNoetherianRing (PowerSeries S)]
    (old : MvPowerSeries (Fin n) (ZMod p) →ₐ[ZMod p] S)
    (l : List (MvPowerSeries ℕ (ZMod p))) (aux : List S)
    (f : MvPowerSeries ℕ (ZMod p)) (linear : (ℕ → ZMod p) → MvPowerSeries ℕ (ZMod p))
    (φ : PowerSeries (ZMod p) →+* PowerSeries S) (head : (Fin n → ZMod p) → PowerSeries S)
    (hφ : φ PowerSeries.X = PowerSeries.X)
    (heval : ∀ b, liftOld old (parameterSlice (ZMod p) n (linear b)) =
      head (fun i ↦ b i) + φ (tailSeries (ZMod p) n b))
    (hold : (Ideal.ofList (l.map (fun x ↦ old
      (MvPowerSeries.killCompl (Fin.valEmbedding (n := n)) x)) ++ aux)).radical =
      IsLocalRing.maximalIdeal S)
    (hin : ∀ b, liftOld old (parameterSlice (ZMod p) n (f - linear b ^ p)) ∈
      IsLocalRing.maximalIdeal (PowerSeries S)) :
    {b : ℕ → ZMod p | ¬ ∃ m : ℕ, (Ideal.ofList (((f - linear b ^ p) :: l).map
      (fun x ↦ finiteDeformation old m (MvPowerSeries.killCompl (Fin.valEmbedding (n := n+m)) x)) ++
      aux.map PowerSeries.C)).radical = IsLocalRing.maximalIdeal (PowerSeries S)}.Finite := by
  let D := (liftOld old).comp (parameterSlice (ZMod p) n)
  let J := Ideal.ofList (l.map D ++ aux.map PowerSeries.C)
  let π := PowerSeries.constantCoeff (R := S)
  have hmap : (J.map π).radical = IsLocalRing.maximalIdeal S := by
    simpa only [J, D, π, Ideal.map_ofList, List.map_append, List.map_map, Function.comp_def,
      AlgHom.comp_apply, liftOld_constantCoeff, PowerSeries.constantCoeff_C,
      show (fun x : S ↦ x) = id from rfl, List.map_id_fun, List.map_id] using hold
  have hker : RingHom.ker π = Ideal.span {PowerSeries.X} := by
    ext x
    exact PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  have ht := radical_sup_of_local_parameter_fiber π (fun s ↦ ⟨PowerSeries.C s, rfl⟩)
    J PowerSeries.X hker hmap
  let M := IsLocalRing.maximalIdeal (PowerSeries S)
  have hshape (b : ℕ → ZMod p) : D (f - linear b ^ p) = D f -
      (head (fun i ↦ b i) + φ (tailSeries (ZMod p) n b)) ^ p := by
    rw [map_sub, map_pow, show D (linear b) = _ from heval b]
  have hbad := finite_bad_over_prior_ideal p n J φ head (D f) (hφ ▸ ht)
    (fun b ↦ hshape b ▸ hin b)
  apply hbad.subset
  intro b hb hg
  apply hb
  apply finite_parameter_witness old ((f - linear b ^ p) :: l) (aux.map PowerSeries.C)
  change (Ideal.ofList (D (f - linear b ^ p) :: (l.map D ++ aux.map PowerSeries.C))).radical = M
  rw [Ideal.ofList_cons, sup_comm, hshape]
  exact hg

/-- Put the anchor first in the new list and transport the ordinary parameter
to a (d+1)-variable target. The number of auxiliary generators is preserved. -/
theorem transfer_finite_parameter_step {k : Type*} [Field k] {n d : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] MvPowerSeries (Fin d) k)
    (anc g : MvPowerSeries ℕ k) (l : List (MvPowerSeries ℕ k))
    (aux : List (MvPowerSeries (Fin d) k))
    (w : ∃ m : ℕ, (Ideal.ofList (((g :: anc :: l).map (fun x ↦ finiteDeformation old m
      (MvPowerSeries.killCompl (Fin.valEmbedding (n := n+m)) x))) ++ aux.map PowerSeries.C)).radical =
        IsLocalRing.maximalIdeal (PowerSeries (MvPowerSeries (Fin d) k))) :
    ∃ (N : ℕ) (v : MvPowerSeries (Fin N) k →ₐ[k] MvPowerSeries (Fin (d+1)) k)
      (a : List (MvPowerSeries (Fin (d+1)) k)), a.length = aux.length ∧
      (Ideal.ofList (((anc :: g :: l).map
        (fun x ↦ v (MvPowerSeries.killCompl (Fin.valEmbedding (n := N)) x))) ++ a)).radical =
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (d+1)) k) := by
  obtain ⟨m, hm⟩ := w
  let e := (MvPowerSeries.finSuccEquiv k d).symm
  refine ⟨n+m, e.toAlgHom.comp (finiteDeformation old m), (aux.map PowerSeries.C).map e, by simp, ?_⟩
  have he := map_parameter_list_of_ringEquiv e.toRingEquiv _ hm
  simp only [List.map_append, List.map_cons, List.map_map, List.cons_append, Ideal.ofList_cons,
    Function.comp_def, AlgHom.comp_apply] at he ⊢
  convert he using 2 <;> ac_rfl

/-- A witness with an arbitrary finite source and target extends through every
coefficient sequence outside a finite set. The added relation may involve any
of the earlier coordinates. -/
theorem finite_bad_for_head_tail_witness (p n d : ℕ) [Fact p.Prime]
    (old : MvPowerSeries (Fin n) (ZMod p) →ₐ[ZMod p] MvPowerSeries (Fin d) (ZMod p))
    (anc f : MvPowerSeries ℕ (ZMod p)) (l : List (MvPowerSeries ℕ (ZMod p)))
    (aux : List (MvPowerSeries (Fin d) (ZMod p)))
    (linear : (ℕ → ZMod p) → MvPowerSeries ℕ (ZMod p))
    (φ : PowerSeries (ZMod p) →+* MvPowerSeries (Fin n ⊕ Unit) (ZMod p))
    (head : (Fin n → ZMod p) → MvPowerSeries (Fin n ⊕ Unit) (ZMod p))
    (hφ : φ PowerSeries.X = MvPowerSeries.X (.inr ()))
    (heval : ∀ b, parameterSlice (ZMod p) n (linear b) =
      head (fun i ↦ b i) + φ (tailSeries (ZMod p) n b))
    (zero : ∀ b, MvPowerSeries.constantCoeff (f - linear b ^ p) = 0)
    (hold : (Ideal.ofList ((anc :: l).map (fun x ↦ old
      (MvPowerSeries.killCompl (Fin.valEmbedding (n := n)) x)) ++ aux)).radical =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) (ZMod p))) :
    {b : ℕ → ZMod p | ¬ ∃ (N : ℕ)
      (v : MvPowerSeries (Fin N) (ZMod p) →ₐ[ZMod p] MvPowerSeries (Fin (d+1)) (ZMod p))
      (a : List (MvPowerSeries (Fin (d+1)) (ZMod p))), a.length = aux.length ∧
      (Ideal.ofList (((anc :: (f - linear b ^ p) :: l).map
        (fun x ↦ v (MvPowerSeries.killCompl (Fin.valEmbedding (n := N)) x))) ++ a)).radical =
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (d+1)) (ZMod p))}.Finite := by
  let D := (liftOld old).comp (parameterSlice (ZMod p) n)
  have hbase := finite_extension_failure_for_list p n old (anc :: l) aux f linear
    ((liftOld old).toRingHom.comp φ) ((liftOld old) ∘ head)
    (by simp [hφ]) (fun b ↦ by simp [heval b]) hold
    (fun b ↦ deformed_image_mem_maximal D (zero b))
  apply hbase.subset
  intro b hb hs
  exact hb (transfer_finite_parameter_step old anc (f - linear b ^ p) l aux hs)

end Kourovka18105
