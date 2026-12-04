import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace Kourovka18105

variable {T S : Type*} [CommRing T] [CommRing S]

theorem ker_powerSeries_constantCoeff (A : Type*) [CommRing A] :
    RingHom.ker (PowerSeries.constantCoeff (R := A)) = Ideal.span {PowerSeries.X} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

theorem surjective_powerSeries_constantCoeff (A : Type*) [CommRing A] :
    Function.Surjective (PowerSeries.constantCoeff (R := A)) :=
  fun a ↦ ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩

/-- Pull a radical back across a surjection whose kernel is one parameter. -/
theorem radical_sup_of_parameter_fiber (π : T →+* S) (hπ : Function.Surjective π)
    (I : Ideal T) (K : Ideal S) (t : T) (hk : RingHom.ker π = Ideal.span {t})
    (hf : (I.map π).radical = K) :
    (I ⊔ Ideal.span {t}).radical = K.comap π := by
  rw [← hf, Ideal.comap_radical, Ideal.comap_map_of_surjective' π hπ, hk]

/-- Local version using the actual maximal ideals of source and target. -/
theorem radical_sup_of_local_parameter_fiber [IsLocalRing T] [IsLocalRing S]
    (π : T →+* S) (hπ : Function.Surjective π) (I : Ideal T) (t : T)
    (hk : RingHom.ker π = Ideal.span {t})
    (hf : (I.map π).radical = IsLocalRing.maximalIdeal S) :
    (I ⊔ Ideal.span {t}).radical = IsLocalRing.maximalIdeal T := by
  let _ := IsLocalHom.of_surjective π hπ
  exact (radical_sup_of_parameter_fiber π hπ I _ t hk hf).trans
    (IsLocalRing.maximalIdeal_comap π)

/-- Passing to T/I sends a distinguished parameter to a generator of the image
ideal up to radical. -/
theorem quotient_parameter_radical (I M : Ideal T) (t : T)
    (ht : (I ⊔ Ideal.span {t}).radical = M) :
    (Ideal.span {Ideal.Quotient.mk I t}).radical = M.map (Ideal.Quotient.mk I) := by
  let q := Ideal.Quotient.mk I
  have hker : RingHom.ker q ≤ I ⊔ Ideal.span {t} := by
    rw [show RingHom.ker q = I from Ideal.mk_ker]
    exact le_sup_left
  have e := Ideal.map_radical_of_surjective (Ideal.Quotient.mk_surjective (I := I)) hker
  rw [ht, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at e
  simpa [q] using e.symm

/-- In the actual quotient by the old parameters, the retained coordinate
generates an ideal with maximal radical. -/
theorem local_quotient_parameter_radical [IsLocalRing T] [IsLocalRing S]
    (π : T →+* S) (hπ : Function.Surjective π) (I : Ideal T) [IsLocalRing (T ⧸ I)]
    (t : T) (hk : RingHom.ker π = Ideal.span {t})
    (hf : (I.map π).radical = IsLocalRing.maximalIdeal S) :
    (Ideal.span {Ideal.Quotient.mk I t}).radical = IsLocalRing.maximalIdeal (T ⧸ I) :=
  (quotient_parameter_radical I _ t
    (radical_sup_of_local_parameter_fiber π hπ I t hk hf)).trans
      (IsLocalRing.map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := I)))

/-- Replace a parameter t by g after verifying radical membership in T/I. -/
theorem radical_sup_of_quotient_parameter (I M : Ideal T) [M.IsPrime] (t g : T)
    (hI : I ≤ M) (hg : g ∈ M) (ht : (I ⊔ Ideal.span {t}).radical = M)
    (hq : Ideal.Quotient.mk I t ∈ (Ideal.span {Ideal.Quotient.mk I g}).radical) :
    (I ⊔ Ideal.span {g}).radical = M := by
  let q := Ideal.Quotient.mk I
  have hcomp : (Ideal.span {q g}).comap q = I ⊔ Ideal.span {g} := by
    have e := Ideal.comap_map_of_surjective' q (Ideal.Quotient.mk_surjective (I := I))
      (Ideal.span {g})
    rw [Ideal.map_span, Set.image_singleton, Ideal.mk_ker, sup_comm] at e
    exact e
  have ht' : t ∈ (I ⊔ Ideal.span {g}).radical := by
    change t ∈ ((Ideal.span {q g}).radical).comap q at hq
    rwa [Ideal.comap_radical, hcomp] at hq
  refine le_antisymm ((show M.IsPrime from inferInstance).radical_le_iff.mpr
    (sup_le hI ((Ideal.span_singleton_le_iff_mem M).mpr hg))) ?_
  rw [← ht, Ideal.radical_le_radical_iff]
  exact sup_le (le_sup_left.trans Ideal.le_radical) ((Ideal.span_singleton_le_iff_mem _).mpr ht')

end Kourovka18105
