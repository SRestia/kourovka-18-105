import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Quotient
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Data.ZMod.Basic

/-! The finite-exception calculation on the generic fibre of a one-parameter slice. -/

namespace Kourovka18105.FiniteSlices

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- Scalar shifts of an element in a finite algebra fail to be units only finitely often. -/
theorem finite_nonunit_shifts (a : A) : {r : K | ¬ IsUnit (algebraMap K A r - a)}.Finite := by
  refine (Module.End.finite_spectrum (Algebra.lmul K A a)).subset ?_
  intro r hr
  rw [spectrum.mem_iff, ← (Algebra.lmul K A).commutes r, ← map_sub,
    Algebra.lmul_isUnit_iff]
  exact hr

/-- `head` takes finitely many values. The initial segment and the encoded tail
together distinguish all candidates, even though the tail map alone need not. -/
theorem finite_nonunit_power_shifts (p : ℕ) [Fact p.Prime] [CharP K p] [CharP A p]
    {B H : Type*} [Finite H] (head : B → H) (tail : B → K)
    (distinguish : Function.Injective (fun b ↦ (head b, tail b)))
    (old : H → A) (f : A) :
    {b : B | ¬ IsUnit ((old (head b) + algebraMap K A (tail b)) ^ p - f)}.Finite := by
  let pack (b : B) : H × K := (head b, tail b ^ p)
  have hinj : Function.Injective pack := by
    intro b c h
    apply distinguish
    apply Prod.ext
    · simpa [pack] using congrArg Prod.fst h
    · apply frobenius_inj K p
      simpa [pack, frobenius_def] using congrArg Prod.snd h
  let forbidden : Set (H × K) := ⋃ h : H, Prod.mk h ''
    {r : K | ¬ IsUnit (algebraMap K A r - (f - old h ^ p))}
  have hfin : forbidden.Finite := Set.finite_iUnion (fun h ↦
    (finite_nonunit_shifts (K := K) (f - old h ^ p)).image (Prod.mk h))
  apply (hfin.preimage hinj.injOn).subset
  intro b hb
  change pack b ∈ forbidden
  refine Set.mem_iUnion.mpr ⟨head b, tail b ^ p, ?_, rfl⟩
  change ¬ IsUnit (algebraMap K A (tail b ^ p) - (f - old (head b) ^ p))
  rw [map_pow]
  convert hb using 2
  rw [add_pow_char]
  abel

/-- A sequence is determined by its first n coordinates and the positive-order
power series whose successive coefficients encode every remaining coordinate. -/
def tailSeries (k : Type*) [Semiring k] (n : ℕ) (b : ℕ → k) : PowerSeries k :=
  PowerSeries.mk (fun j ↦ j.casesOn 0 (fun i ↦ b (n + i)))

theorem head_tail_injective (k : Type*) [Semiring k] (n : ℕ) :
    Function.Injective (fun b : ℕ → k ↦ ((fun i : Fin n ↦ b i), tailSeries k n b)) := by
  intro b c h
  funext j
  by_cases hj : j < n
  · exact congrFun (congrArg Prod.fst h) ⟨j, hj⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hj)
    simpa [tailSeries] using congrArg (PowerSeries.coeff (n := i + 1)) (congrArg Prod.snd h)

/-- For a finite-dimensional algebra over the Laurent-series field, the
one-parameter slice has only finitely many exceptional full coefficient sequences. -/
theorem finite_exceptional_linear_forms (p : ℕ) [Fact p.Prime] (n : ℕ)
    (A : Type*) [CommRing A] [Algebra (FractionRing (PowerSeries (ZMod p))) A]
    [FiniteDimensional (FractionRing (PowerSeries (ZMod p))) A] [CharP A p]
    (old : (Fin n → ZMod p) → A) (f : A) :
    let K := FractionRing (PowerSeries (ZMod p))
    {b : ℕ → ZMod p | ¬ IsUnit ((old (fun i ↦ b i) +
      algebraMap K A (algebraMap _ K (tailSeries (ZMod p) n b))) ^ p - f)}.Finite := by
  let K := FractionRing (PowerSeries (ZMod p))
  let : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  let : CharP K p := charP_of_injective_algebraMap
    (IsFractionRing.injective (PowerSeries (ZMod p)) K) p
  apply finite_nonunit_power_shifts p (K := K) (fun b (i : Fin n) ↦ b i.val)
    (fun b ↦ algebraMap _ K (tailSeries (ZMod p) n b)) _ old f
  intro b c h
  apply head_tail_injective (ZMod p) n
  apply Prod.ext
  · simpa using congrArg Prod.fst h
  · apply IsFractionRing.injective (PowerSeries (ZMod p)) K
    simpa using congrArg Prod.snd h

/-- A good scalar on the generic fibre cuts out a quotient killed by a power of t. -/
theorem parameter_power_mem_of_generic_unit {B L : Type*} [CommRing B] [CommRing L]
    [Algebra B L] (t g : B) [IsLocalization.Away t L]
    (hg : IsUnit (algebraMap B L g)) : ∃ e : ℕ, t ^ e ∈ Ideal.span ({g} : Set B) := by
  obtain ⟨e, he⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (x := t)).mp hg
  exact ⟨e, Ideal.mem_span_singleton.mpr he⟩

/-- An ideal containing m^e is preserved when each generator is perturbed by a
term of m^(e+1). This permits truncating the auxiliary parameter substitution. -/
theorem span_eq_of_high_order_changes {B ι : Type*} [CommRing B] [IsLocalRing B] [Finite ι]
    (e : ℕ) (g g' : ι → B) (h : IsLocalRing.maximalIdeal B ^ e ≤ Ideal.span (Set.range g))
    (chg : ∀ i, g' i - g i ∈ IsLocalRing.maximalIdeal B ^ (e+1)) :
    Ideal.span (Set.range g') = Ideal.span (Set.range g) := by
  let m := IsLocalRing.maximalIdeal B
  let I := Ideal.span (Set.range g)
  let J := Ideal.span (Set.range g')
  have small (i : ι) : g' i - g i ∈ m * I := by
    apply (Ideal.mul_mono_right (I := m) h)
    simpa [pow_succ'] using chg i
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have herr : g' i - g i ∈ I := Ideal.mul_le_right (small i)
    simpa using I.add_mem herr (Ideal.subset_span (Set.mem_range_self i))
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (Submodule.fg_span (Set.finite_range g)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h1 : g' i ∈ J ⊔ m * I := le_sup_left (a := J) (b := m * I)
      (Ideal.subset_span (Set.mem_range_self i))
    have h2 : g' i - g i ∈ J ⊔ m * I := le_sup_right (a := J) (b := m * I) (small i)
    simpa using (J ⊔ m * I).sub_mem h1 h2

/-- There are finitely many primes avoiding t if a single parameter cuts the
closed point of a Noetherian local ring. This version does not use module freeness. -/
theorem finite_primes_avoiding_parameter {B : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (t : B)
    (ht : (Ideal.span ({t} : Set B)).radical = IsLocalRing.maximalIdeal B) :
    {P : Ideal B | P.IsPrime ∧ t ∉ P}.Finite := by
  have hm : IsLocalRing.maximalIdeal B ∈ (Ideal.span ({t} : Set B)).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ht, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hm
  have hdim : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr <| by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast hht
  refine (minimalPrimes.finite_of_isNoetherianRing (R := B)).subset ?_
  rintro P ⟨hp, htP⟩
  refine (Ring.krullDimLE_one_iff.mp hdim P hp).resolve_right ?_
  intro hmax
  apply htP
  rw [IsLocalRing.eq_maximalIdeal hmax, ← ht]
  exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))

/-- A homomorphism from k[[t]] to a domain that keeps t nonzero is injective. -/
theorem injective_of_parameter_ne_zero {k D : Type*} [Field k] [CommRing D] [IsDomain D]
    (φ : PowerSeries k →+* D) (ht : φ PowerSeries.X ≠ 0) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr ?_
  intro u hu
  by_contra hne
  have eq := congrArg φ (PowerSeries.X_pow_order_mul_divXPowOrder (f := u))
  rw [map_mul, map_pow, hu] at eq
  exact (mul_ne_zero (pow_ne_zero _ ht) ((PowerSeries.isUnit_divided_by_X_pow_order hne).map φ).ne_zero) eq

/-- In the actual one-dimensional slice algebra, only finitely many linear forms
fail to cut out the closed point. Neither a count of components nor freeness over
the parameter ring is included among the hypotheses. -/
theorem finite_bad_in_parameter_ring (p : ℕ) [Fact p.Prime] (n : ℕ)
    {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (φ : PowerSeries (ZMod p) →+* B) (old : (Fin n → ZMod p) → B) (f : B)
    (ht : (Ideal.span ({φ PowerSeries.X} : Set B)).radical = IsLocalRing.maximalIdeal B) :
    {b : ℕ → ZMod p | φ PowerSeries.X ∉ (Ideal.span
      ({(old (fun i ↦ b i) + φ (tailSeries (ZMod p) n b)) ^ p - f} : Set B)).radical}.Finite := by
  classical
  let head (b : ℕ → ZMod p) (i : Fin n) := b i
  let form (b : ℕ → ZMod p) := old (head b) + φ (tailSeries (ZMod p) n b)
  let draw (P : Ideal B) (h : Fin n → ZMod p) : Set (ℕ → ZMod p) :=
    {b | head b = h ∧ form b ^ p - f ∈ P}
  have finit (P : Ideal B) (hP : P.IsPrime ∧ φ PowerSeries.X ∉ P) (h : Fin n → ZMod p) :
      (draw P h).Finite := by
    let : P.IsPrime := hP.1
    let ψ := (Ideal.Quotient.mk P).comp φ
    have hψ : ψ PowerSeries.X ≠ 0 := fun e ↦ hP.2 ((Ideal.Quotient.eq_zero_iff_mem).mp e)
    have hcoeff : Function.Injective ψ := injective_of_parameter_ne_zero ψ hψ
    let : CharP (B ⧸ P) p := charP_of_injective_ringHom
      (ψ.comp (PowerSeries.C (R := ZMod p))).injective p
    apply Set.Subsingleton.finite
    rintro b ⟨h1, hf1⟩ c ⟨h2, hf2⟩
    have valEq (z : ℕ → ZMod p) (hz : form z ^ p - f ∈ P) :
        (Ideal.Quotient.mk P (form z)) ^ p = Ideal.Quotient.mk P f := by
      simpa [map_sub, map_pow, sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
    have heq := frobenius_inj (B ⧸ P) p (show
      frobenius (B ⧸ P) p _ = frobenius (B ⧸ P) p _ from (valEq _ hf1).trans (valEq _ hf2).symm)
    have he := h1.trans h2.symm
    apply head_tail_injective (ZMod p) n
    apply Prod.ext
    · exact he
    · apply hcoeff
      simpa only [form, map_add, he, add_right_inj, ψ, RingHom.comp_apply] using heq
  have hfin := finite_primes_avoiding_parameter (φ PowerSeries.X) ht
  apply (hfin.biUnion (fun P hP ↦ Set.finite_iUnion (finit P hP))).subset
  intro b hb
  change φ PowerSeries.X ∉ (Ideal.span ({form b ^ p - f} : Set B)).radical at hb
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hb
  push Not at hb
  obtain ⟨P, ⟨hle, hpr⟩, hn⟩ := hb
  exact Set.mem_iUnion₂.mpr ⟨P, ⟨hpr, hn⟩, Set.mem_iUnion.mpr
    ⟨head b, rfl, hle (Ideal.subset_span (Set.mem_singleton _))⟩⟩

/-- The first n coordinates are retained and the rest are sent to t,t²,t³,… . -/
noncomputable def sliceCoordinates (k : Type*) [CommRing k] (n i : ℕ) :
    MvPowerSeries (Fin n ⊕ Unit) k :=
  if h : i < n then MvPowerSeries.X (.inl ⟨i, h⟩) else MvPowerSeries.X (.inr ()) ^ (i - n + 1)

/-- Every target coefficient sees only finitely many of the variable images. -/
theorem sliceCoordinates_hasSubst (k : Type*) [CommRing k] (n : ℕ) :
    MvPowerSeries.HasSubst (sliceCoordinates k n) := by
  constructor
  · intro i
    unfold sliceCoordinates
    split <;> simp
  · intro d
    apply (Set.finite_Iic (n + d (.inr ()))).subset
    intro i hi
    change i ≤ n + d (.inr ())
    by_cases h : i < n
    · omega
    · change MvPowerSeries.coeff d (sliceCoordinates k n i) ≠ 0 at hi
      rw [sliceCoordinates, dif_neg h, MvPowerSeries.coeff_X_pow] at hi
      split at hi
      · rename_i hd
        have he := congrArg (fun e : (Fin n ⊕ Unit) →₀ ℕ ↦ e (.inr ())) hd
        simp at he
        omega
      · contradiction

/-- A homomorphism on the entire unrestricted series ring. -/
noncomputable def parameterSlice (k : Type*) [CommRing k] (n : ℕ) :
    MvPowerSeries ℕ k →ₐ[k] MvPowerSeries (Fin n ⊕ Unit) k :=
  MvPowerSeries.substAlgHom (sliceCoordinates_hasSubst k n)

@[simp] theorem parameterSlice_X (k : Type*) [CommRing k] (n i : ℕ) :
    parameterSlice k n (MvPowerSeries.X i) = sliceCoordinates k n i := by
  exact MvPowerSeries.substAlgHom_X (sliceCoordinates_hasSubst k n) i

/-- Set all coordinates with index at least N to zero, then re-embed the result. -/
noncomputable def retainCoordinates (k : Type*) [CommRing k] (N : ℕ)
    (f : MvPowerSeries ℕ k) : MvPowerSeries ℕ k :=
  MvPowerSeries.rename (Fin.valEmbedding (n := N))
    (MvPowerSeries.killCompl (Fin.valEmbedding (n := N)) f)

theorem coeff_sub_retain_eq_zero {k : Type*} [CommRing k] (N : ℕ)
    (f : MvPowerSeries ℕ k) (d : ℕ →₀ ℕ) (hd : ∀ i ∈ d.support, i < N) :
    MvPowerSeries.coeff d (f - retainCoordinates k N f) = 0 := by
  let e := Fin.valEmbedding (n := N)
  have hr : d ∈ Set.range (Finsupp.embDomain e) := (Finsupp.mem_range_embDomain_iff _ _).mpr
    fun i hi ↦ ⟨⟨i, hd i hi⟩, rfl⟩
  obtain ⟨v, rfl⟩ := hr
  unfold retainCoordinates
  rw [map_sub, MvPowerSeries.coeff_embDomain_rename (Fin.valEmbedding (n := N)),
    MvPowerSeries.coeff_killCompl, sub_self]

/-- Removing all but finitely many source variables changes the deformed
series only by a multiple of a known power of the new parameter. -/
theorem parameterSlice_truncation_dvd {k : Type*} [CommRing k] (n m : ℕ)
    (f : MvPowerSeries ℕ k) :
    MvPowerSeries.X (Sum.inr () : Fin n ⊕ Unit) ^ (m + 1) ∣
      parameterSlice k n f - parameterSlice k n (retainCoordinates k (n + m) f) := by
  classical
  rw [← map_sub, MvPowerSeries.X_pow_dvd_iff]
  intro e he
  rw [parameterSlice, MvPowerSeries.substAlgHom_apply]
  rw [MvPowerSeries.coeff_subst (sliceCoordinates_hasSubst k n), finsum_eq_zero_of_forall_eq_zero]
  intro d
  by_cases hd : ∀ i ∈ d.support, i < n + m
  · rw [coeff_sub_retain_eq_zero _ _ _ hd, zero_smul]
  · push Not at hd
    obtain ⟨i, hi, hlarge⟩ := hd
    have hpow : MvPowerSeries.X (Sum.inr () : Fin n ⊕ Unit) ^ (m+1) ∣
        (sliceCoordinates k n i) ^ (d i) := by
      have hi' := Finsupp.mem_support_iff.mp hi
      rw [sliceCoordinates, dif_neg (by omega), ← pow_mul]
      apply pow_dvd_pow
      have hmul : i - n + 1 ≤ (i - n + 1) * d i := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hprod := hpow.trans (Finset.dvd_prod_of_mem (fun j ↦ (sliceCoordinates k n j) ^ d j) hi)
    simp only [Finsupp.prod, MvPowerSeries.X_pow_dvd_iff.mp hprod e he, smul_zero]

theorem parameterSlice_rename_head {k : Type*} [CommRing k] (n : ℕ)
    (f : MvPowerSeries (Fin n) k) :
    parameterSlice k n (MvPowerSeries.rename (Fin.valEmbedding (n := n)) f) =
      MvPowerSeries.rename (Function.Embedding.inl (β := Unit)) f := by
  rw [parameterSlice, MvPowerSeries.substAlgHom_apply, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _)
      (sliceCoordinates_hasSubst k n), MvPowerSeries.rename_eq_subst]
  congr 1
  funext i
  simp [MvPowerSeries.subst_X (sliceCoordinates_hasSubst k n),
    sliceCoordinates, i.isLt]

/-- Forgetting the added parameter after the deformation is the initial truncation. -/
theorem kill_parameterSlice {k : Type*} [CommRing k] (n : ℕ) (f : MvPowerSeries ℕ k) :
    MvPowerSeries.killCompl (Function.Embedding.inl (β := Unit)) (parameterSlice k n f) =
      MvPowerSeries.killCompl (Fin.valEmbedding (n := n)) f := by
  let kill := MvPowerSeries.killCompl (R := k) (Function.Embedding.inl (α := Fin n) (β := Unit))
  have ht : kill (MvPowerSeries.X (.inr ())) = 0 :=
    MvPowerSeries.killCompl_X_eq_zero (by simp [Function.Embedding.inl])
  obtain ⟨q, hq⟩ := parameterSlice_truncation_dvd n 0 f
  have eq := congrArg kill hq
  simp only [map_sub, Nat.add_zero, zero_add, pow_one, map_mul, ht, zero_mul, sub_eq_zero] at eq
  rw [eq, retainCoordinates, parameterSlice_rename_head]
  exact MvPowerSeries.killCompl_rename_app ..

/-- Regard the new parameter as the variable of an ordinary power series. -/
noncomputable def groupParameter (k : Type*) [CommRing k] (n : ℕ) :
    MvPowerSeries (Fin n ⊕ Unit) k ≃ₐ[k] PowerSeries (MvPowerSeries (Fin n) k) :=
  (MvPowerSeries.renameEquiv k (Equiv.optionEquivSumPUnit (Fin n)).symm).trans
    (MvPowerSeries.optionEquivLeft (Fin n) k)

@[simp] theorem groupParameter_X (k : Type*) [CommRing k] (n : ℕ) :
    groupParameter k n (MvPowerSeries.X (.inr ())) = PowerSeries.X := by
  simp [groupParameter, MvPowerSeries.renameEquiv]

theorem constantCoeff_groupParameter {k : Type*} [CommRing k] (n : ℕ)
    (f : MvPowerSeries (Fin n ⊕ Unit) k) :
    PowerSeries.constantCoeff (groupParameter k n f) =
      MvPowerSeries.killCompl (Function.Embedding.inl (β := Unit)) f := by
  let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.toEmbedding
  let i₀ := Function.Embedding.inl (α := Fin n) (β := Unit)
  ext d
  have h : Finsupp.embDomain e (Finsupp.embDomain i₀ d) = d.optionElim 0 := by
    ext j
    cases j with
    | none =>
      have hnone : e (.inr ()) = none := rfl
      rw [← hnone, Finsupp.embDomain_apply_self]
      simp [i₀, Finsupp.embDomain_of_notMem_range, Function.Embedding.inl, e]
    | some j =>
      have hsome : e (i₀ j) = some j := rfl
      rw [← hsome, Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
      rw [hsome, Finsupp.optionElim_apply_some]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff d (PowerSeries.coeff 0
    (MvPowerSeries.optionEquivLeft _ k (MvPowerSeries.rename e f))) = _
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft, ← h, MvPowerSeries.coeff_embDomain_rename]
  rfl

/-- Extend any fixed evaluation of the finitely many old variables, retaining
the auxiliary variable as the ordinary power-series parameter. -/
noncomputable def liftOld {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] S) :
    MvPowerSeries (Fin n ⊕ Unit) k →ₐ[k] PowerSeries S :=
  (PowerSeries.mapAlgHom old).comp (groupParameter k n).toAlgHom

@[simp] theorem liftOld_parameter {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] S) :
    liftOld old (MvPowerSeries.X (.inr ())) = PowerSeries.X := by
  simp [liftOld, PowerSeries.mapAlgHom_apply]

theorem liftOld_constantCoeff {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] S) (f : MvPowerSeries ℕ k) :
    PowerSeries.constantCoeff (liftOld old (parameterSlice k n f)) =
      old (MvPowerSeries.killCompl (Fin.valEmbedding (n := n)) f) := by
  change old (PowerSeries.constantCoeff (groupParameter k n (parameterSlice k n f))) = _
  rw [constantCoeff_groupParameter, kill_parameterSlice]

/-- The finite truncation is an actual map from a finite-variable source. -/
noncomputable def finiteDeformation {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] S) (m : ℕ) :
    MvPowerSeries (Fin (n+m)) k →ₐ[k] PowerSeries S :=
  ((liftOld old).comp (parameterSlice k n)).comp (MvPowerSeries.rename (Fin.valEmbedding (n := n+m)))

theorem liftOld_truncation_dvd {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] S) (m : ℕ) (f : MvPowerSeries ℕ k) :
    PowerSeries.X ^ (m+1) ∣ liftOld old (parameterSlice k n f) -
      finiteDeformation old m (MvPowerSeries.killCompl (Fin.valEmbedding (n := n+m)) f) := by
  simpa only [map_pow, map_sub, liftOld_parameter, finiteDeformation, retainCoordinates,
    AlgHom.comp_apply] using
    map_dvd (liftOld old) (parameterSlice_truncation_dvd n m f)

private theorem span_map_append {R α : Type*} [CommRing R]
    (s : List α) (a : List R) (v : α → R) :
    Ideal.ofList (s.map v ++ a) = Ideal.span
      (Set.range (Sum.elim (fun i : Fin s.length ↦ v (s.get i)) a.get)) := by
  apply congrArg Ideal.span
  ext x
  constructor
  · intro hx
    rcases List.mem_append.mp hx with hm | ha
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
      exact ⟨.inl i, rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨.inr i, rfl⟩
  · rintro ⟨i | i, rfl⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (by simp))
    · exact List.mem_append_right _ (by simp)

/-- A parameter witness in the deformed target can be realized by a map with
finite source support. Both the old relations and the new relation may occur
in the list; the fixed auxiliary target parameters are left as supplied. -/
theorem finite_parameter_witness {k S : Type*} [CommRing k] [CommRing S] [Nontrivial S]
    [Algebra k S] [IsLocalRing (PowerSeries S)] [IsNoetherianRing (PowerSeries S)] {n : ℕ}
    (old : MvPowerSeries (Fin n) k →ₐ[k] S) (s : List (MvPowerSeries ℕ k))
    (aux : List (PowerSeries S))
    (h : (Ideal.ofList (s.map (fun f ↦ liftOld old (parameterSlice k n f)) ++ aux)).radical =
      IsLocalRing.maximalIdeal (PowerSeries S)) : ∃ m : ℕ,
    (Ideal.ofList (s.map (fun f ↦ finiteDeformation old m
      (MvPowerSeries.killCompl (Fin.valEmbedding (n := n+m)) f)) ++ aux)).radical =
        IsLocalRing.maximalIdeal (PowerSeries S) := by
  let M := IsLocalRing.maximalIdeal (PowerSeries S)
  rw [span_map_append] at h
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.ge (IsNoetherian.noetherian _)
  refine ⟨m, ?_⟩
  rw [span_map_append, ← h]
  apply congrArg Ideal.radical
  apply span_eq_of_high_order_changes m _ _ hm
  intro idx
  cases idx with
  | inr i => simp
  | inl i =>
    have hx : (PowerSeries.X : PowerSeries S) ∈ M := by
      intro hu
      simpa using PowerSeries.isUnit_constantCoeff _ hu
    obtain ⟨u, hu⟩ := liftOld_truncation_dvd old m (s.get i)
    have herr : liftOld old (parameterSlice k n (s.get i)) - finiteDeformation old m
        (MvPowerSeries.killCompl (Fin.valEmbedding (n := n+m)) (s.get i)) ∈ M ^ (m+1) :=
      hu ▸ (M ^ (m+1)).mul_mem_right _ (Ideal.pow_mem_pow hx _)
    simpa only [Sum.elim_inl, neg_sub] using (M ^ (m+1)).neg_mem herr

end Kourovka18105.FiniteSlices
