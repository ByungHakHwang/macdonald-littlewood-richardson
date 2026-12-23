import QtSelection.Geometry.Polygraph.MiddlePrefixComponents

/-!
# Restricting each middle-prefix kernel to the new components
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

section QuotientImage

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable (I J : Ideal A)

local notation "D" => (A ⧸ (I ⊓ J))
local notation "E" => (A ⧸ J)
local notation "P" => (Submodule.restrictScalars R (I.map (Ideal.Quotient.mk (I ⊓ J)) : Submodule D D))
local notation "Q" => (Submodule.restrictScalars R (I.map (Ideal.Quotient.mk J) : Submodule E E))

private def quotientInfImageMap : P →ₗ[R] Q := by
  let f := Ideal.Quotient.factorₐ R (inf_le_right : I ⊓ J ≤ J)
  refine (f.toLinearMap.comp (P).subtype).codRestrict Q ?_
  intro y
  have hMem : y.val ∈ I.map (Ideal.Quotient.mk (I ⊓ J)) := y.property
  obtain ⟨x, hx, hEq⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (I ⊓ J))
    Ideal.Quotient.mk_surjective).mp hMem
  change f y.val ∈ I.map (Ideal.Quotient.mk J)
  rw [← hEq]
  exact Ideal.mem_map_of_mem _ hx

/-- The image of one of two ideals in the quotient by their intersection maps
isomorphically to its image in the quotient by the other ideal. -/
def quotientInfImageEquiv : P ≃ₗ[R] Q := by
  let f := quotientInfImageMap R A I J
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hMem : x.val ∈ I.map (Ideal.Quotient.mk (I ⊓ J)) := x.property
    obtain ⟨y, hy, hEq⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (I ⊓ J))
      Ideal.Quotient.mk_surjective).mp hMem
    have hZero : Ideal.Quotient.mk J y = 0 := by
      have he := congrArg Subtype.val hx
      change Ideal.Quotient.factorₐ R (inf_le_right : I ⊓ J ≤ J) x.val = 0 at he
      rwa [← hEq, Ideal.Quotient.factorₐ_apply_mk] at he
    apply Subtype.ext
    change x.val = 0
    rw [← hEq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨hy, Ideal.Quotient.eq_zero_iff_mem.mp hZero⟩
  · intro x
    have hMem : x.val ∈ I.map (Ideal.Quotient.mk J) := x.property
    obtain ⟨y, hy, hEq⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective).mp hMem
    refine ⟨⟨Ideal.Quotient.mk (I ⊓ J) y, Ideal.mem_map_of_mem _ hy⟩, Subtype.ext ?_⟩
    exact hEq

@[simp]
theorem quotientInfImageEquiv_val (x : P) :
    (quotientInfImageEquiv R A I J x).val =
      Ideal.Quotient.factorₐ R (inf_le_right : I ⊓ J ≤ J) x.val := rfl

variable (L : Ideal A) (hL : L = I ⊓ J)

local notation "P'" => (Submodule.restrictScalars R
  (I.map (Ideal.Quotient.mk L) : Submodule (A ⧸ L) (A ⧸ L)))

/-- Restriction from the quotient by an ideal presented as an intersection. -/
def quotientInfImageEquivOfEq : P' ≃ₗ[R] Q := by
  subst L
  exact quotientInfImageEquiv R A I J

@[simp]
theorem quotientInfImageEquivOfEq_val (x : P') :
    (quotientInfImageEquivOfEq R A I J L hL x).val =
      Ideal.Quotient.factorₐ R (hL.le.trans inf_le_right) x.val := by
  subst L
  exact quotientInfImageEquiv_val R A I J x

end QuotientImage

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]
variable (i : ι) (earlier : Finset κ) (t : κ)

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) (insert t earlier)
local notation "Z₀" => middlePrefixNewComponentIdeal K ι κ i earlier t
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ i earlier t
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t

/-- In the successive arrangement quotient, the kernel ideal restricts
isomorphically to its image on the new components. -/
def middlePrefixIdealToNewComponent :
    (((I₁).map (Ideal.Quotient.mk I₀) : Submodule (A ⧸ I₀) (A ⧸ I₀)).restrictScalars V) ≃ₗ[V]
      (((I₁).map (Ideal.Quotient.mk Z₀) : Submodule (A ⧸ Z₀) (A ⧸ Z₀)).restrictScalars V) :=
  quotientInfImageEquivOfEq V A I₁ Z₀ I₀ (earlierPrefix_arrangementIdeal_eq_inf K ι κ i earlier t)

/-- The kernel from the nested special arrangements has the analogous
isomorphism onto its image on the same new components. -/
def middlePrefixSpecialIdealToNewComponent :
    (((Zsmall).map (Ideal.Quotient.mk Zlarge) : Submodule (A ⧸ Zlarge) (A ⧸ Zlarge)).restrictScalars V) ≃ₗ[V]
      (((Zsmall).map (Ideal.Quotient.mk Z₀) : Submodule (A ⧸ Z₀) (A ⧸ Z₀)).restrictScalars V) :=
  quotientInfImageEquivOfEq V A Zsmall Z₀ Zlarge (largerSpecialIdeal_eq_inf K ι κ i earlier t)

end QtSelection.Geometry.Polygraph
