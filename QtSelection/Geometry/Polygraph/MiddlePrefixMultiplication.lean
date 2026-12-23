import QtSelection.Geometry.Polygraph.ArrangementAddedColon
import QtSelection.Geometry.Polygraph.CoordinateAxes

/-!
# The multiplication isomorphism in Haiman's successive prefix step
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]
variable (m : ℕ) (original : Finset ι) (earlier : Finset κ) (t : κ)

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "I" => arrangementIdeal K ι κ m original earlier
local notation "J" => arrangementIdeal K ι κ m original (insert t earlier)
local notation "Q" => (A ⧸ I)
local notation "a" => additionalCoordinate K ι κ (t, false)
local notation "p" => Ideal.Quotient.mk I
local notation "U" => Ideal.span ({p a} : Set Q)

/-- Multiplication by the distinguished added coordinate, evaluated in the
arrangement quotient with the earlier list. -/
def arrangementAdditionalMultiplication : A →ₗ[V] Q :=
  (LinearMap.mulRight V (p a)).comp (Ideal.Quotient.mkₐ V I).toLinearMap

omit [DecidableEq κ] in
@[simp]
theorem arrangementAdditionalMultiplication_apply (x : A) :
    arrangementAdditionalMultiplication K ι κ m original earlier t x = p (x * a) := by
  exact (map_mul p x a).symm

theorem arrangementAdditionalMultiplication_ker :
    (arrangementAdditionalMultiplication K ι κ m original earlier t).ker = (.restrictScalars V J) := by
  ext x
  rw [LinearMap.mem_ker, arrangementAdditionalMultiplication_apply, Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.mem_colon_span_singleton, arrangementIdeal_colon_addedHorizontalCoordinate]
  rfl

omit [DecidableEq κ] in
theorem arrangementAdditionalMultiplication_range :
    (arrangementAdditionalMultiplication K ι κ m original earlier t).range = (.restrictScalars V U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [arrangementAdditionalMultiplication_apply, map_mul]
    exact (Ideal.mem_span_singleton' (x := p y * p a) (y := p a)).mpr ⟨p y, rfl⟩
  · intro hx
    obtain ⟨y, rfl⟩ := (Ideal.mem_span_singleton' (x := x) (y := p a)).mp (show x ∈ U from hx)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨z, ?_⟩
    rw [arrangementAdditionalMultiplication_apply, map_mul]

/-- The quotient for the enlarged list is linearly isomorphic to the principal
added-coordinate ideal of the quotient for the earlier list. -/
def arrangementAdditionalMultiplicationEquiv : (A ⧸ J) ≃ₗ[V] ↥((U : Submodule Q Q).restrictScalars V) := by
  let f := arrangementAdditionalMultiplication K ι κ m original earlier t
  let J₀ := (.restrictScalars V J : Submodule V A)
  let U₀ := (.restrictScalars V U : Submodule V Q)
  have hKer : f.ker = J₀ := arrangementAdditionalMultiplication_ker K ι κ m original earlier t
  have hRange : f.range = U₀ := arrangementAdditionalMultiplication_range K ι κ m original earlier t
  let g : (A ⧸ J₀) →ₗ[V] Q := J₀.liftQ f hKer.ge
  have hMem (x : A ⧸ J₀) : g x ∈ U₀ := by
    obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective («I» := J)) x
    rw [← hRange]
    exact ⟨y, rfl⟩
  refine LinearEquiv.ofBijective (g.codRestrict U₀ hMem) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective («I» := J)) x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← show y ∈ J₀ ↔ y ∈ J from Iff.rfl, ← hKer]
    exact congrArg Subtype.val hx
  · intro x
    have hx : x.val ∈ f.range := by rw [hRange]; exact x.property
    obtain ⟨y, hy⟩ := hx
    exact ⟨Ideal.Quotient.mk J y, Subtype.ext hy⟩

@[simp]
theorem arrangementAdditionalMultiplicationEquiv_apply_mk (x : A) :
    (arrangementAdditionalMultiplicationEquiv K ι κ m original earlier t (Ideal.Quotient.mk J x)).val =
      p (x * a) :=
  arrangementAdditionalMultiplication_apply K ι κ m original earlier t x

end QtSelection.Geometry.Polygraph
