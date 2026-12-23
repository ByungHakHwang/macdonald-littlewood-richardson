import QtSelection.Geometry.Character.SchemeClosedImmersionLocalChart
import QtSelection.Geometry.Character.SmoothClosedImmersionTor
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothChart
import QtSelection.Geometry.MonomialChart.Atlas.Smooth
import QtSelection.Geometry.SpecSmoothLocalization

/-!
# The actual local graph equations and their Tor

The affine chart is chosen in the ambient product and intersected with the
scheme-theoretic graph closure. Both algebra maps and the local ideal come
from the original closed immersion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace QtSelection.Geometry
namespace MonomialChart.Atlas

open Koszul RingTheory.Sequence

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Y" => unionGraphAmbient K hn hm h
local notation "X" => globalUnionGraphClosure K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "πY" => (pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h)) ≫ ferrersToBase K h
local notation "πX" => globalUnionGraphClosureToBase K hn hm h

/-- A smooth point of the actual graph closure admits an ambient affine
chart and its graph quotient. Its localized ideal has regular generators,
and Tor against the residue field is the exterior power of its conormal
fibre in every degree. -/
theorem exists_affineChart_actualGraphLocalTor (x : X) (hx : x ∈ (πX).smoothLocus) :
    ∃ (A B : CommRingCat.{u}) (aK : Algebra K A) (bK : Algebra K B)
      (a : Spec A ⟶ Y) (b : Spec B ⟶ X),
      letI := aK
      letI := bK
      ∃ (f : A →ₐ[K] B) (y : PrimeSpectrum B),
        IsOpenImmersion a ∧ IsOpenImmersion b ∧ b y = x ∧ Function.Surjective f ∧
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = b ≫ j ∧
        a ≫ (πY) = Spec.algebraMap K A ∧ b ≫ (πX) = Spec.algebraMap K B ∧
        let p := (y.comap f.toRingHom).asIdeal
        let T := Localization.AtPrime p
        let k := IsLocalRing.ResidueField T
        let I := (RingHom.ker f.toRingHom).map (algebraMap A T)
        (∃ (r : ℕ) (g : Fin r → Ideal.comap (algebraMap A T) I),
          Ideal.ofList (List.ofFn fun i ↦ algebraMap A T (g i)) = I ∧
          IsRegular T (List.ofFn fun i ↦ algebraMap A T (g i))) ∧
        (∀ d : ℕ, Nonempty (((Tor (ModuleCat.{u} T) d).obj (ModuleCat.of T k)).obj
          (ModuleCat.of T (T ⧸ I)) ≅ ModuleCat.of T (⋀[k]^d (k ⊗[T] I)))) := by
  let : IsClosedImmersion (j) := inferInstance
  let : Smooth (πY) := inferInstance
  obtain ⟨A, B, aK, bK, a, b, f, y, haOpen, hbOpen, hy, hf, hComm, ha, hb⟩ :=
    exists_closedImmersion_affineChart (j) (πY) x
  let : Algebra K A := aK
  let : Algebra K B := bK
  let : IsOpenImmersion a := haOpen
  let : IsOpenImmersion b := hbOpen
  have hb' : b ≫ (πX) = Spec.algebraMap K B := hb
  let p := y.comap f.toRingHom
  let : Smooth (Spec.algebraMap K A) := ha ▸ inferInstanceAs (Smooth (a ≫ (πY)))
  let : Algebra.FiniteType K A := locallyOfFiniteType_spec_algebraMap_iff.mp inferInstance
  let : Algebra.IsSmoothAt K (Ideal.comap f.toRingHom y.asIdeal) := by
    apply (formallySmooth_spec_algebraMap_stalkMap_iff p).mp
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  let : Algebra.IsSmoothAt K y.asIdeal := by
    apply (formallySmooth_spec_algebraMap_stalkMap_iff y).mp
    rw [← hb']
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    change b y ∈ (πX).smoothLocus
    exact hy.symm ▸ hx
  exact ⟨A, B, aK, bK, a, b, f, y, haOpen, hbOpen, hy, hf, hComm, ha, hb',
    exists_closedImmersionLocalRegularEquations f y.asIdeal hf,
    nonempty_torPointIsoConormalExterior_of_smoothClosedImmersion f y.asIdeal hf⟩

end MonomialChart.Atlas
end QtSelection.Geometry
