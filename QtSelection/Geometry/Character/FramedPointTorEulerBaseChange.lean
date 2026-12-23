import QtSelection.Geometry.Character.ActualGraphWeightedEuler
import QtSelection.Geometry.Character.PointTorWeightedQuotientNativeTrace

/-!
# Equivariant Euler traces of framed cyclic modules under flat base change
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Character

open Koszul Replication

universe u


variable {K R S : Type u} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
variable (f : R →+* S) (q : S →+* K) (hf : f.Flat)
variable (hsR : (q.comp f).comp (algebraMap K R) = RingHom.id K)
variable (hsS : q.comp (algebraMap K S) = RingHom.id K)
variable (α : R ≃+* R) (β : S ≃+* S) (h : ∀ r, f (α r) = β (f r))
variable (hR : ∀ r, (q.comp f) (α r) = (q.comp f) r) (hS : ∀ s, q (β s) = q s)

variable {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
variable (v : M ⟶ (ModuleCat.restrictScalars α.toRingHom).obj M)
variable (w : N ⟶ (ModuleCat.restrictScalars β.toRingHom).obj N)

include hf hsR hsS h in
/-- The native point Euler traces of cyclic modules agree when a flat map
extends their ideals and carries the generator weight to the second weight. -/
theorem pointTorEuler_eq_of_cyclicFrames_flatBaseChange
    (I : Ideal R) (J : Ideal S) (hJ : J = I.map f)
    (i : M ≅ ModuleCat.of R (R ⧸ I)) (j : N ≅ ModuleCat.of S (S ⧸ J))
    (c : R) (hc : IsUnit c)
    (hv : (v (i.inv (1 : R ⧸ I)) : M) = c • i.inv (1 : R ⧸ I))
    (hw : (w (j.inv (1 : S ⧸ J)) : N) = f c • j.inv (1 : S ⧸ J)) (r : ℕ) :
    let : Algebra R K := (q.comp f).toAlgebra
    let : Algebra S K := q.toAlgebra
    pointTorSemilinearEulerTrace K R α hR v r = pointTorSemilinearEulerTrace K S β hS w r := by
  let : Algebra R K := (q.comp f).toAlgebra
  let : Algebra S K := q.toAlgebra
  subst J
  obtain ⟨hI, hIφ⟩ := exists_quotientWeightedSemilinear_intertwining I α i v c hc hv
  obtain ⟨hJ, hJφ⟩ := exists_quotientWeightedSemilinear_intertwining (I.map f) β j w (f c) (hc.map f) hw
  unfold pointTorSemilinearEulerTrace
  simp only
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (((-1 : K) ^ d) * ·) ?_
  have hLeft := trace_pointTorSemilinearAction_eq_of_intertwining (algebraMap K R) α hR i v _ hIφ d
  have hRight := trace_pointTorSemilinearAction_eq_of_intertwining (algebraMap K S) β hS j w _ hJφ d
  exact hLeft.trans ((trace_pointTor_weightedQuotient_flatBaseChange f q hf
    (algebraMap K R) (algebraMap K S) hsR hsS α β h hR hS I hI c d).trans hRight.symm)

end QtSelection.Geometry.Character
