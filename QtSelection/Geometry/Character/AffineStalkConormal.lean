import QtSelection.Geometry.Character.AffinePointStalkSquare
import QtSelection.Geometry.Character.PointConormalLocalizingMaps

/-!
# A chart conormal comparison on the literal stalks

The actual stalk map has the same point conormal fiber as the affine
defining map. Its normal tangent quotient uses the same ambient
coordinates and the same pairing with equations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open TraceBridge

universe u


variable {K W : Type u} [Field K] [AddCommGroup W] [Module K W]
  {X Y : Scheme.{u}} (j : X ⟶ Y)
  (πX : X ⟶ Spec (CommRingCat.of K)) (πY : Y ⟶ Spec (CommRingCat.of K))
  (z : Spec (CommRingCat.of K) ⟶ X) (V : Submodule K W)
  (geom : W → (Spec (CommRingCat.of (DualNumber K)) ⟶ Y))

/-- The exact algebra maps and normal tangent pairing on the two literal
stalks of a rational point. -/
abbrev StalkConormalPresentation : Prop :=
  let x := z (IsLocalRing.closedPoint K)
  let S := Y.presheaf.stalk (j x)
  let R := X.presheaf.stalk x
  ∃ (aK : Algebra K S) (bK : Algebra K R),
    let : Algebra K S := aK
    let : Algebra K R := bK
    ∃ (f : S →ₐ[K] R) (e : R →ₐ[K] K)
      (τ : PointDerivation (e.comp f) ≃ₗ[K] W)
      (c : PointConormalFiber f e ≃ₗ[K] Module.Dual K (W ⧸ V)),
      f.toRingHom = (j.stalkMap x).hom ∧
      e.toRingHom = (Scheme.stalkClosedPointTo z).hom ∧
      (e.comp f).toRingHom = (Scheme.stalkClosedPointTo (z ≫ j)).hom ∧
      Spec.algebraMap K S = Y.fromSpecStalk (j x) ≫ πY ∧
      Spec.algebraMap K R = X.fromSpecStalk x ≫ πX ∧
      (∀ d : PointDerivation (e.comp f),
        Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp f) d).toRingHom) ≫
          Y.fromSpecStalk (j x) = geom (τ d)) ∧
      ∀ (d : PointDerivation (e.comp f)) (s : K) (r : RingHom.ker f.toRingHom),
        let : Algebra S K := (e.comp f).toRingHom.toAlgebra
        c (s ⊗ₜ[S] r) (V.mkQ (τ d)) = s * d r

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The conormal comparison of compatible affine charts transports to
the actual stalks, including its geometric tangent map. -/
theorem affineOpenSquare_stalkConormalPresentation
    (a : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion a]
    (b : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion b]
    (ha : a ≫ πY = Spec.algebraMap K A) (hb : b ≫ πX = Spec.algebraMap K B)
    (f : A →ₐ[K] B) (hf : Function.Surjective f)
    (hComm : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = b ≫ j)
    (e : B →ₐ[K] K) (τ : PointDerivation (e.comp f) ≃ₗ[K] W)
    (c : PointConormalFiber f e ≃ₗ[K] Module.Dual K (W ⧸ V))
    (hτ : ∀ d : PointDerivation (e.comp f),
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp f) d).toRingHom) ≫ a =
        geom (τ d))
    (hc : ∀ (d : PointDerivation (e.comp f)) (s : K) (r : RingHom.ker f.toRingHom),
      let : Algebra A K := (e.comp f).toRingHom.toAlgebra
      c (s ⊗ₜ[A] r) (V.mkQ (τ d)) = s * d r) :
    StalkConormalPresentation j πX πY (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b) V geom := by
  let y : PrimeSpectrum B := (Spec.map (CommRingCat.ofHom e.toRingHom)) (IsLocalRing.closedPoint K)
  let S := Y.presheaf.stalk (j (b y))
  let R := X.presheaf.stalk (b y)
  let α := ambientAffineGermOfCommSq j a b f.toRingHom hComm y
  let β := affineOpenStalkRingHom b y
  let aK : Algebra K S := (α.comp (algebraMap K A)).toAlgebra
  let bK : Algebra K R := affinePointStalkAlgebra b e
  let : Algebra K S := aK
  let : Algebra K R := bK
  let : Algebra A S := α.toAlgebra
  let : Algebra B R := β.toAlgebra
  let : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq' rfl
  let M := (y.comap f.toRingHom).asIdeal.primeCompl
  let N := y.asIdeal.primeCompl
  let : IsLocalization M S := ambientAffineGermOfCommSq_isLocalization j a b f.toRingHom hComm y
  let : IsLocalization N R := affineOpenStalkRingHom_isLocalization b y
  have hMN : M.map f.toRingHom = N :=
    Submonoid.map_comap_eq_of_surjective hf N
  have hfStalk : (j.stalkMap (b y)).hom.comp α = β.comp f.toRingHom :=
    stalkMap_comp_ambientAffineGermOfCommSq j a b f.toRingHom hComm y
  let f' : S →ₐ[K] R :=
    { toRingHom := (j.stalkMap (b y)).hom
      commutes' k := by
        change (j.stalkMap (b y)).hom (α (algebraMap K A k)) =
          β (algebraMap K B k)
        exact (DFunLike.congr_fun hfStalk (algebraMap K A k)).trans
          (congrArg β (f.commutes k)) }
  let e' : R →ₐ[K] K := affinePointStalkEval b e
  let α' : A →ₐ[K] S := IsScalarTower.toAlgHom K A S
  have hPoint : (e'.comp f').comp α' = e.comp f := by
    apply AlgHom.ext
    intro x
    change e' ((j.stalkMap (b y)).hom (α x)) = e (f x)
    rw [show (j.stalkMap (b y)).hom (α x) = β (f x) from DFunLike.congr_fun hfStalk x]
    exact DFunLike.congr_fun (stalkClosedPointTo_comp_affineOpenStalkRingHom b e) (f x)
  have hEtale : α'.toRingHom.FormallyEtale :=
    formallyEtale_toAlgHom_of_isLocalization M
  let τ' := (pointDerivationEquivOfFormallyEtaleHom α' hEtale
    (e.comp f) (e'.comp f') hPoint).trans τ
  obtain ⟨w, hw⟩ := exists_pointConormalFiberEquiv_of_localizing_maps
    f f' e e' hfStalk M N hMN hPoint
  have hSpec : Spec.map (CommRingCat.ofHom α'.toRingHom) ≫ a = Y.fromSpecStalk (j (b y)) :=
    specMap_ambientAffineGermOfCommSq j a b f.toRingHom hComm y
  have hBase : Spec.algebraMap K S = Y.fromSpecStalk (j (b y)) ≫ πY := by
    change Spec.map (CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom α) = _
    rw [Spec.map_comp]
    change Spec.map (CommRingCat.ofHom α'.toRingHom) ≫ Spec.algebraMap K A = _
    exact (congrArg (Spec.map (CommRingCat.ofHom α'.toRingHom) ≫ ·) ha.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ πY) hSpec))
  refine ⟨aK, bK, f', e', τ', w.symm.trans c, rfl, rfl, ?_, hBase,
    specAlgebraMap_affinePointStalkAlgebra b e πX hb, ?_, ?_⟩
  · exact congrArg CommRingCat.Hom.hom
      (Scheme.stalkClosedPointTo_comp (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b) j).symm
  · intro d
    let dSpec := Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e'.comp f') d).toRingHom)
    calc
      _ = dSpec ≫ Spec.map (CommRingCat.ofHom α'.toRingHom) ≫ a :=
        congrArg (dSpec ≫ ·) hSpec.symm
      _ = _ := geometricPointDerivationEquiv_formallyEtaleHom α' hEtale (e.comp f)
        (e'.comp f') hPoint τ a geom hτ d
  · intro d s r
    exact conormalComparison_formallyEtaleHom_tmul α' hEtale hPoint
      (localizedAlgebraMap_mem_ker f f' hfStalk) V τ c hc w hw d s r

end QtSelection.Geometry.Character
