import QtSelection.Geometry.Character.ActualGraphLocalTor
import QtSelection.Geometry.Character.ClosedImmersionStalkComparison

/-!
# The local Tor of the original graph immersion at a rational point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Koszul RingTheory.Sequence


variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Y" => unionGraphAmbient K hn hm h
local notation "X" => globalUnionGraphClosure K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "π" => globalUnionGraphClosureToBase K hn hm h

local notation "cp" => IsLocalRing.closedPoint K
/-- The ambient local ring at the image of a field point of the graph. -/
abbrev ambientStalkAtGraphPoint (w : Spec (CommRingCat.of K) ⟶ X) : CommRingCat.{u} :=
  (Y).presheaf.stalk (j (w cp))
local notation "S[" w "]" => ambientStalkAtGraphPoint K hn hm h w
local notation "ι[" w "]" => Scheme.Hom.stalkMap (j) (w cp)
local notation "J[" w "]" => RingHom.ker (CommRingCat.Hom.hom (ι[w]))

/-- Evaluation of a germ at the rational graph point in the ambient scheme. -/
def ambientStalkPointEval (z : Spec (CommRingCat.of K) ⟶ X) : S[z] →+* K :=
  (Scheme.stalkClosedPointTo (z ≫ j)).hom

private theorem ringEquiv_isRegular {R T : Type u} [CommRing R] [CommRing T] (e : R ≃+* T)
    (a : List R) (ha : IsRegular R a) : IsRegular T (a.map e) :=
  (e.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun r _ x ↦ map_mul e r x)).mp ha

private theorem map_ker_of_ringEquiv_square {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D) (e : C ≃+* A) (v : D ≃+* B)
    (h : f.comp e.toRingHom = v.toRingHom.comp g) :
    (RingHom.ker f).map e.symm.toRingHom = RingHom.ker g := by
  trans (RingHom.ker f).comap e.toRingHom
  · exact (Ideal.comap_symm (I := RingHom.ker f) e.symm).symm
  rw [RingHom.comap_ker, h, RingHom.ker_equiv_comp]

/-- A smooth point of the actual graph closure has regular equations in the
original ambient stalk. Their ideal is precisely the kernel of the actual
map to the graph stalk. -/
theorem exists_actualGraphStalkRegularEquations (z : Spec (CommRingCat.of K) ⟶ X) (hx : z cp ∈ (π).smoothLocus) :
    ∃ (r : ℕ) (a : Fin r → S[z]),
      Ideal.span (Set.range (finEquations a)) = J[z] ∧ IsRegular S[z] (List.ofFn a) := by
  obtain ⟨A, B, aK, bK, a, b, f, y, haOpen, hbOpen, hy, hf, hComm, _, _, hReg, _⟩ :=
    exists_affineChart_actualGraphLocalTor K hn hm h (z cp) hx
  let : Algebra K A := aK
  let : Algebra K B := bK
  let : IsOpenImmersion a := haOpen
  let : IsOpenImmersion b := hbOpen
  let T := Localization.AtPrime (y.comap f.toRingHom).asIdeal
  let I : Ideal T := (RingHom.ker f.toRingHom).map (algebraMap A T)
  obtain ⟨eY, eX, hStalk⟩ := exists_stalkIso_closedImmersionLocalAlgHom j a b f hComm y
  let e := (eY.commRingCatIsoToRingEquiv).symm
  obtain ⟨r, g, hg, hRegular⟩ := hReg
  let a₀ : Fin r → T := fun i ↦ algebraMap A T (g i)
  have hGen : Ideal.ofList (List.ofFn a₀) = I := hg
  have hgSpan : Ideal.span (Set.range (finEquations a₀)) = I := by
    rw [← hGen]
    apply congrArg Ideal.span
    ext t
    change t ∈ Set.range (finEquations a₀) ↔ t ∈ List.ofFn a₀
    rw [List.mem_ofFn']
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.down, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ULift.up i, rfl⟩
  let a₁ : Fin r → (Y).presheaf.stalk (j (b y)) := e ∘ a₀
  have hKer : I.map e.toRingHom = RingHom.ker ((j).stalkMap (b y)).hom := by
    have hk : RingHom.ker (closedImmersionLocalAlgHom f y.asIdeal) = I :=
      closedImmersionLocalAlgHom_ker f y.asIdeal hf
    rw [← hk]
    exact map_ker_of_ringEquiv_square (closedImmersionLocalAlgHom f y.asIdeal).toRingHom
      ((j).stalkMap (b y)).hom eY.commRingCatIsoToRingEquiv eX.commRingCatIsoToRingEquiv
      (congrArg CommRingCat.Hom.hom hStalk)
  have hSpan : Ideal.span (Set.range (finEquations a₁)) =
      RingHom.ker ((j).stalkMap (b y)).hom := by
    change Ideal.span (Set.range (e.toRingHom ∘ finEquations a₀)) = _
    rw [Set.range_comp, ← Ideal.map_span, hgSpan, hKer]
  have hRegular' : IsRegular ((Y).presheaf.stalk (j (b y))) (List.ofFn a₁) := by
    rw [show List.ofFn a₁ = (List.ofFn a₀).map e from List.ofFn_comp' a₀ e]
    exact ringEquiv_isRegular e (List.ofFn a₀) hRegular
  let Q : X → Prop := fun t ↦
    ∃ (r : ℕ) (c : Fin r → (Y).presheaf.stalk (j t)),
      Ideal.span (Set.range (finEquations c)) = RingHom.ker ((j).stalkMap t).hom ∧
        IsRegular ((Y).presheaf.stalk (j t)) (List.ofFn c)
  have hQ : Q (b y) := ⟨r, a₁, hSpan, hRegular'⟩
  exact Eq.mp (congrArg Q hy) hQ

end QtSelection.Geometry.MonomialChart.Atlas
