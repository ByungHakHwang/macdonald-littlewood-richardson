import QtSelection.Geometry.Cohomology.NativeOrderedCechHomology
import QtSelection.Upstream.Stacks.Cohomology.CechBasisDegreeOne
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-!
# Global sections and native ordered Čech cocycles

Simultaneous restriction identifies the global sections of a scheme module
with the native degree-zero ordered Čech cycles. The identification retains
the scalar action induced by the structure morphism to the affine base.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Scheme.Modules
open Stacks.Cohomology.Basis Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  (M : X.Modules) (K : X.OrderedAffineCover)

local notation "S" => toOModulePresheaf f M

private def nativeVertex (i : K.ι) : K.Idx 0 :=
  ⟨fun _ => i, fun a b h => False.elim ((ne_of_lt h) ((Fin.eq_zero a).trans (Fin.eq_zero b).symm))⟩

private theorem nativeVertex_val_zero (s : K.Idx 0) : nativeVertex K (s.val 0) = s :=
  Subtype.ext (funext fun j => congrArg s.val (Fin.eq_zero j).symm)

private theorem nativeVertex_inter (i : K.ι) : K.inter (nativeVertex K i) = K.U i :=
  le_antisymm (K.inter_le (nativeVertex K i) 0) (le_iInf fun _ => le_rfl)

/-- Restriction of global sections to the vertices of the actual ordered Čech complex. -/
def nativeGlobalSectionsToCechZero : sectionModuleOverBase f M ⊤ →ₗ[R] (S).H0 K :=
  (LinearMap.pi fun s : K.Idx 0 => (S).res (le_top : K.inter s ≤ ⊤)).codRestrict _ fun x => by
    apply LinearMap.mem_ker.mpr
    funext s
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      LinearMap.pi_apply, Pi.zero_apply]
    rw [OModulePresheaf.res_res, OModulePresheaf.res_res, add_neg_cancel]

@[simp]
theorem nativeGlobalSectionsToCechZero_apply (x : sectionModuleOverBase f M ⊤) (s : K.Idx 0) :
    (nativeGlobalSectionsToCechZero f M K x).val s = (S).res (le_top : K.inter s ≤ ⊤) x := rfl

private theorem nativeCechZero_compatible_ordered (z : (S).H0 K) {i j : K.ι} (hij : i < j)
    (W : X.Opens) (hi : W ≤ K.inter (nativeVertex K i)) (hj : W ≤ K.inter (nativeVertex K j)) :
    (S).res hi (z.val (nativeVertex K i)) = (S).res hj (z.val (nativeVertex K j)) := by
  let s : K.Idx 1 := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have h0 : K.face s 0 = nativeVertex K j :=
    Subtype.ext (funext fun t => Fin.eq_zero t ▸ rfl)
  have h1 : K.face s 1 = nativeVertex K i :=
    Subtype.ext (funext fun t => Fin.eq_zero t ▸ rfl)
  have hW : W ≤ K.inter s := by
    refine le_iInf fun t => ?_
    fin_cases t
    · exact hi.trans (K.inter_le (nativeVertex K i) 0)
    · exact hj.trans (K.inter_le (nativeVertex K j) 0)
  have hclosed : (S).d K 0 z.val s = 0 :=
    congrFun (LinearMap.mem_ker.mp z.property) s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at hclosed
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul] at hclosed
  have he := congrArg ((S).res hW) (add_neg_eq_zero.mp hclosed)
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res] at he
  have hres (a b : K.Idx 0) (h : a = b) (ha : W ≤ K.inter a) (hb : W ≤ K.inter b) :
      (S).res ha (z.val a) = (S).res hb (z.val b) := by subst b; rfl
  exact (hres _ _ h1 _ hi).symm.trans (he.symm.trans (hres _ _ h0 _ hj))

private theorem nativeCechZero_compatible (z : (S).H0 K) (i j : K.ι)
    (W : X.Opens) (hi : W ≤ K.inter (nativeVertex K i)) (hj : W ≤ K.inter (nativeVertex K j)) :
    (S).res hi (z.val (nativeVertex K i)) = (S).res hj (z.val (nativeVertex K j)) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact nativeCechZero_compatible_ordered f M K z h W hi hj
  · rfl
  · exact (nativeCechZero_compatible_ordered f M K z h W hj hi).symm

private theorem nativeGlobalSectionsToCechZero_bijective :
    Function.Bijective (nativeGlobalSectionsToCechZero f M K) := by
  let F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    ⟨M.presheaf, M.isSheaf⟩
  let V (i : K.ι) := K.inter (nativeVertex K i)
  have hcover : (⊤ : X.Opens) ≤ ⨆ i, V i := by
    rw [iSup_congr (nativeVertex_inter K), K.iSup_eq_top]
  constructor
  · intro x y hxy
    apply eq_of_res_eq F V (fun _ => le_top) hcover x y
    intro i
    exact congrArg (fun z : (S).H0 K => z.val (nativeVertex K i)) hxy
  · intro z
    obtain ⟨x, hx⟩ := exists_res_eq_of_compatible F V (fun _ => le_top) hcover
      (fun i => z.val (nativeVertex K i)) (nativeCechZero_compatible f M K z)
    refine ⟨x, Subtype.ext (funext fun s => ?_)⟩
    let P (t : K.Idx 0) := (nativeGlobalSectionsToCechZero f M K x).val t = z.val t
    exact Eq.mp (congrArg P (nativeVertex_val_zero K s)) (hx (s.val 0))

/-- The native ordered Čech cocycles in degree zero are the actual global sections,
with their original scalar action over the affine base. -/
def nativeGlobalSectionsCechZeroEquiv : sectionModuleOverBase f M ⊤ ≃ₗ[R] (S).H0 K :=
  LinearEquiv.ofBijective (nativeGlobalSectionsToCechZero f M K)
    (nativeGlobalSectionsToCechZero_bijective f M K)

/-- Degree-zero categorical Čech cohomology is the actual global
section module with its original base-ring action. -/
def coordinateHomologyZeroGlobalSectionsIso :
    (complex K.U (sectionFunctor S)).homology 0 ≅ sectionModuleOverBase f M ⊤ :=
  coordinateHomologyZeroIso (S) K ≪≫ (nativeGlobalSectionsCechZeroEquiv f M K).symm.toModuleIso

open CategoryTheory.Limits

local notation "C" => complex K.U (sectionFunctor (S))

private def homologyZeroInclusion (D : CochainComplex (ModuleCat R) ℕ) :
    D.homology 0 ⟶ D.X 0 := D.isoHomologyπ₀.inv ≫ D.iCycles 0

private theorem homologyZeroInclusion_naturality
    {D D' : CochainComplex (ModuleCat R) ℕ} (φ : D ⟶ D') :
    HomologicalComplex.homologyMap φ 0 ≫ homologyZeroInclusion D' =
      homologyZeroInclusion D ≫ φ.f 0 := by
  simp only [homologyZeroInclusion, Category.assoc]
  rw [← Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality,
    Category.assoc, HomologicalComplex.cyclesMap_i]

@[reassoc]
private theorem coordinateHomologyZeroGlobalSectionsIso_inv_inclusion :
    (coordinateHomologyZeroGlobalSectionsIso f M K).inv ≫ homologyZeroInclusion (C) =
      (nativeGlobalSectionsCechZeroEquiv f M K).toModuleIso.hom ≫
        ModuleCat.ofHom ((S).H0 K).subtype ≫ (coordinateCochainIso (S) K 0).inv := by
  simp only [coordinateHomologyZeroGlobalSectionsIso, coordinateHomologyZeroIso, Iso.trans_inv,
    Category.assoc]
  change _ ≫ _ ≫ HomologicalComplex.homologyMap (coordinateComplexIso (S) K).inv 0 ≫
    homologyZeroInclusion (C) = _
  rw [homologyZeroInclusion_naturality]
  simp only [homologyZeroInclusion, Category.assoc, nativeHomologyZeroIso_inv_iCycles_assoc]
  rfl

@[reassoc]
private theorem coordinateHomologyZeroGlobalSectionsIso_inv_projection (s : Index K.ι 0) :
    (coordinateHomologyZeroGlobalSectionsIso f M K).inv ≫ homologyZeroInclusion (C) ≫
        projection K.U (sectionFunctor (S)) s =
      ModuleCat.ofHom ((S).res (le_top : inter K.U s.val ≤ ⊤)) := by
  erw [coordinateHomologyZeroGlobalSectionsIso_inv_inclusion_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z := nativeGlobalSectionsCechZeroEquiv f M K x
  let E := coordinateCochainIso (S) K 0
  let i : K.Idx 0 := s
  let y := E.inv.hom z.val
  let a : (S).obj (inter K.U s.val) := (projection K.U (sectionFunctor (S)) s).hom y
  change a = (S).res (le_top : inter K.U s.val ≤ ⊤) x
  have hE : E.hom.hom y i = z.val i := by
    have h := congrArg (fun g : ModuleCat.of R ((S).cochain K 0) ⟶ ModuleCat.of R ((S).cochain K 0) =>
      g.hom z.val i) E.inv_hom_id
    exact h
  have h := (coordinateCochainIso_apply (S) K 0 y i).symm.trans hE
  change (S).res (inter_eq K i).ge a = (S).res (le_top : K.inter i ≤ ⊤) x at h
  calc
    a = (S).res (inter_eq K i).le ((S).res (inter_eq K i).ge a) :=
      (((S).res_res (inter_eq K i).le (inter_eq K i).ge a).trans
        ((S).res_refl_apply _ a)).symm
    _ = (S).res (inter_eq K i).le ((S).res (le_top : K.inter i ≤ ⊤) x) :=
      congrArg ((S).res (inter_eq K i).le) h
    _ = _ := (S).res_res (inter_eq K i).le (le_top : K.inter i ≤ ⊤) x

/-- For a morphism of the section presheaves, the direction from global
sections to degree-zero categorical Čech cohomology is natural. -/
theorem coordinateHomologyZeroGlobalSectionsIso_inv_naturality {M' : X.Modules}
    (φ : sectionFunctor (S) ⟶ sectionFunctor (toOModulePresheaf f M')) :
    φ.app (op ⊤) ≫ (coordinateHomologyZeroGlobalSectionsIso f M' K).inv =
      (coordinateHomologyZeroGlobalSectionsIso f M K).inv ≫
        HomologicalComplex.homologyMap (map K.U φ) 0 := by
  let C' := complex K.U (sectionFunctor (toOModulePresheaf f M'))
  let ψ : sectionModuleOverBase f M ⊤ ⟶ sectionModuleOverBase f M' ⊤ := φ.app (op ⊤)
  let E := (coordinateHomologyZeroGlobalSectionsIso f M K).inv
  let E' := (coordinateHomologyZeroGlobalSectionsIso f M' K).inv
  let T : (C) ⟶ C' := map K.U φ
  let H := HomologicalComplex.homologyMap T 0
  have : Mono (homologyZeroInclusion C') := mono_comp _ _
  apply (cancel_mono (homologyZeroInclusion C')).mp
  change (ψ ≫ E') ≫ homologyZeroInclusion C' = (E ≫ H) ≫ homologyZeroInclusion C'
  have h : ψ ≫ E' ≫ homologyZeroInclusion C' = E ≫ homologyZeroInclusion (C) ≫ T.f 0 := by
    apply Limits.Pi.hom_ext
    intro s
    let Z := inter K.U s.val
    let V := (sectionFunctor (S)).obj (op Z)
    let V' := (sectionFunctor (toOModulePresheaf f M')).obj (op Z)
    let pr : (C).X 0 ⟶ V := projection K.U (sectionFunctor (S)) s
    let pr' : C'.X 0 ⟶ V' := projection K.U (sectionFunctor (toOModulePresheaf f M')) s
    let g : op (⊤ : X.Opens) ⟶ op Z := (homOfLE (le_top : Z ≤ ⊤)).op
    let q : sectionModuleOverBase f M ⊤ ⟶ V := (sectionFunctor (S)).map g
    let q' : sectionModuleOverBase f M' ⊤ ⟶ V' := (sectionFunctor (toOModulePresheaf f M')).map g
    let φz := φ.app (op Z)
    have hL : E' ≫ homologyZeroInclusion C' ≫ pr' = q' :=
      coordinateHomologyZeroGlobalSectionsIso_inv_projection f M' K s
    have hR : E ≫ homologyZeroInclusion (C) ≫ pr = q :=
      coordinateHomologyZeroGlobalSectionsIso_inv_projection f M K s
    have hT : T.f 0 ≫ pr' = pr ≫ φz := mapDegree_projection K.U φ 0 s
    have hNat : ψ ≫ q' = q ≫ φz := (φ.naturality g).symm
    change (ψ ≫ E' ≫ homologyZeroInclusion C') ≫ pr' =
      (E ≫ homologyZeroInclusion (C) ≫ T.f 0) ≫ pr'
    calc
      _ = ψ ≫ E' ≫ homologyZeroInclusion C' ≫ pr' := by simp only [Category.assoc]
      _ = ψ ≫ q' := congrArg (ψ ≫ ·) hL
      _ = q ≫ φz := hNat
      _ = (E ≫ homologyZeroInclusion (C) ≫ pr) ≫ φz := congrArg (· ≫ φz) hR.symm
      _ = E ≫ homologyZeroInclusion (C) ≫ (pr ≫ φz) := by simp only [Category.assoc]
      _ = E ≫ homologyZeroInclusion (C) ≫ (T.f 0 ≫ pr') := congrArg (fun v => E ≫ homologyZeroInclusion (C) ≫ v) hT.symm
      _ = _ := by simp only [Category.assoc]
  calc
    _ = ψ ≫ E' ≫ homologyZeroInclusion C' := Category.assoc _ _ _
    _ = E ≫ homologyZeroInclusion (C) ≫ T.f 0 := h
    _ = E ≫ H ≫ homologyZeroInclusion C' := congrArg (E ≫ ·) (homologyZeroInclusion_naturality T).symm
    _ = _ := (Category.assoc _ _ _).symm

end QtSelection.Geometry.Cohomology.IncreasingCech
