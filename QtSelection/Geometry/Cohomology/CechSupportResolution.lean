import QtSelection.Geometry.Cohomology.CechSupportChains
import QtSelection.Geometry.Cohomology.IncreasingCech
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Topology.Category.TopCat.Opens

/-!
# Projective resolutions by Čech chains

The supported tuple complexes resolve the constant diagram. Taking linear Hom into
a section diagram gives homotopy equivalent cochain complexes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology.CechSupport

universe u

variable {ι R : Type u} [LinearOrder ι] [Ring R]

/-- The constant coefficient diagram resolved by the supported Čech chains. -/
def coefficients (R ι : Type u) [Ring R] : Support ι ⥤ ModuleCat.{u} R :=
  (Functor.const (Support ι)).obj (ModuleCat.of R R)

/-- The augmentation taking the basis element of every vertex to `1`. -/
def augmentation (R ι : Type u) [Ring R] [LinearOrder ι] (v : Variant) :
    term R v ι 0 ⟶ coefficients R ι :=
  extend (support v) fun _ ↦ (1 : R)

@[simp]
theorem augmentation_app_tupleBasis (v : Variant) (s : Support ι) (x : Tuple v ι 1)
    (hx : support v x ≤ s) (r : R) :
    (augmentation R ι v).app s (tupleBasis v s x hx r) = r := by
  let a (j : Tuple v ι 1) : (coefficients R ι).obj (support v j) := (1 : R)
  exact (extend_app_basis (support v) a s ⟨x, hx⟩ r).trans (mul_one r)

/-- The first Čech boundary has zero augmentation. -/
theorem d_augmentation (v : Variant) : d R v ι 0 ≫ augmentation R ι v = 0 := by
  apply NatTrans.ext
  funext s
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro ⟨x, hx⟩ r
  change ((augmentation R ι v).app s).hom ((d R v ι 0).app s (tupleBasis v s x hx r)) = 0
  rw [d_app_tupleBasis, map_sum]
  simp only [map_zsmul]
  have ha (j : Fin 2) : ((augmentation R ι v).app s).hom
      (tupleBasis v s (face v x j) ((support_face_le v x j).trans hx) r) = r :=
    augmentation_app_tupleBasis v s _ _ r
  simp only [ha]
  change ∑ j : Fin 2, ((-1 : ℤ) ^ j.val) • r = 0
  rw [Fin.sum_univ_two]
  change (1 : ℤ) • r + (-1 : ℤ) • r = 0
  simp

private def emptyTuple (v : Variant) (ι : Type u) [LinearOrder ι] : Tuple v ι 0 :=
  ⟨Fin.elim0, by
    cases v with
    | all => trivial
    | increasing => intro i; exact Fin.elim0 i⟩

private theorem face_eq_emptyTuple (v : Variant) {T : Type u} [LinearOrder T] (x : Tuple v T 1)
    (i : Fin 1) : face v x i = emptyTuple v T := Subtype.ext (funext fun j ↦ Fin.elim0 j)

private theorem localize_augmentation (v : Variant) (s : Support ι)
    (z : (term R v ι 0).obj s) :
    localBoundary R v s 0 (localize v s 0 z) =
      Finsupp.single (emptyTuple v (↥s.val)) ((augmentation R ι v).app s z) := by
  have h : (localBoundary R v s 0).comp (localize v s 0).toLinearMap =
      (Finsupp.lsingle (emptyTuple v (↥s.val))).comp ((augmentation R ι v).app s).hom := by
    apply Finsupp.lhom_ext
    intro ⟨x, hx⟩ r
    change localBoundary R v s 0 (localize v s 0 (tupleBasis v s x hx r)) =
      Finsupp.single (emptyTuple v (↥s.val)) ((augmentation R ι v).app s (tupleBasis v s x hx r))
    rw [localize_tupleBasis, localBoundary_single, augmentation_app_tupleBasis]
    simp only [face_eq_emptyTuple]
    change ∑ j : Fin 1, ((-1 : ℤ) ^ j.val) • Finsupp.single (emptyTuple v (↥s.val)) r = _
    rw [Fin.sum_univ_one]
    exact one_zsmul _
  exact LinearMap.congr_fun h z

/-- Evaluated at any support, the augmentation kernel is the first boundary image. -/
theorem augmentation_app_surj_ker (v : Variant) (s : Support ι)
    (z : (term R v ι 0).obj s) (hz : (augmentation R ι v).app s z = 0) :
    ∃ w : (term R v ι 1).obj s, (d R v ι 0).app s w = z := by
  have hzero : localBoundary R v s 0 (localize v s 0 z) = 0 := by
    rw [localize_augmentation, hz, Finsupp.single_zero]
    rfl
  obtain ⟨w, hw⟩ := localBoundary_surj_ker v s 0 _ hzero
  refine ⟨(localize v s 1).symm w, (localize v s 0).injective ?_⟩
  rw [localize_d, LinearEquiv.apply_symm_apply, hw]

/-- The augmentation is surjective at every support. -/
theorem augmentation_app_surjective (v : Variant) (s : Support ι) :
    Function.Surjective ((augmentation R ι v).app s) := by
  obtain ⟨b, hb⟩ := s.property
  let x : Tuple v ι 1 := ⟨fun _ ↦ b, by
    cases v with
    | all => trivial
    | increasing =>
      intro i j hij
      rw [Fin.eq_zero i, Fin.eq_zero j] at hij
      exact (lt_irrefl 0 hij).elim⟩
  have hx : support v x ≤ s := by
    change (support v x).val ⊆ s.val
    intro a ha
    obtain ⟨j, rfl⟩ := (mem_support v x a).mp ha
    exact hb
  intro r
  change R at r
  exact ⟨tupleBasis v s x hx r, augmentation_app_tupleBasis v s x hx r⟩

/-- A short complex of diagrams is exact if it is exact at every object. -/
theorem exact_diagram_of_exact_app {D : Type u} [Category.{u} D]
    (S : ShortComplex (D ⥤ ModuleCat.{u} R))
    (h : ∀ s : D, (S.map ((evaluation D (ModuleCat.{u} R)).obj s)).Exact) : S.Exact := by
  apply (S.exact_iff_isZero_homology).mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext s
  let e := (evaluation D (ModuleCat.{u} R)).obj s
  have hz : IsZero ((S.map e).homology) := ((S.map e).exact_iff_isZero_homology).mp (h s)
  have hzs : IsZero (e.obj S.homology) := hz.of_iso (S.mapHomologyIso e).symm
  exact hzs.eq_of_src _ _

/-- Positive exactness of the complex in the diagram category. -/
theorem exact_positive (v : Variant) (n : ℕ) :
    (ShortComplex.mk (d R v ι (n + 1)) (d R v ι n) (d_squared v n)).Exact := by
  apply exact_diagram_of_exact_app
  intro s
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro z hz
  exact d_app_surj_ker v s n z hz

/-- Exactness of the final augmented sequence in the diagram category. -/
theorem exact_augmentation (v : Variant) :
    (ShortComplex.mk (d R v ι 0) (augmentation R ι v) (d_augmentation (R := R) (ι := ι) v)).Exact := by
  apply exact_diagram_of_exact_app
  intro s
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro z hz
  exact augmentation_app_surj_ker v s z hz

instance augmentation_epi (v : Variant) : Epi (augmentation R ι v) :=
  (NatTrans.epi_iff_epi_app _).2 fun s ↦ (ModuleCat.epi_iff_surjective _).2 (augmentation_app_surjective v s)

end QtSelection.Geometry.Cohomology.CechSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

namespace QtSelection.Geometry.Cohomology.CechSupport

universe u

variable {ι R : Type u} [LinearOrder ι] [CommRing R]

@[simp]
theorem complex_d (v : Variant) (n : ℕ) : (complex R v ι).d (n + 1) n = d R v ι n := by
  change ChainComplex.of.d (term R v ι) (d R v ι) (n + 1) n = _
  exact ChainComplex.of_d (term R v ι) (d R v ι) n

/-- The chain map to the constant coefficient diagram in degree zero. -/
def augmentationChain (R ι : Type u) [CommRing R] [LinearOrder ι] (v : Variant) :
    complex R v ι ⟶ (ChainComplex.single₀ (Support ι ⥤ ModuleCat.{u} R)).obj (coefficients R ι) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨augmentation R ι v, by
    exact (congrArg (fun f => f ≫ augmentation R ι v) (complex_d (R:=R) (ι:=ι) v 0)).trans
      (d_augmentation v)⟩

@[simp]
theorem augmentationChain_f_zero (v : Variant) :
    (augmentationChain R ι v).f 0 = augmentation R ι v :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmentation is a quasi-isomorphism. -/
theorem augmentationChain_quasiIso (v : Variant) : QuasiIso (augmentationChain R ι v) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp only [shortComplexFunctor'_map_τ₂, shortComplexFunctor'_obj_f]
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        ⟨exact_augmentation (R := R) (ι := ι) v, inferInstance⟩
      refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      · exact (Category.id_comp _).trans ((complex_d (R:=R) (ι:=ι) v 0).symm.trans (Category.comp_id _).symm)
      · simp only [Iso.refl_hom, augmentationChain_f_zero]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rfl
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
    apply ((complex R v ι).exactAt_iff' (n + 1 + 1) (n + 1) n (by simp) (by simp)).2
    refine ShortComplex.exact_of_iso ?_ (exact_positive (R := R) (ι := ι) v n)
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · exact (Category.id_comp _).trans ((complex_d v (n + 1)).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans ((complex_d v n).trans (Category.comp_id _).symm)

/-- Each of the two supported tuple complexes is a projective resolution of the constant diagram. -/
def resolution (R ι : Type u) [CommRing R] [LinearOrder ι] (v : Variant) :
    ProjectiveResolution (coefficients R ι) where
  complex := complex R v ι
  projective n := supportTerm_projective (support v : Tuple v ι (n + 1) → Support ι)
  π := augmentationChain R ι v
  quasiIso := augmentationChain_quasiIso v

/-- The supported all-tuple and increasing-tuple chains are homotopy equivalent. -/
def chainHomotopyEquiv (R ι : Type u) [CommRing R] [LinearOrder ι] :
    HomotopyEquiv (complex R .all ι) (complex R .increasing ι) :=
  ProjectiveResolution.homotopyEquiv (resolution R ι .all) (resolution R ι .increasing)

abbrev Diagrams (R ι : Type u) [CommRing R] := Support ι ⥤ ModuleCat.{u} R

/-- Cochains with coefficients in a diagram are given by the degreewise linear Hom from the chain
resolution. -/
def cochains (v : Variant) (F : Diagrams R ι) : CochainComplex (ModuleCat.{u} R) ℕ :=
  (((linearYoneda R (Diagrams R ι)).obj F).mapHomologicalComplex (ComplexShape.up ℕ)).obj (complex R v ι).op

/-- The chain equivalence induces an equivalence on cochains above any diagram. -/
def cochainHomotopyEquiv (F : Diagrams R ι) :
    HomotopyEquiv (cochains .all F) (cochains .increasing F) := by
  let e := chainHomotopyEquiv R ι
  let e' : HomotopyEquiv (complex R .all ι).op (complex R .increasing ι).op := {
    hom := (opFunctor _ _).map e.inv.op
    inv := (opFunctor _ _).map e.hom.op
    homotopyHomInvId := by
      let G := opFunctor (Diagrams R ι) (ComplexShape.down ℕ)
      refine (Homotopy.ofEq ?_).trans (e.homotopyHomInvId.op.trans (Homotopy.ofEq ?_))
      · exact (G.map_comp e.inv.op e.hom.op).symm.trans (congrArg G.map (by rw [op_comp]))
      · exact (congrArg G.map (by rw [op_id])).trans (G.map_id _)
    homotopyInvHomId := by
      let G := opFunctor (Diagrams R ι) (ComplexShape.down ℕ)
      refine (Homotopy.ofEq ?_).trans (e.homotopyInvHomId.op.trans (Homotopy.ofEq ?_))
      · exact (G.map_comp e.hom.op e.inv.op).symm.trans (congrArg G.map (by rw [op_comp]))
      · exact (congrArg G.map (by rw [op_id])).trans (G.map_id _)
  }
  exact ((linearYoneda R (Diagrams R ι)).obj F).mapHomotopyEquiv e'

end QtSelection.Geometry.Cohomology.CechSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.CechSupport

universe u

variable {ι R X : Type u} [LinearOrder ι] [CommRing R] [TopologicalSpace X]

/-- The intersection indexed by a nonempty support of chart indices. -/
def supportInter (U : ι → Opens X) (s : Support ι) : Opens X :=
  ⨅ i : ↥s.val, U i.val

omit [LinearOrder ι] in
theorem supportInter_antitone (U : ι → Opens X) : Antitone (supportInter U) := by
  intro s t h
  refine le_iInf fun i ↦ ?_
  exact iInf_le (fun j : ↥t.val ↦ U j.val) ⟨i.val, h i.property⟩

/-- Sections on the supported intersections form a covariant diagram. -/
def sectionDiagram (U : ι → Opens X) (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) : Diagrams R ι where
  obj s := P.obj (op (supportInter U s))
  map g := P.map (homOfLE (supportInter_antitone U (leOfHom g))).op
  map_id s := P.map_id (op (supportInter U s))
  map_comp _ _ := P.map_comp _ _

/-- The support intersection equals the intersection indexed by the full tuple. -/
theorem supportInter_eq_inter (U : ι → Opens X) (v : Variant) {n : ℕ} (x : Tuple v ι (n + 1)) :
    supportInter U (support v x) = inter U x.val := by
  rw [inter_eq_iInf]
  apply le_antisymm
  · apply le_iInf
    intro i
    exact iInf_le (fun j : ↥(support v x).val ↦ U j.val)
      ⟨x.val i, (mem_support v x _).mpr ⟨i, rfl⟩⟩
  · apply le_iInf
    intro i
    obtain ⟨j, hj⟩ := (mem_support v x i.val).mp i.property
    simpa only [hj] using iInf_le (fun k ↦ U (x.val k)) j

/-- Degreewise linear evaluation at the tuple basis computes all supported cochains. -/
def cochainLinearEquiv (v : Variant) (F : Diagrams R ι) (n : ℕ) :
    ((cochains v F).X n) ≃ₗ[R] (∀ x : Tuple v ι (n + 1), F.obj (support v x)) where
  toFun f := evaluate (support v) f
  invFun a := extend (support v) a
  left_inv := extend_evaluate _
  right_inv a := funext (evaluate_extend _ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem app_tupleBasis_one (v : Variant) (F : Diagrams R ι) {n : ℕ}
    (f : term R v ι n ⟶ F) (s : Support ι) (x : Tuple v ι (n + 1)) (hx : support v x ≤ s) :
    f.app s (tupleBasis v s x hx (1 : R)) = F.map (homOfLE hx) (evaluate (support v) f x) := by
  have h := congrArg (fun g : term R v ι n ⟶ F ↦ g.app s (tupleBasis v s x hx (1 : R)))
    (extend_evaluate (support v) f).symm
  exact h.trans ((extend_app_basis (support v) (evaluate (support v) f) s ⟨x, hx⟩ 1).trans (one_smul _ _))

/-- The differential on the degreewise linear Hom of the supported resolution. -/
theorem cochains_d_apply (v : Variant) (F : Diagrams R ι) (n : ℕ)
    (f : (cochains v F).X n) (x : Tuple v ι (n + 2)) :
    cochainLinearEquiv v F (n + 1) (((cochains v F).d n (n + 1)) f) x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        F.map (homOfLE (support_face_le v x i)) (cochainLinearEquiv v F n f (face v x i)) := by
  let s := support v x
  let f' : term R v ι n ⟶ F := f
  change evaluate (support v) ((complex R v ι).d (n + 1) n ≫ f') x = _
  rw [complex_d]
  change (f'.app s).hom ((d R v ι n).app s (tupleBasis v s x le_rfl (1 : R))) = _
  rw [d_app_tupleBasis, map_sum]
  simp only [map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (((-1 : ℤ) ^ i.val) • ·) (app_tupleBasis_one v F f' s _ _)

end QtSelection.Geometry.Cohomology.CechSupport
