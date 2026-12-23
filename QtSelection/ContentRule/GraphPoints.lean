import QtSelection.ContentRule.GraphTangents
import QtSelection.ContentRule.SplitValues
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Trace.Basic

/-!
# Points of the union graph over an algebra

Let `T` be a triple of diagrams. We prove two statements on points of the union graph over an
algebra which are given by three ideals whose quotients have the standard monomials of `T` as bases.
If the Littlewood–Richardson coefficient of `T` is one, then two tangent vectors at the monomial
point of `T` are the reductions of one point over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)`. For every point,
the trace of `y` on the quotient of the output is the sum of the traces on the quotients of the
inputs.

For the first statement, the union graph is smooth at the monomial point. The tangent vectors have
the same constant part, so they give a point over `ℂ[e₁, e₂] / (e₁ ^ 2, e₁ e₂, e₂ ^ 2)`, which
extends by smoothness. The standard monomials form bases by the Nakayama lemma. For the second
statement, the traces are additive over the disjoint pairs, where the quotient of the output is the
product of the quotients of the inputs. The union graph is the scheme-theoretic image of the space
of disjoint pairs, so an element of a local ring of the graph vanishes if it vanishes over the
disjoint pairs.
-/

noncomputable section

namespace QtSelection.ContentRule

/-! ### Two square-zero parameters -/

section BiDual

open TrivSqZeroExt

/-- Two points of a smooth algebra with values in quotients of `B` come from one point with values
in `B` if the products of two elements in both kernels vanish. -/
private theorem exists_lift_pair {k R B C₁ C₂ : Type*} [CommRing k] [CommRing R] [CommRing B]
    [CommRing C₁] [CommRing C₂] [Algebra k R] [Algebra k B] [Algebra k C₁] [Algebra k C₂]
    [Algebra.FormallySmooth k R] (p₁ : B →ₐ[k] C₁) (p₂ : B →ₐ[k] C₂)
    (hp : ∀ z w, p₁ z = 0 → p₂ z = 0 → p₁ w = 0 → p₂ w = 0 → z * w = 0) (α : R →ₐ[k] C₁)
    (β : R →ₐ[k] C₂) (h : ∀ x, ∃ z, p₁ z = α x ∧ p₂ z = β x) :
    ∃ γ : R →ₐ[k] B, p₁.comp γ = α ∧ p₂.comp γ = β := by
  let π := p₁.prod p₂
  let f : R →ₐ[k] π.range := (α.prod β).codRestrict π.range fun x ↦
    have ⟨z, h₁, h₂⟩ := h x
    ⟨z, Prod.ext h₁ h₂⟩
  have hπ : IsNilpotent (RingHom.ker π.rangeRestrict) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro z hz w hw
    replace hz : π z = 0 := congrArg Subtype.val hz
    replace hw : π w = 0 := congrArg Subtype.val hw
    exact hp z w (congrArg Prod.fst hz) (congrArg Prod.snd hz) (congrArg Prod.fst hw)
      (congrArg Prod.snd hw)
  have hγ (x) := congrArg Subtype.val
    (Algebra.FormallySmooth.liftOfSurjective_apply f _ π.rangeRestrict_surjective hπ x)
  exact ⟨_, AlgHom.ext fun x ↦ congrArg Prod.fst (hγ x),
    AlgHom.ext fun x ↦ congrArg Prod.snd (hγ x)⟩

/-- The reduction modulo the second parameter. -/
private def BiDual.modSecond : BiDual →ₐ[ℂ] DualNumber ℂ := fstHom ℂ (DualNumber ℂ) (DualNumber ℂ)

/-- The reduction modulo the first parameter. -/
private def BiDual.modFirst : BiDual →ₐ[ℂ] DualNumber ℂ where
  toFun z := ⟨z.fst.fst, z.snd.fst⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem ker_eq_span {B C : Type*} [CommRing B] [CommRing C] (ρ : B →+* C) {s : B}
    (hs : ρ s = 0) (h : ∀ z, ρ z = 0 → ∃ w, z = s * w) : RingHom.ker ρ = .span {s} := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨h z, ?_⟩
  rintro ⟨w, rfl⟩
  rw [map_mul, hs, zero_mul]

private theorem BiDual.ker_modSecond :
    RingHom.ker BiDual.modSecond.toRingHom = .span {BiDual.second} :=
  ker_eq_span (B := BiDual) (C := DualNumber ℂ) _ rfl fun z hz ↦ ⟨inl z.snd, by
    have hz : z.fst = 0 := hz
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [BiDual.second, hz]⟩

private theorem BiDual.ker_modFirst :
    RingHom.ker BiDual.modFirst.toRingHom = .span {BiDual.first} :=
  ker_eq_span (B := BiDual) (C := DualNumber ℂ) _ rfl fun z hz ↦
    ⟨inl (inl z.fst.snd) + inr (inl z.snd.snd), by
      have h₁ : z.fst.fst = 0 := congrArg TrivSqZeroExt.fst hz
      have h₂ : z.snd.fst = 0 := congrArg TrivSqZeroExt.snd hz
      refine TrivSqZeroExt.ext (TrivSqZeroExt.ext ?_ ?_) (TrivSqZeroExt.ext ?_ ?_) <;>
        simp [BiDual.first, h₁, h₂]⟩

private instance : IsLocalRing BiDual :=
  let f : BiDual →+* DualNumber ℂ := BiDual.modSecond.toRingHom
  have : IsLocalHom f := ⟨fun _ h ↦ isUnit_iff_isUnit_fst.mpr h⟩
  f.domain_isLocalRing

/-- Two first-order points of a smooth algebra with the same constant part are the reductions of
one point. -/
private theorem exists_biDual_point {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra.FormallySmooth ℂ R] (α β : R →ₐ[ℂ] DualNumber ℂ) (h : ∀ x, (α x).fst = (β x).fst) :
    ∃ γ : R →ₐ[ℂ] BiDual, BiDual.modSecond.comp γ = α ∧ BiDual.modFirst.comp γ = β := by
  refine exists_lift_pair (B := BiDual) BiDual.modSecond BiDual.modFirst (fun z w hz _ hw _ ↦ ?_)
    α β fun x ↦ ⟨inl (α x) + inr (inl (β x).snd), ?_, ?_⟩
  · have hz : z.fst = 0 := hz
    have hw : w.fst = 0 := hw
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hz, hw]
  · exact (fst_add _ _).trans (add_zero _)
  · refine TrivSqZeroExt.ext ?_ ?_
    · exact (congrArg TrivSqZeroExt.fst (add_zero (α x))).trans (h x)
    · exact congrArg TrivSqZeroExt.fst (zero_add (inl (β x).snd : DualNumber ℂ))

end BiDual

open AlgebraicGeometry CategoryTheory
open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication
open Geometry.MonomialChart.Atlas RowPolynomials
open Geometry.QuadraticChart (PlaneVar)

/-! ### Families of ideals and points of the union graph -/

section Points

set_option backward.isDefEq.respectTransparency false

section

open CategoryTheory.Limits

variable {k R R' : Type} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  {n m l : ℕ}

private theorem familyToHilbert_natural (F : AffineFamily PlaneVar R n) (a : R →ₐ[k] R') :
    familyToHilbert k (F.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ familyToHilbert k F :=
  congrArg Subtype.val <| congrArg (fun f ↦ f F) <|
    (hilbertFamilyNaturalIso k n).hom.naturality (CommAlgCat.ofHom a)

/-- The points of three families are compatible with a change of the base. -/
private theorem hilbertFamilyTriple_natural (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (H : AffineFamily PlaneVar R l) (a : R →ₐ[k] R') :
    hilbertFamilyTriple k (F.baseChange a.toRingHom) (G.baseChange a.toRingHom)
        (H.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hilbertFamilyTriple k F G H := by
  apply pullback.hom_ext
  · rw [Category.assoc, hilbertFamilyTriple_fst, hilbertFamilyTriple_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, hilbertFamilyPair_fst, hilbertFamilyPair_fst, familyToHilbert_natural]
    · rw [Category.assoc, hilbertFamilyPair_snd, hilbertFamilyPair_snd, familyToHilbert_natural]
  · rw [Category.assoc, hilbertFamilyTriple_snd, hilbertFamilyTriple_snd, familyToHilbert_natural]

/-- Three families are determined by their point. -/
private theorem hilbertFamilyTriple_inj {F F' : AffineFamily PlaneVar R n}
    {G G' : AffineFamily PlaneVar R m} {H H' : AffineFamily PlaneVar R l}
    (h : hilbertFamilyTriple k F G H = hilbertFamilyTriple k F' G' H') :
    F = F' ∧ G = G' ∧ H = H' := by
  have h₁ := congrArg (· ≫ pullback.fst _ _) h
  have h₂ := congrArg (· ≫ pullback.snd _ _) h
  simp only [hilbertFamilyTriple_fst, hilbertFamilyTriple_snd] at h₁ h₂
  have h₃ := congrArg (· ≫ pullback.fst _ _) h₁
  have h₄ := congrArg (· ≫ pullback.snd _ _) h₁
  simp only [hilbertFamilyPair_fst, hilbertFamilyPair_snd] at h₃ h₄
  exact ⟨familyToHilbert_injective k h₃, familyToHilbert_injective k h₄,
    familyToHilbert_injective k h₂⟩

end

variable {T : DiagramTriple} {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℂ R] [Algebra ℂ R']
  (hs : T.output.card = T.left.card + T.right.card)

/-- The point of the product of the three Hilbert schemes given by families for the three
diagrams. -/
private def triplePoint (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card) :
    Spec (CommRingCat.of R) ⟶ hilbertTriple ℂ T.left.card T.right.card
      (T.left.card + T.right.card) :=
  hilbertFamilyTriple ℂ (E .left : AffineFamily PlaneVar R T.left.card)
    (E .right : AffineFamily PlaneVar R T.right.card)
    (hs ▸ (E .output : AffineFamily PlaneVar R T.output.card))

private theorem triplePoint_natural (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card)
    (a : R →ₐ[ℂ] R') : triplePoint hs (fun r ↦ (E r).baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ triplePoint hs E := by
  have h {b : ℕ} (e : T.output.card = b) (F : AffineFamily PlaneVar R T.output.card) :
      (e ▸ F.baseChange a.toRingHom : AffineFamily PlaneVar R' b) =
        (e ▸ F : AffineFamily PlaneVar R b).baseChange a.toRingHom := by
    subst e
    rfl
  exact (congrArg _ (h hs _)).trans (hilbertFamilyTriple_natural _ _ _ a)

private theorem triplePoint_injective : Function.Injective
    (triplePoint hs : (∀ r, AffineFamily PlaneVar R (T.diagram r).card) → _) := fun E E' h ↦ by
  obtain ⟨hl, hr, ho⟩ := hilbertFamilyTriple_inj h
  have h' {b : ℕ} (e : T.output.card = b) (F F' : AffineFamily PlaneVar R T.output.card)
      (hF : (e ▸ F : AffineFamily PlaneVar R b) = e ▸ F') : F = F' := by
    subst e
    exact hF
  funext r
  cases r
  exacts [hl, hr, h' hs _ _ ho]

private theorem exists_triplePoint_eq (x : Spec (CommRingCat.of R) ⟶
      hilbertTriple ℂ T.left.card T.right.card (T.left.card + T.right.card))
    (hx : x ≫ hilbertTripleToBase ℂ _ _ _ = Spec.algebraMap ℂ R) :
    ∃ E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card, triplePoint hs E = x := by
  obtain ⟨F, G, H, rfl⟩ := exists_hilbertFamilyTriple_eq ℂ x hx
  have h {b : ℕ} (e : T.output.card = b) (F : AffineFamily PlaneVar R b) :
      ∃ F' : AffineFamily PlaneVar R T.output.card, e ▸ F' = F := by
    subst e
    exact ⟨F, rfl⟩
  obtain ⟨H', hH⟩ := h hs H
  exact ⟨fun | .left => F | .right => G | .output => H', congrArg (hilbertFamilyTriple ℂ F G) hH⟩

private theorem triplePoint_over_base (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card) :
    triplePoint hs E ≫ hilbertTripleToBase ℂ _ _ _ = Spec.algebraMap ℂ R :=
  (hilbertFamilyTriple_fst_assoc ℂ _ _ _ _).trans <|
    (hilbertFamilyPair_fst_assoc ℂ _ _ _).trans (familyToHilbert_over_base ℂ _)

end Points

private theorem exists_toNamedPlaneFamily {R : Type} [CommRing R] {n : ℕ}
    (F : AffineFamily QuadraticChart.PlaneVar R n) : ∃ E, toNamedPlaneFamily E = F := by
  let e := (RowPolynomials.namedPlaneEquiv R).symm
  let q := (Ideal.quotientEquivAlg F.ideal (F.ideal.map e.toRingHom) e rfl).toLinearEquiv
  refine ⟨⟨F.ideal.map e.toRingHom, Module.Finite.equiv q, Module.Projective.of_equiv' q,
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv q.symm) p).trans (F.rankAtStalk_eq p)⟩, ?_⟩
  apply AffineFamily.ext
  exact Ideal.map_of_equiv e.toRingEquiv

private theorem map_named_le_iff {R : Type} [CommRing R] {I J : Ideal (MvPolynomial (Fin 2) R)} :
    I.map (namedPlaneEquiv R).toRingHom ≤ J.map (namedPlaneEquiv R).toRingHom ↔ I ≤ J := by
  rw [Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (I ≤ ·)
    (Ideal.comap_map_of_bijective (namedPlaneEquiv R).toRingHom (namedPlaneEquiv R).bijective))

private theorem toNamedPlaneFamily_injective {R : Type} [CommRing R] {n : ℕ} :
    Function.Injective (toNamedPlaneFamily : AffineFamily (Fin 2) R n → _) := fun E E' h ↦ by
  have h := congrArg AffineFamily.ideal h
  exact AffineFamily.ext (le_antisymm (map_named_le_iff.mp h.le) (map_named_le_iff.mp h.ge))

/-! ### Traces -/

section Traces

open scoped TensorProduct

/-- The trace of the multiplication by a variable on the quotient of a family. -/
private def variableTrace {σ R : Type*} [CommRing R] {n : ℕ} (F : AffineFamily σ R n) (v : σ) : R :=
  Algebra.trace R _ (Ideal.Quotient.mk F.ideal (X v))

/-- The trace commutes with a change of the base. -/
private theorem trace_one_tmul {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R S]
    [Algebra R A] [Module.Free R A] [Module.Finite R A] (a : A) :
    Algebra.trace S (S ⊗[R] A) (1 ⊗ₜ a) = algebraMap R S (Algebra.trace R A a) := by
  rw [Algebra.trace_apply, Algebra.trace_apply, ← LinearMap.trace_baseChange]
  congr 1
  ext
  simp

private theorem variableTrace_baseChange {σ R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (F : AffineFamily σ R n) [Module.Free R (MvPolynomial σ R ⧸ F.ideal)] (f : R →+* S) (v : σ) :
    variableTrace (F.baseChange f) v = f (variableTrace F v) := by
  let := f.toAlgebra
  refine Eq.trans ?_ (trace_one_tmul (S := S) (Ideal.Quotient.mk F.ideal (X v)))
  rw [← Algebra.trace_eq_of_algEquiv (AffineFamily.quotientBaseChangeEquiv (S := S) F.ideal),
    AffineFamily.quotientBaseChangeEquiv_one_tmul_mk, map_X]
  rfl

private theorem free_baseChange {σ R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (F : AffineFamily σ R n) [Module.Free R (MvPolynomial σ R ⧸ F.ideal)] (f : R →+* S) :
    Module.Free S (MvPolynomial σ S ⧸ (F.baseChange f).ideal) :=
  let := f.toAlgebra
  .of_equiv (AffineFamily.quotientBaseChangeEquiv (S := S) F.ideal).toLinearEquiv

/-- The trace on a disjoint union is the sum of the traces. -/
private theorem variableTrace_eq_add {σ R : Type*} [CommRing R] {n m l : ℕ} (F : AffineFamily σ R n)
    (G : AffineFamily σ R m) (H : AffineFamily σ R l) [Module.Free R (MvPolynomial σ R ⧸ F.ideal)]
    [Module.Free R (MvPolynomial σ R ⧸ G.ideal)] (hc : IsCoprime F.ideal G.ideal)
    (hH : H.ideal = F.ideal ⊓ G.ideal) (v : σ) :
    variableTrace H v = variableTrace F v + variableTrace G v := by
  let e := (Ideal.quotientEquivAlgOfEq R hH).trans (disjointUnionAlgEquiv F.ideal G.ideal hc)
  rw [variableTrace, ← Algebra.trace_eq_of_algEquiv e, Algebra.trace_prod_apply]
  rfl

private theorem isSchemeTheoreticallyDominant_toImage {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U, U.2.preimage f.imageι⟩) ?_ fun U ↦ ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · rw [Scheme.Hom.ker_apply, (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)]
    rfl

private theorem flat_fromSpecStalk (X : Scheme) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hg : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  have := hU.isOpenImmersion_fromSpec
  exact MorphismProperty.comp_mem @Flat _ hU.fromSpec hg inferInstance

variable {T : DiagramTriple} {R : Type} [CommRing R] [Algebra ℂ R]
  (hs : T.output.card = T.left.card + T.right.card)

/-- The traces are additive for a point given by a disjoint pair. -/
private theorem variableTrace_of_factor (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card)
    [∀ r, Module.Free R (MvPolynomial PlaneVar R ⧸ (E r).ideal)]
    (a : Spec (CommRingCat.of R) ⟶ (hilbertDisjointPairOpen ℂ T.left.card T.right.card : Scheme))
    (ha : a ≫ hilbertUnionGraphMap ℂ T.left.card T.right.card = triplePoint hs E) (v : PlaneVar) :
    variableTrace (E .output) v = variableTrace (E .left) v + variableTrace (E .right) v := by
  obtain ⟨hc, hH⟩ := (hilbertUnionGraph_factor_iff ℂ _ _ _).mp ⟨a, ha⟩
  exact variableTrace_eq_add _ _ _ hc ((AffineFamily.cast_ideal hs _).symm.trans hH) v

/-- The traces are additive for a flat map to the union graph, since the disjoint pairs remain
scheme-theoretically dense after a flat change of the base. -/
private theorem variableTrace_of_flat (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card)
    [∀ r, Module.Free R (MvPolynomial PlaneVar R ⧸ (E r).ideal)]
    (a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    [Flat a] (ha : a ≫ Scheme.Hom.imageι _ = triplePoint hs E) (v : PlaneVar) :
    variableTrace (E .output) v = variableTrace (E .left) v + variableTrace (E .right) v := by
  let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
  have := isSchemeTheoreticallyDominant_toImage f
  let p := Limits.pullback.snd f.toImage a
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  have he : Function.Injective e := (ConcreteCategory.bijective_of_isIso e).1
  let t := variableTrace (E .output) v - (variableTrace (E .left) v + variableTrace (E .right) v)
  have key (A : Type) [CommRing A] (c : Spec (CommRingCat.of A) ⟶ Limits.pullback f.toImage a) :
      (c ≫ p).appTop (e t) = 0 := by
    let q : R →+* A := (Spec.preimage (c ≫ p)).hom
    have hq : Spec.map (CommRingCat.ofHom q) = c ≫ p := Spec.map_preimage _
    let := (q.comp (algebraMap ℂ R)).toAlgebra
    let q' : R →ₐ[ℂ] A := { q with commutes' _ := rfl }
    have hFree (r) := free_baseChange (E r) q
    have key := variableTrace_of_factor hs (fun r ↦ (E r).baseChange q)
      (c ≫ Limits.pullback.fst _ _) (by
        refine Eq.trans ?_ (triplePoint_natural hs E q').symm
        change _ = Spec.map (CommRingCat.ofHom q) ≫ _
        rw [hq, ← ha, Category.assoc, Category.assoc, ← Limits.pullback.condition_assoc,
          Scheme.Hom.toImage_imageι]) v
    simp only [variableTrace_baseChange] at key
    replace key : q t = 0 := by
      rw [map_sub, map_add]
      exact sub_eq_zero.mpr key
    rw [← hq]
    have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)) t
    refine this.symm.trans ?_
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of A)).inv key).trans (map_zero _)
  refine sub_eq_zero.mp (he (p.app_injective ⊤ ?_))
  rw [map_zero, map_zero]
  refine Scheme.zero_of_zero_cover _ (Scheme.affineCover _) fun i ↦ ?_
  exact key _ ((Limits.pullback f.toImage a).affineOpenCover.f i)

/-- The traces are additive for a point that factors through a flat map from the spectrum of a local
ring. -/
private theorem variableTrace_of_flat_local {A : Type} [CommRing A] [IsLocalRing A] (β : A →+* R)
    (g : Spec (CommRingCat.of A) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image) [Flat g]
    (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card)
    (hE : Spec.map (CommRingCat.ofHom β) ≫ g ≫ Scheme.Hom.imageι _ = triplePoint hs E)
    (v : PlaneVar) :
    variableTrace (E .output) v = variableTrace (E .left) v + variableTrace (E .right) v := by
  let k : ℂ →+* A := (Spec.preimage (g ≫ hilbertUnionGraphClosureToBase ℂ _ _)).hom
  have hk : Spec.map (CommRingCat.ofHom k) = g ≫ hilbertUnionGraphClosureToBase ℂ _ _ :=
    Spec.map_preimage _
  let := k.toAlgebra
  have hβk : β.comp k = algebraMap ℂ R := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective (a₁ := CommRingCat.ofHom (β.comp k))
      (a₂ := CommRingCat.ofHom (algebraMap ℂ R)) ?_)
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hk]
    refine Eq.trans ?_ (triplePoint_over_base hs E)
    simp only [← hE, Category.assoc]
  let β' : A →ₐ[ℂ] R := { β with commutes' x := congrArg (fun f ↦ f x) hβk }
  obtain ⟨F, hF⟩ := exists_triplePoint_eq (R := A) hs (g ≫ Scheme.Hom.imageι _)
    ((Category.assoc _ _ _).trans hk.symm)
  have hFE : (fun r ↦ (F r).baseChange β) = E :=
    triplePoint_injective hs ((triplePoint_natural hs F β').trans ((congrArg _ hF).trans hE))
  have hFree (r) : Module.Free A (MvPolynomial PlaneVar A ⧸ (F r).ideal) :=
    Module.free_of_flat_of_isLocalRing
  simp only [← hFE, variableTrace_baseChange, ← map_add]
  exact congrArg β (variableTrace_of_flat hs F g hF.symm v)

/-- The traces are additive for every point of the union graph with free quotients. The point can be
localized, and then it factors through a local ring of the union graph. -/
private theorem variableTrace_of_isGraphPoint (E : ∀ r, AffineFamily PlaneVar R (T.diagram r).card)
    [∀ r, Module.Free R (MvPolynomial PlaneVar R ⧸ (E r).ideal)]
    (a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    (ha : a ≫ Scheme.Hom.imageι _ = triplePoint hs E) (v : PlaneVar) :
    variableTrace (E .output) v = variableTrace (E .left) v + variableTrace (E .right) v := by
  refine sub_eq_zero.mp (eq_zero_of_localization _ fun J _ ↦ ?_)
  let b : R →ₐ[ℂ] Localization.AtPrime J := IsScalarTower.toAlgHom ℂ R _
  let c := Spec.map (CommRingCat.ofHom b.toRingHom) ≫ a
  have := flat_fromSpecStalk _ (c (IsLocalRing.closedPoint (Localization.AtPrime J)))
  have key := variableTrace_of_flat_local hs (Scheme.stalkClosedPointTo c).hom
    (Scheme.fromSpecStalk _ _) (fun r ↦ (E r).baseChange b.toRingHom) (by
      refine Eq.trans ?_ (triplePoint_natural hs E b).symm
      rw [← ha, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk c)) v
  simp only [variableTrace_baseChange] at key
  rw [map_sub, map_add]
  exact sub_eq_zero.mpr key

private theorem variableTrace_toNamedPlaneFamily {R : Type} [CommRing R] {n : ℕ}
    (F : AffineFamily (Fin 2) R n) :
    variableTrace (toNamedPlaneFamily F) .y = variableTrace F 1 := by
  let e := Ideal.quotientEquivAlg F.ideal (toNamedPlaneFamily F).ideal (namedPlaneEquiv R) rfl
  rw [variableTrace, variableTrace, ← Algebra.trace_eq_of_algEquiv e]
  congr 1
  exact congrArg (Ideal.Quotient.mk _) namedPlaneEquiv_X_one.symm

/-- For a point of the union graph, the trace of `y` on the quotient of the output is the sum of the
traces on the quotients of the inputs. -/
theorem IsGraphPoint.trace_mul_X_one {S : Type} [CommRing S] [Algebra ℂ S]
    {I : Role → Ideal (MvPolynomial (Fin 2) S)} (hI : IsGraphPoint S T I) :
    LinearMap.trace S _ (LinearMap.mulLeft S (Ideal.Quotient.mk (I .output) (X 1))) =
      LinearMap.trace S _ (LinearMap.mulLeft S (Ideal.Quotient.mk (I .left) (X 1))) +
        LinearMap.trace S _ (LinearMap.mulLeft S (Ideal.Quotient.mk (I .right) (X 1))) := by
  obtain ⟨hs, E, hE, a, ha⟩ := hI.point
  obtain rfl : (fun r ↦ (E r).ideal) = I := funext hE
  have hFree (r) : Module.Free S (MvPolynomial PlaneVar S ⧸ (toNamedPlaneFamily (E r)).ideal) :=
    .of_basis <| (Module.Basis.mk (hI.independent r) (hI.span r).ge).map
      (Ideal.quotientEquivAlg _ _ (namedPlaneEquiv S) rfl).toLinearEquiv
  have h := variableTrace_of_isGraphPoint hs (fun r ↦ toNamedPlaneFamily (E r)) a ha .y
  simp only [variableTrace_toNamedPlaneFamily] at h
  exact h

end Traces

/-! ### Families over a local ring -/

section Local

open TrivSqZeroExt DualPolynomial

variable {A : Type*} [CommRing A] {μ : YoungDiagram}

private theorem mem_sup_ker_iff {R : Type*} [CommRing R] (ρ : A →+* R) (hρ : Function.Surjective ρ)
    (I : Ideal (MvPolynomial (Fin 2) A)) (p : MvPolynomial (Fin 2) A) :
    p ∈ I ⊔ (RingHom.ker ρ).map C ↔ MvPolynomial.map ρ p ∈ I.map (MvPolynomial.map ρ) := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (MvPolynomial.map_surjective ρ hρ),
    MvPolynomial.ker_map]

/-- The standard monomials span the quotient of a family over a local ring whose special fiber is
the monomial subscheme. -/
private theorem span_eq_top [IsLocalRing A] (ρ : A →+* ℂ) (hρ : Function.Surjective ρ) {n : ℕ}
    (F : AffineFamily (Fin 2) A n)
    (h : F.ideal.map (MvPolynomial.map ρ) = diagramIdeal ℂ μ) :
    Submodule.span A (Set.range fun c : μ.cells ↦
      Ideal.Quotient.mk F.ideal (X 0 ^ c.1.2 * X 1 ^ c.1.1 : MvPolynomial (Fin 2) A)) = ⊤ := by
  rw [← top_le_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker ρ)
    Module.Finite.fg_top ((IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ρ)).trans
      (IsLocalRing.maximalIdeal_le_jacobson _)) fun y _ ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  let b := standardMonomialBasis ℂ μ
  choose c hc using fun i ↦ hρ (b.repr (Ideal.Quotient.mk _ (MvPolynomial.map ρ p)) i)
  let q : MvPolynomial (Fin 2) A := ∑ i : StandardCell μ, C (c i) * (X 0 ^ i.1.2 * X 1 ^ i.1.1)
  have hq : p - q ∈ F.ideal ⊔ (RingHom.ker ρ).map C := by
    rw [mem_sup_ker_iff ρ hρ, h, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero,
      ← b.sum_repr (Ideal.Quotient.mk _ (MvPolynomial.map ρ p))]
    simp only [q, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [standardMonomialBasis_apply, map_mul (MvPolynomial.map _), MvPolynomial.map_C, hc,
      ← MvPolynomial.smul_eq_C_mul]
    simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, map_monomial, map_one]
    rfl
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hq
  have hp : Ideal.Quotient.mk F.ideal p = Ideal.Quotient.mk F.ideal q + Ideal.Quotient.mk _ s := by
    rw [← sub_eq_iff_eq_add', ← map_sub, ← hrs, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
      zero_add]
  rw [hp]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨i.1, i.2⟩ : μ.cells)))
  · rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk F.ideal) hs
    rwa [Ideal.map_map] at this

/-- The standard monomials are independent in the quotient of a family over a local ring whose
special fiber is the monomial subscheme. -/
private theorem independent_of_specialFiber [IsLocalRing A] (ρ : A →+* ℂ)
    (hρ : Function.Surjective ρ) (F : AffineFamily (Fin 2) A μ.card)
    (h : F.ideal.map (MvPolynomial.map ρ) = diagramIdeal ℂ μ) :
    LinearIndependent A fun c : μ.cells ↦
      Ideal.Quotient.mk F.ideal (X 0 ^ c.1.2 * X 1 ^ c.1.1) := by
  have : Module.Free A (MvPolynomial (Fin 2) A ⧸ F.ideal) := Module.free_of_flat_of_isLocalRing
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (span_eq_top ρ hρ F h).ge ?_
  have hr := F.rankAtStalk_eq (IsLocalRing.closedPoint _)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  exact (Fintype.card_coe μ.cells).trans (Nat.cast_injective hr).symm

/-- An ideal contains the first-order deformations of its reduction. -/
private theorem sub_mem_of_baseChange [Algebra ℂ A]
    {φ : diagramIdeal ℂ μ →ₗ[Plane ℂ] Plane ℂ ⧸ diagramIdeal ℂ μ}
    (ρ : A →ₐ[ℂ] DualNumber ℂ) (hρ : Function.Surjective ρ) {s t : A}
    (hs : RingHom.ker ρ.toRingHom = .span {s}) (ht : ρ t = DualNumber.eps)
    {F : AffineFamily (Fin 2) A μ.card} (hF : F.baseChange ρ.toRingHom = tangentAffineFamily ℂ μ φ)
    (g : diagramIdeal ℂ μ) (q : MvPolynomial (Fin 2) ℂ) (hq : Ideal.Quotient.mk _ q = φ g) :
    MvPolynomial.map (algebraMap ℂ A) g - C t * MvPolynomial.map (algebraMap ℂ A) q ∈
      F.ideal ⊔ .span {C s} := by
  have h := mem_sup_ker_iff ρ.toRingHom hρ F.ideal
  rw [hs, Ideal.map_span, Set.image_singleton] at h
  have hA (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial.map ρ.toRingHom
      (MvPolynomial.map (algebraMap ℂ A) p) = MvPolynomial.map (inlHom ℂ ℂ) p := by
    rw [MvPolynomial.map_map]
    exact congrArg (fun f ↦ MvPolynomial.map f p) (RingHom.ext ρ.commutes)
  have ht' : MvPolynomial.map (σ := Fin 2) ρ.toRingHom (C t) = C DualNumber.eps :=
    (MvPolynomial.map_C _ _).trans (congrArg C ht)
  rw [h, ← AffineFamily.baseChange_ideal, hF, map_sub, map_mul, hA, hA, ht']
  have hmem : components (g : Plane ℂ) (-q) ∈ idealOfHom (diagramIdeal ℂ μ) φ :=
    ⟨g.2, by rw [components_snd, map_neg, hq]; rfl⟩
  rw [← tangentAffineFamily_splitIdeal] at hmem
  obtain ⟨x, hx, hxp⟩ := (Ideal.mem_map_iff_of_surjective
    (splitDualCoefficients (σ := Fin 2) (K := ℂ)) splitDualCoefficients_surjective).mp hmem
  convert hx using 1
  refine splitDualCoefficients_injective ?_
  rw [hxp, map_sub, splitDualCoefficients_C_eps_mul_map_inl, splitDualCoefficients_map_inl]
  ext <;> simp

end Local

/-! ### Lifts of tangent vectors -/

section Lift

variable {T : DiagramTriple} {φ ψ : DiagramTangentFamily ℂ T.diagram}

/-- The union graph has a smooth affine chart at the monomial point, and every tangent vector is
a first-order point of this chart. -/
private theorem exists_smooth_chart (hOne : LR.coefficient T.left T.right T.output = 1)
    (hs : T.output.card = T.left.card + T.right.card) :
    ∃ (R : CommRingCat) (_ : Algebra ℂ R)
      (j : Spec R ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image) (α₀ : R →ₐ[ℂ] ℂ),
      Algebra.FormallySmooth ℂ R ∧
        j ≫ hilbertUnionGraphClosureToBase ℂ _ _ = Spec.algebraMap ℂ R ∧
        ∀ φ ∈ graphTangentSpace T, ∃ α : R →ₐ[ℂ] DualNumber ℂ,
          (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp α = α₀ ∧
          Spec.map (CommRingCat.ofHom α.toRingHom) ≫ j ≫ Scheme.Hom.imageι _ =
            triplePoint hs fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r) := by
  obtain ⟨z, hz, hzs⟩ := (MainResults.monomialUnionGraphGeometry T hs).2.2.1.mpr hOne
  replace hz : _ = triplePoint hs fun r ↦ namedDiagramAffineFamily ℂ (T.diagram r) := hz
  let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
  obtain ⟨R, _, j, hR, _, hj, hx, -⟩ := exists_standardSmoothAffine_neighborhood
    (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card) _ hzs ⊤ trivial
  have hzr : Set.range z ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  let z' := IsOpenImmersion.lift j z hzr
  have hz' : z' ≫ j = z := IsOpenImmersion.lift_fac j z hzr
  have hz'b : z' ≫ Spec.algebraMap ℂ R = Spec.algebraMap ℂ ℂ := by
    rw [← hj, ← Category.assoc, hz', ← Category.assoc, hz, triplePoint_over_base]
  let e := Spec.homEquivAlgHom (R := ℂ) (A := R) (B := ℂ)
  let α₀ := e ⟨z', hz'b⟩
  have hα₀ : Spec.map (CommRingCat.ofHom α₀.toRingHom) = z' :=
    congrArg Subtype.val (e.symm_apply_apply ⟨z', hz'b⟩)
  refine ⟨R, _, j, α₀, inferInstance, hj, fun φ hφ ↦ ?_⟩
  obtain ⟨_, c, hc⟩ := (mem_graphTangentSpace hOne).mp hφ
  replace hc : _ = triplePoint hs fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r) := hc
  have hzc : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ c = z := by
    rw [← cancel_mono f.imageι, Category.assoc, hc, hz, ← triplePoint_natural]
    exact congrArg _ (funext fun r ↦ namedTangentAffineFamily_specialFiber ℂ _ _)
  obtain ⟨α, ⟨hα, hα'⟩, -⟩ := existsUnique_dualNumber_affineChartLift_reduces (K := ℂ) (R := R)
    (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card) j hj c
    (by rw [← Category.assoc, hc, triplePoint_over_base]) α₀ (by rw [hα₀, hz', ← hzc])
  exact ⟨α, hα', by rw [← hc, ← hα, Category.assoc]⟩

/-- A point of an affine chart of the union graph is given by three families of ideals. -/
private theorem exists_families {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    (hs : T.output.card = T.left.card + T.right.card)
    (j : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    (hj : j ≫ hilbertUnionGraphClosureToBase ℂ _ _ = Spec.algebraMap ℂ R) (γ : R →ₐ[ℂ] B) :
    ∃ E : ∀ r, AffineFamily (Fin 2) B (T.diagram r).card,
      Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ j ≫ Scheme.Hom.imageι _ =
        triplePoint hs (fun r ↦ toNamedPlaneFamily (E r)) ∧
      ∀ (ρ : B →ₐ[ℂ] DualNumber ℂ) (φ : DiagramTangentFamily ℂ T.diagram),
        Spec.map (CommRingCat.ofHom (ρ.comp γ).toRingHom) ≫ j ≫ Scheme.Hom.imageι _ =
          triplePoint hs (fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r)) →
        ∀ r, (E r).baseChange ρ.toRingHom = tangentAffineFamily ℂ (T.diagram r) (φ r) := by
  obtain ⟨F, hF⟩ := exists_triplePoint_eq hs
    (Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ j ≫ Scheme.Hom.imageι _) (by
      rw [Category.assoc, Category.assoc, hj]
      exact (Spec.homEquivAlgHom.symm γ).2)
  choose E hE using fun r ↦ exists_toNamedPlaneFamily (F r)
  obtain rfl : (fun r ↦ toNamedPlaneFamily (E r)) = F := funext hE
  refine ⟨E, hF.symm, fun ρ φ hρ r ↦ toNamedPlaneFamily_injective ?_⟩
  refine (toNamedPlaneFamily_baseChange _ _).symm.trans
    (congrFun (triplePoint_injective hs (a₁ := fun r ↦ (toNamedPlaneFamily (E r)).baseChange _)
      (a₂ := fun r ↦ namedTangentAffineFamily ℂ (T.diagram r) (φ r)) ?_) r)
  rw [triplePoint_natural, hF, ← hρ, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Three families of ideals over a local ring whose special fibers are the monomial ideals define
a point of the union graph in the chart given by the standard monomials. -/
private theorem isGraphPoint_of_specialFiber {S : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    (ρ : S →+* ℂ) (hρ : Function.Surjective ρ)
    (hs : T.output.card = T.left.card + T.right.card)
    (E : ∀ r, AffineFamily (Fin 2) S (T.diagram r).card)
    (a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    (ha : a ≫ Scheme.Hom.imageι _ = triplePoint hs (fun r ↦ toNamedPlaneFamily (E r)))
    (h : ∀ r, (E r).ideal.map (MvPolynomial.map ρ) = diagramIdeal ℂ (T.diagram r)) :
    IsGraphPoint S T fun r ↦ (E r).ideal where
  independent r := independent_of_specialFiber ρ hρ _ (h r)
  span r := span_eq_top ρ hρ _ (h r)
  point := ⟨hs, E, fun _ ↦ rfl, a, ha⟩

/-- Two tangent vectors at the smooth monomial point lift to one point over a local algebra `B`
with two maps to the dual numbers if pairs of first-order points of smooth algebras lift. -/
private theorem exists_isGraphPoint_of_lift {B : Type} [CommRing B] [Algebra ℂ B] [IsLocalRing B]
    (ρ₁ ρ₂ : B →ₐ[ℂ] DualNumber ℂ) (h₁ : Function.Surjective ρ₁) (h₂ : Function.Surjective ρ₂)
    {e₁ e₂ : B} (hk₁ : RingHom.ker ρ₁.toRingHom = .span {e₂})
    (hk₂ : RingHom.ker ρ₂.toRingHom = .span {e₁}) (he₁ : ρ₁ e₁ = DualNumber.eps)
    (he₂ : ρ₂ e₂ = DualNumber.eps)
    (hLift : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FormallySmooth ℂ R]
      (α β : R →ₐ[ℂ] DualNumber ℂ), (∀ x, (α x).fst = (β x).fst) →
        ∃ γ : R →ₐ[ℂ] B, ρ₁.comp γ = α ∧ ρ₂.comp γ = β)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (hφ : φ ∈ graphTangentSpace T) (hψ : ψ ∈ graphTangentSpace T) :
    ∃ I, IsGraphPoint B T I ∧
      ∀ r (g : diagramIdeal ℂ (T.diagram r)) (q : MvPolynomial (Fin 2) ℂ),
      (Ideal.Quotient.mk _ q = φ r g → MvPolynomial.map (algebraMap ℂ B) g -
        C e₁ * MvPolynomial.map (algebraMap ℂ B) q ∈ I r ⊔ Ideal.span {C e₂}) ∧
      (Ideal.Quotient.mk _ q = ψ r g → MvPolynomial.map (algebraMap ℂ B) g -
        C e₂ * MvPolynomial.map (algebraMap ℂ B) q ∈ I r ⊔ Ideal.span {C e₁}) := by
  obtain ⟨hs, -⟩ := (mem_graphTangentSpace hOne).mp hφ
  obtain ⟨R, _, j, α₀, _, hj, hChart⟩ := exists_smooth_chart hOne hs
  obtain ⟨α, hα₀, hα⟩ := hChart φ hφ
  obtain ⟨β, hβ₀, hβ⟩ := hChart ψ hψ
  obtain ⟨γ, hγα, hγβ⟩ := hLift R α β fun x ↦ congrArg (fun f ↦ f x) (hα₀.trans hβ₀.symm)
  obtain ⟨E, ha, hE⟩ := exists_families hs j hj γ
  have hEφ := hE ρ₁ φ (by rw [hγα, hα])
  have hEψ := hE ρ₂ ψ (by rw [hγβ, hβ])
  refine ⟨fun r ↦ (E r).ideal, isGraphPoint_of_specialFiber
    ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp ρ₁.toRingHom)
    (TrivSqZeroExt.fst_surjective.comp h₁) hs E _ ((Category.assoc _ _ _).trans ha)
    fun r ↦ ?_, fun r g q ↦ ⟨?_, ?_⟩⟩
  · exact congrArg AffineFamily.ideal ((AffineFamily.baseChange_comp _ _ (E r)).symm.trans
      ((congrArg _ (hEφ r)).trans (tangentAffineFamily_specialFiber ℂ _ (φ r))))
  · exact sub_mem_of_baseChange ρ₁ h₁ hk₁ he₁ (hEφ r) g q
  · exact sub_mem_of_baseChange ρ₂ h₂ hk₂ he₂ (hEψ r) g q

/-- At a triple with coefficient one, two tangent vectors `φ` and `ψ` of the union graph are the
reductions of one point over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)` modulo `e₂` and modulo `e₁`. -/
theorem exists_isGraphPoint_biDual (hOne : LR.coefficient T.left T.right T.output = 1)
    (hφ : φ ∈ graphTangentSpace T) (hψ : ψ ∈ graphTangentSpace T) :
    ∃ I, IsGraphPoint BiDual T I ∧
      ∀ r (g : diagramIdeal ℂ (T.diagram r)) (q : MvPolynomial (Fin 2) ℂ),
      (Ideal.Quotient.mk _ q = φ r g → MvPolynomial.map (algebraMap ℂ BiDual) g -
        C BiDual.first * MvPolynomial.map (algebraMap ℂ BiDual) q ∈
          I r ⊔ Ideal.span {C BiDual.second}) ∧
      (Ideal.Quotient.mk _ q = ψ r g → MvPolynomial.map (algebraMap ℂ BiDual) g -
        C BiDual.second * MvPolynomial.map (algebraMap ℂ BiDual) q ∈
          I r ⊔ Ideal.span {C BiDual.first}) :=
  exists_isGraphPoint_of_lift (B := BiDual) BiDual.modSecond BiDual.modFirst
    (fun x ↦ ⟨⟨x, 0⟩, rfl⟩) (fun x ↦ ⟨⟨.inl x.fst, .inl x.snd⟩, rfl⟩) BiDual.ker_modSecond
    BiDual.ker_modFirst rfl rfl (fun _ ↦ exists_biDual_point) hOne hφ hψ

end Lift

end QtSelection.ContentRule
