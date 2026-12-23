import QtSelection.Geometry.AffineFamily.ResidualSublineCoordinates
import Mathlib.AlgebraicGeometry.Restrict

/-!
# The open locus of a standard coordinate on a split line
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable {R ι : Type*} [CommRing R]

/-- The ideal of all (i)th coordinates of vectors on the line. -/
def lineCoordinateIdeal (L : Submodule R (ι → R)) (i : ι) : Ideal R :=
  LinearMap.range (lineCoordinate L i)

section CoefficientExtension

variable [Fintype ι] [DecidableEq ι]
variable (S : Type*) [CommRing S] [Algebra R S]

private theorem lineBaseChange_eq_span (L : Submodule R (ι → R)) :
    lineBaseChange S L = Submodule.span S
      (Set.range fun z : L ↦ fun j ↦ algebraMap R S ((z : ι → R) j)) := by
  rw [lineBaseChange, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨⟨v, hv⟩, by
      ext j
      simp [TensorProduct.piScalarRight_apply, Algebra.smul_def]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨1 ⊗ₜ[R] (z : ι → R), ⟨z, z.property, rfl⟩, by
      ext j
      simp [TensorProduct.piScalarRight_apply, Algebra.smul_def]⟩

/-- The coordinate image ideal extends under arbitrary scalar extension. -/
theorem lineCoordinateIdeal_baseChange (L : Submodule R (ι → R)) (i : ι) :
    lineCoordinateIdeal (lineBaseChange S L) i =
      Ideal.map (algebraMap R S) (lineCoordinateIdeal L i) := by
  change LinearMap.range (lineCoordinate (lineBaseChange S L) i) =
    Submodule.span S ((algebraMap R S) '' (lineCoordinateIdeal L i : Set R))
  rw [lineCoordinate, LinearMap.range_comp, Submodule.range_subtype,
    lineBaseChange_eq_span, Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨lineCoordinate L i z, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

namespace SplitRankOneSubmodule

private def toLineBaseChange (L : SplitRankOneSubmodule R (ι → R)) :
    S ⊗[R] L.line ≃ₗ[S] L.line.baseChange S := by
  apply LinearEquiv.ofBijective (L.line.toBaseChange S)
  refine ⟨?_, L.line.toBaseChange_surjective S⟩
  have hs : (L.split.choose.baseChange S).comp (L.line.subtype.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, L.split.choose_spec, LinearMap.baseChange_id]
  have hv : Function.LeftInverse (L.split.choose.baseChange S) (L.line.subtype.baseChange S) :=
    fun x ↦ LinearMap.congr_fun hs x
  intro x y hxy
  apply hv.injective
  exact congrArg (L.line.baseChange S).subtype hxy

/-- The tensor of a split line is its embedded coefficient extension,
over any algebra of the base. -/
def baseChangeEquiv (L : SplitRankOneSubmodule R (ι → R)) :
    S ⊗[R] L.line ≃ₗ[S] lineBaseChange S L.line :=
  (toLineBaseChange S L).trans
    ((TensorProduct.piScalarRight R S S ι).submoduleMap (L.line.baseChange S))

@[simp]
theorem baseChangeEquiv_tmul (L : SplitRankOneSubmodule R (ι → R)) (s : S) (z : L.line) :
    (baseChangeEquiv S L (s ⊗ₜ[R] z) : ι → S) =
      TensorProduct.piScalarRight R S S ι (s ⊗ₜ[R] (z : ι → R)) := rfl

/-- The coordinate extension of a split rank-one submodule stays split and
rank one. -/
def baseChange (L : SplitRankOneSubmodule R (ι → R)) : SplitRankOneSubmodule S (ι → S) := by
  let e := baseChangeEquiv S L
  let v := TensorProduct.piScalarRight R S S ι
  have he : (lineBaseChange S L.line).subtype.comp e.toLinearMap =
      v.toLinearMap.comp (L.line.subtype.baseChange S) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    exact baseChangeEquiv_tmul S L a z
  refine ⟨lineBaseChange S L.line,
    ⟨e.toLinearMap.comp ((L.split.choose.baseChange S).comp v.symm.toLinearMap), ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    change e (L.split.choose.baseChange S (v.symm (e x : ι → S))) = e x
    have hx := LinearMap.congr_fun he x
    change (e x : ι → S) = v (L.line.subtype.baseChange S x) at hx
    rw [hx, v.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      L.split.choose_spec, LinearMap.baseChange_id, LinearMap.id_apply]
  · intro p
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv e) p, Module.rankAtStalk_baseChange]
    exact L.rank_one _

@[simp]
theorem baseChange_line (L : SplitRankOneSubmodule R (ι → R)) :
    (baseChange S L).line = lineBaseChange S L.line := rfl

end SplitRankOneSubmodule

end CoefficientExtension

private theorem bijective_of_surjective_of_rank_one {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Projective R M] [Module.Finite R M] (f : M →ₗ[R] R)
    (hf : Function.Surjective f)
    (hM : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = 1) :
    Function.Bijective f := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have he : Function.Exact f.ker.subtype f := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  let e := (he.splitSurjectiveEquiv f.ker.subtype_injective ⟨g, hg⟩).val
  let q := (LinearMap.fst R f.ker R).comp e.toLinearMap
  have hq : q.comp f.ker.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun
      (he.splitSurjectiveEquiv f.ker.subtype_injective ⟨g, hg⟩).property.1 x
    change f.ker.subtype x = e.symm (x, 0) at h
    change (e (f.ker.subtype x)).1 = x
    rw [h, e.apply_symm_apply]
  let : Module.Projective R f.ker := Module.Projective.of_split f.ker.subtype q hq
  let : Module.Finite R f.ker := Module.Finite.of_surjective q
    fun x ↦ ⟨f.ker.subtype x, LinearMap.congr_fun hq x⟩
  have hs : Module.rankAtStalk (R := R) f.ker = 0 := by
    funext p
    let : Nontrivial R := p.nontrivial
    have h := congrFun (Module.rankAtStalk_eq_of_equiv e) p
    rw [hM p, Module.rankAtStalk_prod, Pi.add_apply, Module.rankAtStalk_self, Pi.one_apply] at h
    change Module.rankAtStalk f.ker p = 0
    omega
  have hSub := Module.rankAtStalk_eq_zero_iff_subsingleton.mp hs
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hf⟩
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val (hSub.elim (⟨x, hx⟩ : f.ker) 0)

/-- A specified coordinate is an isomorphism on a split rank-one submodule
exactly when its coordinate image ideal is the unit ideal. -/
theorem lineCoordinate_bijective_iff_ideal_eq_top [Finite ι]
    (L : SplitRankOneSubmodule R (ι → R)) (i : ι) :
    Function.Bijective (lineCoordinate L.line i) ↔ lineCoordinateIdeal L.line i = ⊤ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  change Function.Bijective (lineCoordinate L.line i) ↔
    LinearMap.range (lineCoordinate L.line i) = ⊤
  rw [LinearMap.range_eq_top]
  exact ⟨fun h ↦ h.surjective, fun h ↦
    bijective_of_surjective_of_rank_one _ h L.rank_one⟩

open AlgebraicGeometry CategoryTheory

/-- The standard coordinate locus is the open complement of the zero locus
of the coordinate image ideal. -/
def lineCoordinateOpen (L : Submodule R (ι → R)) (i : ι) :
    (Spec (CommRingCat.of R)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (lineCoordinateIdeal L i : Set R))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

@[simp]
theorem mem_lineCoordinateOpen_iff (L : Submodule R (ι → R)) (i : ι) (p : PrimeSpectrum R) :
    p ∈ lineCoordinateOpen L i ↔ ¬ lineCoordinateIdeal L i ≤ p.asIdeal := by
  change p ∉ PrimeSpectrum.zeroLocus (lineCoordinateIdeal L i : Set R) ↔ _
  rw [PrimeSpectrum.mem_zeroLocus]
  rfl

/-- The coordinate locus fills the base exactly when its image ideal is the unit ideal. -/
theorem lineCoordinateOpen_eq_top_iff (L : Submodule R (ι → R)) (i : ι) :
    lineCoordinateOpen L i = ⊤ ↔ lineCoordinateIdeal L i = ⊤ := by
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top]
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hn : p ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) := trivial
    rw [← h] at hn
    exact hn hp
  · intro h
    apply top_unique
    intro p _
    change p ∉ PrimeSpectrum.zeroLocus (lineCoordinateIdeal L i : Set R)
    rw [h]
    exact Set.notMem_empty p

section SchemeBaseChange

universe u

variable {R₀ S : Type u} [CommRing R₀] [CommRing S] [Algebra R₀ S]
variable [Fintype ι] [DecidableEq ι]

local notation "g" => Spec.algebraMap R₀ S

/-- Pulling back the chart locus is the same as extending the line. -/
theorem lineCoordinateOpen_preimage (L : Submodule R₀ (ι → R₀)) (i : ι) :
    g ⁻¹ᵁ lineCoordinateOpen L i = lineCoordinateOpen (lineBaseChange S L) i := by
  ext p
  change PrimeSpectrum S at p
  change (PrimeSpectrum.comap (algebraMap R₀ S) p) ∈ lineCoordinateOpen L i ↔
    p ∈ lineCoordinateOpen (lineBaseChange S L) i
  rw [mem_lineCoordinateOpen_iff, mem_lineCoordinateOpen_iff, lineCoordinateIdeal_baseChange,
    Ideal.map_le_iff_le_comap]
  rfl

/-- The indicated coordinate is invertible after extension exactly when
the corresponding affine test map factors uniquely through the open coordinate locus. -/
theorem lineCoordinate_baseChange_bijective_iff_factors
    (L : SplitRankOneSubmodule R₀ (ι → R₀)) (i : ι) :
    Function.Bijective (lineCoordinate (lineBaseChange S L.line) i) ↔
      ∃! f : Spec (CommRingCat.of S) ⟶ (lineCoordinateOpen L.line i).toScheme,
        f ≫ (lineCoordinateOpen L.line i).ι = g := by
  rw [← SplitRankOneSubmodule.baseChange_line S L,
    lineCoordinate_bijective_iff_ideal_eq_top, SplitRankOneSubmodule.baseChange_line S L,
    ← lineCoordinateOpen_eq_top_iff, ← lineCoordinateOpen_preimage]
  constructor
  · intro h
    have hs : Set.range g ⊆ Set.range (lineCoordinateOpen L.line i).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      change p ∈ g ⁻¹ᵁ lineCoordinateOpen L.line i
      rw [h]
      trivial
    refine ⟨IsOpenImmersion.lift _ _ hs, IsOpenImmersion.lift_fac _ _ hs, ?_⟩
    intro f hf
    exact (cancel_mono (lineCoordinateOpen L.line i).ι).1
      (hf.trans (IsOpenImmersion.lift_fac _ _ hs).symm)
  · rintro ⟨f, hf, _⟩
    rw [← hf]
    apply top_unique
    intro p _
    exact (f p).property

end SchemeBaseChange

end QtSelection.Geometry.AffineFamily
