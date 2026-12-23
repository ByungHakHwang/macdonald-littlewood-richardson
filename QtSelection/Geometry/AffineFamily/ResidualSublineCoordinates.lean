import QtSelection.Geometry.AffineFamily.ProjectiveLineChart
import QtSelection.Geometry.AffineFamily.ResidualSocleCoordinates
import QtSelection.Geometry.AffineFamily.ResidualSubline

/-!
# Coordinate lines for the residual nested fibre
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

variable {R : Type*} [CommRing R]
variable {M A : Type*} [AddCommGroup M] [Module R M] [AddCommGroup A] [Module R A]

/-- A split line is a submodule with a retraction and rank one at every prime. -/
@[ext] structure SplitRankOneSubmodule (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] where
  line : Submodule R M
  split : ∃ r : M →ₗ[R] line, r.comp line.subtype = LinearMap.id
  rank_one : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) line p = 1

private theorem injective_of_retraction (f : M →ₗ[R] A) (r : A →ₗ[R] M)
    (hr : r.comp f = LinearMap.id) : Function.Injective f := by
  have h : Function.LeftInverse r f := fun x ↦ LinearMap.congr_fun hr x
  exact h.injective

namespace SplitRankOneSubmodule

/-- Carry a split line to its image under a split inclusion. -/
def map (L : SplitRankOneSubmodule R M) (f : M →ₗ[R] A) (r : A →ₗ[R] M)
    (hr : r.comp f = LinearMap.id) : SplitRankOneSubmodule R A := by
  let e := Submodule.equivMapOfInjective f (injective_of_retraction f r hr) L.line
  refine ⟨L.line.map f, ⟨e.toLinearMap.comp (L.split.choose.comp r), ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have h : r (f (x : M)) = x := LinearMap.congr_fun hr (x : M)
    change e (L.split.choose (r (e x : A))) = e x
    rw [Submodule.coe_equivMapOfInjective_apply, h]
    exact congrArg e (LinearMap.congr_fun L.split.choose_spec x)
  · intro p
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv e) p]
    exact L.rank_one p

/-- Pull a split line in the image of an injective linear map back to its source. -/
def comap (L : SplitRankOneSubmodule R A) (f : M →ₗ[R] A) (hf : Function.Injective f)
    (hL : L.line ≤ LinearMap.range f) : SplitRankOneSubmodule R M := by
  let e : L.line.comap f ≃ₗ[R] L.line :=
    (Submodule.equivMapOfInjective f hf (L.line.comap f)).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self hL))
  refine ⟨L.line.comap f, ⟨e.symm.toLinearMap.comp (L.split.choose.comp f), ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : (e x : A) = f x := rfl
    change e.symm (L.split.choose (f x)) = x
    rw [← hx]
    change e.symm ((L.split.choose.comp L.line.subtype) (e x)) = x
    rw [L.split.choose_spec, LinearMap.id_apply, e.symm_apply_apply]
  · intro p
    rw [congrFun (Module.rankAtStalk_eq_of_equiv e) p]
    exact L.rank_one p

variable {ι : Type*}

/-- A standard coordinate chart defines a split line of constant rank one. -/
def ofChart (i : ι)
    (L : {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)}) :
    SplitRankOneSubmodule R (ι → R) := by
  refine ⟨L.val, lineCoordinate_exists_retraction L.val i L.property, ?_⟩
  intro p
  let : Nontrivial R := p.nontrivial
  let e := LinearEquiv.ofBijective (lineCoordinate L.val i) L.property
  rw [congrFun (Module.rankAtStalk_eq_of_equiv e) p, Module.rankAtStalk_self]
  rfl

/-- Forget the extra rank and splitting proofs on a standard chart. -/
def chartEquiv (i : ι) :
    {L : SplitRankOneSubmodule R (ι → R) // Function.Bijective (lineCoordinate L.line i)} ≃
      {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)} where
  toFun L := ⟨L.val.line, L.property⟩
  invFun L := ⟨ofChart i L, L.property⟩
  left_inv _ := Subtype.ext (SplitRankOneSubmodule.ext rfl)
  right_inv _ := Subtype.ext rfl

instance lineProjective [Module.Projective R M] (L : SplitRankOneSubmodule R M) : Module.Projective R L.line :=
  Module.Projective.of_split L.line.subtype L.split.choose L.split.choose_spec

instance lineFinite [Module.Finite R M] (L : SplitRankOneSubmodule R M) : Module.Finite R L.line :=
  Module.Finite.of_surjective L.split.choose fun x ↦
    ⟨L.line.subtype x, LinearMap.congr_fun L.split.choose_spec x⟩

/-- A split line over a local ring is already in one standard chart. -/
theorem exists_chart_of_local [Finite ι] [IsLocalRing R] (L : SplitRankOneSubmodule R (ι → R)) :
    ∃ i, Function.Bijective (lineCoordinate L.line i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have : Module.Free R L.line := Module.free_of_flat_of_isLocalRing
  have h := L.rank_one (IsLocalRing.closedPoint R)
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one h
  exact exists_lineCoordinate_bijective_of_local L.line e.symm L.split.choose L.split.choose_spec

end SplitRankOneSubmodule

section Residual

variable {σ : Type*} {n : ℕ} (G : AffineFamily σ R (n + 1)) (c : σ → R)

variable (f : M →ₗ[R] (MvPolynomial σ R ⧸ G.ideal))
variable (r : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] M)

private theorem residualSubline_le_range
    (hRange : LinearMap.range f = residualPointSocle G c) (L : ResidualSubline G c) :
    L.line ≤ LinearMap.range f := by
  rw [hRange]
  exact fun x hx ↦ (mem_residualPointSocle G c x).2 (L.annihilated x hx)

private def residualSublineOfCoordinateLine
    (hr : r.comp f = LinearMap.id) (hRange : LinearMap.range f = residualPointSocle G c)
    (L : SplitRankOneSubmodule R M) : ResidualSubline G c := by
  let L' := L.map f r hr
  refine ⟨L'.line, L'.split, L'.rank_one, ?_⟩
  intro x hx
  apply (mem_residualPointSocle G c x).1
  rw [← hRange]
  obtain ⟨y, _, he⟩ := hx
  exact ⟨y, he⟩

/-- Coordinates on the residual socle identify its split lines with the actual
nested subfamilies supported at the chosen residual point. -/
def residualSublineEquivCoordinates
    (hr : r.comp f = LinearMap.id) (hRange : LinearMap.range f = residualPointSocle G c) :
    ResidualSubline G c ≃ SplitRankOneSubmodule R M where
  toFun L := SplitRankOneSubmodule.comap ⟨L.line, L.split, L.rank_one⟩ f
    (injective_of_retraction f r hr) (residualSubline_le_range G c f hRange L)
  invFun := residualSublineOfCoordinateLine G c f r hr hRange
  left_inv L := ResidualSubline.ext
    (Submodule.map_comap_eq_self (residualSubline_le_range G c f hRange L))
  right_inv L := SplitRankOneSubmodule.ext
    (Submodule.comap_map_eq_of_injective (injective_of_retraction f r hr) L.line)

variable (hr : r.comp f = LinearMap.id) (hRange : LinearMap.range f = residualPointSocle G c)

@[simp]
theorem residualSublineEquivCoordinates_line (L : ResidualSubline G c) :
    (residualSublineEquivCoordinates G c f r hr hRange L).line = L.line.comap f := rfl

@[simp]
theorem residualSublineEquivCoordinates_symm_line (L : SplitRankOneSubmodule R M) :
    ((residualSublineEquivCoordinates G c f r hr hRange).symm L).line = L.line.map f := rfl

end Residual

section ConstantFamily

variable {K σ : Type*} [Field K] [Algebra K R] [Finite σ] {n : ℕ}
variable (G : AffineFamily σ K (n + 1)) (c : σ → K)

local notation "GR" => G.baseChange (algebraMap K R)
local notation "AR" => MvPolynomial σ R ⧸ AffineFamily.ideal (G.baseChange (algebraMap K R))

/-- Any coordinates for the residual socle of a constant family have a
linear retraction, over every test algebra of the base field. -/
theorem exists_residualSocleCoordinateRetraction
    (f : M →ₗ[R] AR) (hf : Function.Injective f)
    (hRange : LinearMap.range f = residualPointSocle GR (fun i ↦ algebraMap K R (c i))) :
    ∃ r : AR →ₗ[R] M, r.comp f = LinearMap.id := by
  obtain ⟨p, hp⟩ := residualPointSocle_exists_retraction (T := R) G c
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hRange)
  refine ⟨e.symm.toLinearMap.comp p, ?_⟩
  apply LinearMap.ext
  intro x
  change e.symm (p (f x)) = x
  change e.symm ((p.comp (residualPointSocle GR _).subtype) (e x)) = x
  rw [hp, LinearMap.id_apply, e.symm_apply_apply]

end ConstantFamily

section AffineChart

variable {σ ι : Type*} {n : ℕ} (G : AffineFamily σ R (n + 1)) (c : σ → R)
variable [DecidableEq ι]
variable (f : (ι → R) →ₗ[R] (MvPolynomial σ R ⧸ G.ideal))
variable (r : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] (ι → R))
variable (hr : r.comp f = LinearMap.id) (hRange : LinearMap.range f = residualPointSocle G c)

/-- The residual sublines in the (i)th coordinate chart are the points of the
polynomial ring in the remaining coordinates. -/
def residualSublineChartPointEquiv (K : Type*) [CommRing K] [Algebra K R] (i : ι) :
    {L : ResidualSubline G c // Function.Bijective (lineCoordinate (L.line.comap f) i)} ≃
      (MvPolynomial {j : ι // j ≠ i} K →ₐ[K] R) :=
  ((residualSublineEquivCoordinates G c f r hr hRange).subtypeEquiv (fun _ ↦ Iff.rfl)).trans
    ((SplitRankOneSubmodule.chartEquiv i).trans (lineChartPointEquiv K R i))

@[simp]
theorem residualSublineChartPointEquiv_symm_line
    (K : Type*) [CommRing K] [Algebra K R] (i : ι)
    (g : MvPolynomial {j : ι // j ≠ i} K →ₐ[K] R) :
    ((residualSublineChartPointEquiv G c f r hr hRange K i).symm g).val.line =
      (Submodule.span R {((normalizedVectorEquiv R i).symm fun j ↦ g (MvPolynomial.X j)).val}).map f :=
  rfl

@[simp]
theorem residualSublineChartPointEquiv_apply_X
    (K : Type*) [CommRing K] [Algebra K R] (i : ι)
    (L : {L : ResidualSubline G c // Function.Bijective (lineCoordinate (L.line.comap f) i)})
    (j : {j : ι // j ≠ i}) :
    residualSublineChartPointEquiv G c f r hr hRange K i L (MvPolynomial.X j) =
      (lineChartEquiv R i ⟨L.val.line.comap f, L.property⟩).val j :=
  MvPolynomial.aeval_X _ _

end AffineChart

end QtSelection.Geometry.AffineFamily
