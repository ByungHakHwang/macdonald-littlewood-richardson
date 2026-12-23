import QtSelection.ContentRule.Readings
import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphAmbient

/-!
# Exchange of the two inputs

The exchange of the first two factors of a product of three Hilbert schemes maps
the graph of disjoint union to the graph for the exchanged lengths, hence the
schematic image to the schematic image. So a family of tangent vectors at the
monomial point of a triple is tangent to the union graph if and only if the
family with the two inputs exchanged is. An input may be empty, and there is no
condition on the triple. The spaces of readings and the row spaces of the two
triples correspond under the exchange of the inputs.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.MonomialChart.Atlas
  Geometry.HamiltonianFlow Geometry.Replication

section Graph

open AlgebraicGeometry CategoryTheory

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] (n m : ℕ)

private theorem unionGraphLengths_swap (i : Fin 3) :
    unionGraphLengths n m (Equiv.swap 0 1 i) = unionGraphLengths m n i := by
  fin_cases i
  · rfl
  · rfl
  · exact Nat.add_comm n m

private theorem tripleProjection_eqToHom {l : Fin 3 → ℕ} {i j : Fin 3} (h : j = i)
    (h' : hilbertScheme S (l j) = hilbertScheme S (l i)) :
    tripleProjection (hilbertFactors S l) j ≫ eqToHom h' =
      tripleProjection (hilbertFactors S l) i := by
  subst h
  exact Category.comp_id _

private def swapHom : hilbertTriple S n m (n + m) ⟶ hilbertTriple S m n (m + n) :=
  tripleLift (hilbertFactors S (unionGraphLengths m n)) (hilbertTripleToBase S n m (n + m))
    (fun i ↦ tripleProjection (hilbertFactors S (unionGraphLengths n m)) (Equiv.swap 0 1 i) ≫
      eqToHom (congrArg (hilbertScheme S) (unionGraphLengths_swap n m i)))
    (fun i ↦ by
      rw [Category.assoc, hilbertToBase_cast S (unionGraphLengths_swap n m i),
        tripleProjection_toBase])

@[reassoc]
private theorem swapHom_comp_projection (i : Fin 3) :
    swapHom S n m ≫ tripleProjection (hilbertFactors S (unionGraphLengths m n)) i =
      tripleProjection (hilbertFactors S (unionGraphLengths n m)) (Equiv.swap 0 1 i) ≫
        eqToHom (congrArg (hilbertScheme S) (unionGraphLengths_swap n m i)) :=
  tripleLift_comp_projection ..

private theorem swapHom_comp_swapHom : swapHom S n m ≫ swapHom S m n = 𝟙 _ := by
  refine tripleProduct_hom_ext (hilbertFactors S (unionGraphLengths n m)) fun i ↦ ?_
  rw [Category.assoc, swapHom_comp_projection, swapHom_comp_projection_assoc, eqToHom_trans,
    Category.id_comp]
  exact tripleProjection_eqToHom S (Equiv.swap_apply_self ..) _

/-- The exchange of the first two factors of the product of three Hilbert schemes that
contains the union graph. The two output lengths `n + m` and `m + n` are identified. -/
def hilbertTripleSwap : hilbertTriple S n m (n + m) ≅ hilbertTriple S m n (m + n) where
  hom := swapHom S n m
  inv := swapHom S m n
  hom_inv_id := swapHom_comp_swapHom S n m
  inv_hom_id := swapHom_comp_swapHom S m n

variable {n m} {R : Type u} [CommRing R] [Algebra S R]

/-- The exchange of the first two factors in terms of families. -/
theorem hilbertFamilyTriple_swap (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    hilbertFamilyTriple S F G H ≫ (hilbertTripleSwap S n m).hom =
      hilbertFamilyTriple S G F (Nat.add_comm n m ▸ H) := by
  refine tripleProduct_hom_ext (hilbertFactors S (unionGraphLengths m n)) fun i ↦ ?_
  rw [Category.assoc]
  refine (congrArg _ (swapHom_comp_projection S n m i)).trans ?_
  rw [hilbertFamilyTriple_comp_projection_assoc,
    familyToHilbert_cast S (unionGraphLengths_swap n m i), hilbertFamilyTriple_comp_projection]
  fin_cases i <;> rfl

variable (n m)

omit [Algebra S R] in
private theorem exists_local_swap (x : Spec (CommRingCat.of R) ⟶ hilbertDisjointPairOpen S n m) :
    ∃ y : Spec (CommRingCat.of R) ⟶ hilbertDisjointPairOpen S m n,
      y ≫ hilbertUnionGraphMap S m n =
        x ≫ hilbertUnionGraphMap S n m ≫ (hilbertTripleSwap S n m).hom := by
  let f := (Spec.preimage (x ≫ hilbertUnionGraphMap S n m ≫ hilbertTripleToBase S n m _)).hom
  let : Algebra S R := f.toAlgebra
  obtain ⟨F, G, H, h⟩ := exists_hilbertFamilyTriple_eq S (x ≫ hilbertUnionGraphMap S n m)
    ((Category.assoc ..).trans (Spec.map_preimage _).symm)
  obtain ⟨hc, hH⟩ := (hilbertUnionGraph_factor_iff S F G H).mp ⟨x, h.symm⟩
  rw [← Category.assoc, ← h, hilbertFamilyTriple_swap]
  exact (hilbertUnionGraph_factor_iff S G F _).mpr
    ⟨hc.symm, by rw [AffineFamily.cast_ideal, hH, inf_comm]⟩

/-- The exchange of the first two factors maps the union graph into the union graph. -/
theorem exists_hilbertUnionGraphMap_swap :
    ∃ y : (hilbertDisjointPairOpen S n m : Scheme) ⟶ hilbertDisjointPairOpen S m n,
      y ≫ hilbertUnionGraphMap S m n =
        hilbertUnionGraphMap S n m ≫ (hilbertTripleSwap S n m).hom := by
  let 𝒰 := (hilbertDisjointPairOpen S n m : Scheme).affineCover
  have h (i) : ∃ y : 𝒰.X i ⟶ hilbertDisjointPairOpen S m n, y ≫ hilbertUnionGraphMap S m n =
      𝒰.f i ≫ hilbertUnionGraphMap S n m ≫ (hilbertTripleSwap S n m).hom :=
    exists_local_swap S n m (𝒰.f i)
  choose y hy using h
  refine ⟨𝒰.glueMorphisms y fun i j ↦ ?_, 𝒰.hom_ext _ _ fun i ↦ ?_⟩
  · rw [← cancel_mono (hilbertUnionGraphMap S m n), Category.assoc, Category.assoc, hy, hy,
      Limits.pullback.condition_assoc]
  · rw [𝒰.ι_glueMorphisms_assoc, hy]

/-- The exchange of the first two factors maps the ideal of the schematic image of the union
graph to the ideal of the schematic image. -/
theorem ker_hilbertUnionGraphMap_swap :
    (hilbertUnionGraphMap S n m).ker.map (hilbertTripleSwap S n m).hom =
      (hilbertUnionGraphMap S m n).ker := by
  have key (n m : ℕ) : (hilbertUnionGraphMap S m n).ker ≤
      (hilbertUnionGraphMap S n m).ker.map (hilbertTripleSwap S n m).hom := by
    obtain ⟨y, hy⟩ := exists_hilbertUnionGraphMap_swap S n m
    rw [Scheme.IdealSheafData.map_ker, ← hy]
    exact y.le_ker_comp _
  refine le_antisymm ?_ (key n m)
  refine (Scheme.IdealSheafData.map_mono _ (key m n)).trans_eq ?_
  dsimp only
  rw [← Scheme.IdealSheafData.map_comp]
  exact (congrArg _ (hilbertTripleSwap S m n).hom_inv_id).trans (Scheme.IdealSheafData.map_id _)

variable {n m}

/-- If a point lies on the schematic image of the union graph, then so does the point with
the first two factors exchanged. -/
theorem exists_factor_image_swap {W : Scheme.{u}} {x : W ⟶ hilbertTriple S n m (n + m)}
    (hx : ∃ a : W ⟶ (hilbertUnionGraphMap S n m).image,
      a ≫ (hilbertUnionGraphMap S n m).imageι = x) :
    ∃ a : W ⟶ (hilbertUnionGraphMap S m n).image,
      a ≫ (hilbertUnionGraphMap S m n).imageι = x ≫ (hilbertTripleSwap S n m).hom := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a ≫ Scheme.IdealSheafData.subschemeMap _ _ _
    (ker_hilbertUnionGraphMap_swap S n m).ge, ?_⟩
  rw [Category.assoc, Category.assoc]
  exact congrArg _ (Scheme.IdealSheafData.subschemeMap_subschemeι ..)

private theorem GraphTangent.swap {T : DiagramTriple} {φ : DiagramTangentFamily ℂ T.diagram}
    (hφ : GraphTangent T φ) : GraphTangent (swapInputs T) (swapFamily ℂ T φ) := by
  obtain ⟨h, a, ha⟩ := hφ
  obtain ⟨b, hb⟩ := exists_factor_image_swap ℂ ⟨a, ha⟩
  refine ⟨h.trans (Nat.add_comm ..), b, hb.trans ?_⟩
  rw [hilbertFamilyTriple_swap]
  refine congrArg (hilbertFamilyTriple ℂ _ _) (AffineFamily.ext ?_)
  rw [AffineFamily.cast_ideal, AffineFamily.cast_ideal]
  exact (AffineFamily.cast_ideal (h.trans (Nat.add_comm ..)) _).symm

private theorem swapFamily_swapFamily (K : Type*) [Field K] (T : DiagramTriple)
    (φ : DiagramTangentFamily K T.diagram) :
    swapFamily K (swapInputs T) (swapFamily K T φ) = φ :=
  funext fun r ↦ by cases r <;> rfl

/-- The exchange of the two inputs preserves tangency to the union graph. -/
theorem graphTangent_swapFamily_iff {T : DiagramTriple} {φ : DiagramTangentFamily ℂ T.diagram} :
    GraphTangent (swapInputs T) (swapFamily ℂ T φ) ↔ GraphTangent T φ :=
  ⟨fun h ↦ swapFamily_swapFamily ℂ T φ ▸ h.swap, GraphTangent.swap⟩

/-- The exchange of the two inputs maps the tangent space of the union graph to the tangent
space of the union graph. -/
theorem graphTangentSpace_swapInputs (T : DiagramTriple) :
    graphTangentSpace (swapInputs T) =
      (graphTangentSpace T).map (swapFamily ℂ T).toLinearMap := by
  rw [graphTangentSpace, graphTangentSpace, Submodule.map_span]
  refine congrArg _ (Set.ext fun ψ ↦ ⟨fun h ↦ ?_, ?_⟩)
  · exact ⟨swapFamily ℂ (swapInputs T) ψ, GraphTangent.swap h, swapFamily_swapFamily ℂ _ ψ⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact GraphTangent.swap hφ

/-- A family of tangent vectors lies in the tangent space of the union graph if and only if
the family with the two inputs exchanged does. An input may be empty. -/
theorem swapFamily_mem_iff {T : DiagramTriple} {φ} :
    swapFamily ℂ T φ ∈ graphTangentSpace (swapInputs T) ↔ φ ∈ graphTangentSpace T := by
  rw [graphTangentSpace_swapInputs]
  exact (swapFamily ℂ T).injective.mem_set_image

end Graph

section Spaces

/-- Exchange of the two inputs on the three positions of a triple. -/
def swapRole : Role ≃ Role where
  toFun | .left => .right | .right => .left | .output => .output
  invFun | .left => .right | .right => .left | .output => .output
  left_inv r := by cases r <;> rfl
  right_inv r := by cases r <;> rfl

@[simp] theorem diagram_swapInputs (T : DiagramTriple) (r : Role) :
    (swapInputs T).diagram (swapRole r) = T.diagram r := by cases r <;> rfl

/-- The bijection of the cells of a hook that exchanges the two inputs. -/
def swapCells (T : DiagramTriple) (a l : ℕ) :
    hookCells T a l ≃ hookCells (swapInputs T) a l :=
  (swapRole.prodCongr (.refl _)).subtypeEquiv fun ⟨r, x⟩ ↦ by
    cases r <;> simp only [mem_hookCells] <;> rfl

/-- The bijection of the rows that exchanges the two inputs. -/
def swapRows (N : ℕ) : Role × Fin N ≃ Role × Fin N := swapRole.prodCongr (.refl _)

variable (K : Type*) [Field K] (T : DiagramTriple)

private theorem swapFamily_mem_sector_iff {φ : DiagramTangentFamily K T.diagram} {u v : ℤ} :
    swapFamily K T φ ∈ tangentFamilySector K (swapInputs T).diagram u v ↔
      φ ∈ tangentFamilySector K T.diagram u v := by
  rw [mem_tangentFamilySector, mem_tangentFamilySector, ← swapRole.forall_congr_right]
  exact forall_congr' fun r ↦ by cases r <;> rfl

variable (V : Submodule K (DiagramTangentFamily K T.diagram))

private theorem map_inf_sector (u v : ℤ) :
    V.map (swapFamily K T).toLinearMap ⊓ tangentFamilySector K (swapInputs T).diagram u v =
      (V ⊓ tangentFamilySector K T.diagram u v).map (swapFamily K T).toLinearMap := by
  ext ψ
  obtain ⟨φ, rfl⟩ := (swapFamily K T).surjective ψ
  rw [Submodule.mem_inf, swapFamily_mem_sector_iff]
  simp only [LinearEquiv.coe_toLinearMap, Submodule.mem_map, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Submodule.mem_inf]

/-- The spaces of readings correspond under the exchange of the two inputs. -/
theorem readingSpace_map_swapFamily (a l : ℕ) :
    readingSpace K (swapInputs T) (V.map (swapFamily K T).toLinearMap) a l =
      (readingSpace K T V a l).map
        (LinearEquiv.funCongrLeft K K (swapCells T a l).symm).toLinearMap := by
  rw [readingSpace, readingSpace, map_inf_sector, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ ↦ funext fun s ↦ ?_
  obtain ⟨⟨⟨r, x⟩, hs⟩, rfl⟩ := (swapCells T a l).surjective s
  change _ = cellReading K T a l φ ((swapCells T a l).symm (swapCells T a l _))
  rw [Equiv.symm_apply_apply]
  cases r <;> rfl

/-- The row spaces correspond under the exchange of the two inputs. -/
theorem rowSpace_map_swapFamily (N l j : ℕ) :
    rowSpace K (swapInputs T) (V.map (swapFamily K T).toLinearMap) N l j =
      (rowSpace K T V N l j).map (LinearEquiv.funCongrLeft K K (swapRows N).symm).toLinearMap := by
  ext w
  obtain ⟨w, rfl⟩ := (LinearEquiv.funCongrLeft K K (swapRows N).symm).surjective w
  refine Iff.trans ?_ (LinearEquiv.funCongrLeft K K (swapRows N).symm).injective.mem_set_image.symm
  change (∃ ψ ∈ _, _) ↔ ∃ φ ∈ _, _
  rw [map_inf_sector]
  refine Set.exists_mem_image.trans (exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_)
  rw [← (swapRows N).forall_congr_right]
  refine forall_congr' fun ⟨r, i⟩ ↦ ?_
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply]
  cases r <;> rfl

/-- The space of readings of the tangent space of the union graph for the exchanged inputs. -/
theorem readingSpace_swapInputs (a l : ℕ) :
    readingSpace ℂ (swapInputs T) (graphTangentSpace (swapInputs T)) a l =
      (readingSpace ℂ T (graphTangentSpace T) a l).map
        (LinearEquiv.funCongrLeft ℂ ℂ (swapCells T a l).symm).toLinearMap := by
  rw [graphTangentSpace_swapInputs, readingSpace_map_swapFamily]

/-- The row spaces of the tangent space of the union graph for the exchanged inputs. -/
theorem rowSpace_swapInputs (N l j : ℕ) :
    rowSpace ℂ (swapInputs T) (graphTangentSpace (swapInputs T)) N l j =
      (rowSpace ℂ T (graphTangentSpace T) N l j).map
        (LinearEquiv.funCongrLeft ℂ ℂ (swapRows N).symm).toLinearMap := by
  rw [graphTangentSpace_swapInputs, rowSpace_map_swapFamily]

end Spaces

end QtSelection.ContentRule
