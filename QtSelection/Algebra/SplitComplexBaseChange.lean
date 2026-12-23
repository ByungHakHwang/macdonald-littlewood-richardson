import QtSelection.Algebra.QuotientLineBaseChange

/-!
# Coefficient change of split determinant complexes
-/

noncomputable section

open scoped TensorProduct
open Module

namespace QtSelection.Algebra

section Tensor

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {X Y Z X' Y' Z' : Type*}
  [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid Z] [Module R Z]
  [AddCommMonoid X'] [Module R X'] [Module A X'] [IsScalarTower R A X']
  [AddCommMonoid Y'] [Module R Y'] [Module A Y'] [IsScalarTower R A Y']
  [AddCommMonoid Z'] [Module R Z'] [Module A Z'] [IsScalarTower R A Z']

/-- Tensor two coefficient-change maps and use the tensor product over the
new coefficient ring in the target. -/
def tensorCoefficientMap (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') :
    X ⊗[R] Y →ₗ[R] X' ⊗[A] Y' :=
  TensorProduct.lift (((TensorProduct.mk A X' Y').restrictScalars₁₂ R R).compl₁₂ u v)

@[simp] theorem tensorCoefficientMap_tmul
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') (x : X) (y : Y) :
    tensorCoefficientMap (A := A) u v (x ⊗ₜ[R] y) = u x ⊗ₜ[A] v y :=
  rfl

private theorem tensorCoefficientMap_comm
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') (z : X ⊗[R] Y) :
    TensorProduct.comm A X' Y' (tensorCoefficientMap (A := A) u v z) =
      tensorCoefficientMap (A := A) v u (TensorProduct.comm R X Y z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorCoefficientMap_assoc
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') (w : Z →ₗ[R] Z')
    (z : (X ⊗[R] Y) ⊗[R] Z) :
    TensorProduct.assoc A X' Y' Z' (tensorCoefficientMap (A := A) (tensorCoefficientMap u v) w z) =
      tensorCoefficientMap (A := A) u (tensorCoefficientMap v w) (TensorProduct.assoc R X Y Z z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x z =>
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorCoefficientMap_assoc_symm
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') (w : Z →ₗ[R] Z')
    (z : X ⊗[R] (Y ⊗[R] Z)) :
    (TensorProduct.assoc A X' Y' Z').symm
        (tensorCoefficientMap (A := A) u (tensorCoefficientMap v w) z) =
      tensorCoefficientMap (A := A) (tensorCoefficientMap u v) w
        ((TensorProduct.assoc R X Y Z).symm z) := by
  apply (TensorProduct.assoc A X' Y' Z').injective
  rw [LinearEquiv.apply_symm_apply, tensorCoefficientMap_assoc, LinearEquiv.apply_symm_apply]

/-- Extension on the left tensor factor commutes with a compatible map on the right. -/
theorem tensorCoefficientMap_lTensor
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') (w : Z →ₗ[R] Z')
    (f : Y ≃ₗ[R] Z) (f' : Y' ≃ₗ[A] Z')
    (h : ∀ y, f' (v y) = w (f y)) (z : X ⊗[R] Y) :
    f'.lTensor X' (tensorCoefficientMap (A := A) u v z) =
      tensorCoefficientMap (A := A) u w (f.lTensor X z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [LinearEquiv.lTensor_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorCoefficientMap_rTensor
    (u : X →ₗ[R] X') (v : Y →ₗ[R] Y') (w : Z →ₗ[R] Z')
    (f : Y ≃ₗ[R] Z) (f' : Y' ≃ₗ[A] Z')
    (h : ∀ y, f' (v y) = w (f y)) (z : Y ⊗[R] X) :
    f'.rTensor X' (tensorCoefficientMap (A := A) v u z) =
      tensorCoefficientMap (A := A) w u (f.rTensor X z) := by
  induction z using TensorProduct.inductionOn with
  | tmul y x => simp [LinearEquiv.rTensor_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

section Lines

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {P P' : Type*} [AddCommGroup P] [Module R P]
  [AddCommGroup P'] [Module A P'] [Module R P'] [IsScalarTower R A P'] {p : ℕ}

private theorem exists_topWedge_tmul {Y : Type*} [AddCommMonoid Y] [Module R Y]
    (b : Basis (Fin p) R P) (z : (⋀[R]^p P) ⊗[R] Y) :
    ∃ y : Y, z = (topExteriorBasis b) () ⊗ₜ[R] y := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    let t := topExteriorBasis b
    let a := t.repr x ()
    have hx : x = a • t () := by simpa [t, a] using (t.sum_repr x).symm
    exact ⟨a • y, by rw [hx, TensorProduct.smul_tmul, TensorProduct.tmul_smul]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, (TensorProduct.tmul_add _ _ _).symm⟩

private theorem cancelDeterminantLeft_coefficient
    {X Y X' Y' : Type*}
    [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]
    [AddCommMonoid X'] [Module R X'] [Module A X'] [IsScalarTower R A X']
    [AddCommMonoid Y'] [Module R Y'] [Module A Y'] [IsScalarTower R A Y']
    (b : Basis (Fin p) R P) (b' : Basis (Fin p) A P')
    (u : (⋀[R]^p P) →ₗ[R] (⋀[A]^p P'))
    (hu : u (topExteriorBasis b ()) = topExteriorBasis b' ())
    (f : X →ₗ[R] X') (g : Y →ₗ[R] Y')
    (e : (⋀[R]^p P) ⊗[R] X ≃ₗ[R] (⋀[R]^p P) ⊗[R] Y)
    (e' : (⋀[A]^p P') ⊗[A] X' ≃ₗ[A] (⋀[A]^p P') ⊗[A] Y')
    (h : ∀ z, e' (tensorCoefficientMap (A := A) u f z) =
      tensorCoefficientMap (A := A) u g (e z)) (x : X) :
    cancelDeterminantLeft b' e' (f x) = g (cancelDeterminantLeft b e x) := by
  obtain ⟨y, hy⟩ := exists_topWedge_tmul b (e (topExteriorBasis b () ⊗ₜ[R] x))
  have hy' := h (topExteriorBasis b () ⊗ₜ[R] x)
  rw [hy, tensorCoefficientMap_tmul, tensorCoefficientMap_tmul, hu] at hy'
  rw [cancelDeterminantLeft_apply b e x y hy]
  exact cancelDeterminantLeft_apply b' e' (f x) (g y) hy'

variable {DK DI DV DW DH DK' DI' DV' DW' DH' : Type*}
  [AddCommMonoid DK] [Module R DK] [AddCommMonoid DI] [Module R DI]
  [AddCommMonoid DV] [Module R DV] [AddCommMonoid DW] [Module R DW]
  [AddCommMonoid DH] [Module R DH]
  [AddCommMonoid DK'] [Module R DK'] [Module A DK'] [IsScalarTower R A DK']
  [AddCommMonoid DI'] [Module R DI'] [Module A DI'] [IsScalarTower R A DI']
  [AddCommMonoid DV'] [Module R DV'] [Module A DV'] [IsScalarTower R A DV']
  [AddCommMonoid DW'] [Module R DW'] [Module A DW'] [IsScalarTower R A DW']
  [AddCommMonoid DH'] [Module R DH'] [Module A DH'] [IsScalarTower R A DH']

local notation "DP" => (⋀[R]^p P)
local notation "DP'" => (⋀[A]^p P')
local notation "tensorMap" => tensorCoefficientMap (A := A)

/-- The determinant calculation for the three split sequences commutes
with extending coefficients on the determinant lines. -/
theorem splitComplexDeterminantFromLines_coefficient
    (b : Basis (Fin p) R P) (b' : Basis (Fin p) A P')
    (u : DP →ₗ[R] DP') (hu : u (topExteriorBasis b ()) = topExteriorBasis b' ())
    (k : DK →ₗ[R] DK') (i : DI →ₗ[R] DI') (v : DV →ₗ[R] DV')
    (w : DW →ₗ[R] DW') (t : DH →ₗ[R] DH')
    (m : DK ⊗[R] DI ≃ₗ[R] DP ⊗[R] DP)
    (m' : DK' ⊗[A] DI' ≃ₗ[A] DP' ⊗[A] DP')
    (s : DI ⊗[R] DW ≃ₗ[R] DP) (s' : DI' ⊗[A] DW' ≃ₗ[A] DP')
    (g : DP ⊗[R] DH ≃ₗ[R] DK ⊗[R] DV) (g' : DP' ⊗[A] DH' ≃ₗ[A] DK' ⊗[A] DV')
    (hm : ∀ z, m' (tensorMap k i z) = tensorMap u u (m z))
    (hs : ∀ z, s' (tensorMap i w z) = u (s z))
    (hg : ∀ z, g' (tensorMap u t z) = tensorMap k v (g z)) (x : DH) :
    splitComplexDeterminantFromLines b' m' s' g' (t x) =
      tensorMap v w (splitComplexDeterminantFromLines b m s g x) := by
  let ms : DP ⊗[R] DK ≃ₗ[R] DP ⊗[R] (DP ⊗[R] DW) :=
    TensorProduct.comm R _ _ ≪≫ₗ s.symm.lTensor DK ≪≫ₗ
      (TensorProduct.assoc R _ _ _).symm ≪≫ₗ m.rTensor DW ≪≫ₗ TensorProduct.assoc R _ _ _
  let ms' : DP' ⊗[A] DK' ≃ₗ[A] DP' ⊗[A] (DP' ⊗[A] DW') :=
    TensorProduct.comm A _ _ ≪≫ₗ s'.symm.lTensor DK' ≪≫ₗ
      (TensorProduct.assoc A _ _ _).symm ≪≫ₗ m'.rTensor DW' ≪≫ₗ TensorProduct.assoc A _ _ _
  have hsinv (z : DP) : s'.symm (u z) = tensorMap i w (s.symm z) := by
    apply s'.injective
    rw [LinearEquiv.apply_symm_apply, hs, LinearEquiv.apply_symm_apply]
  have hms (z : DP ⊗[R] DK) : ms' (tensorMap u k z) = tensorMap u (tensorMap u w) (ms z) := by
    simp only [ms, ms', LinearEquiv.trans_apply]
    rw [tensorCoefficientMap_comm, tensorCoefficientMap_lTensor k u (tensorMap i w) _ _ hsinv,
      tensorCoefficientMap_assoc_symm,
      tensorCoefficientMap_rTensor w (tensorMap k i) (tensorMap u u) m m' hm,
      tensorCoefficientMap_assoc]
  let c := cancelDeterminantLeft b ms
  let c' := cancelDeterminantLeft b' ms'
  have hc (z : DK) : c' (k z) = tensorMap u w (c z) :=
    cancelDeterminantLeft_coefficient b b' u hu k (tensorMap u w) ms ms' hms z
  unfold splitComplexDeterminantFromLines
  change cancelDeterminantLeft b'
      (g' ≪≫ₗ c'.rTensor DV' ≪≫ₗ TensorProduct.assoc A _ _ _ ≪≫ₗ
        (TensorProduct.comm A DW' DV').lTensor DP') (t x) =
    tensorMap v w (cancelDeterminantLeft b
      (g ≪≫ₗ c.rTensor DV ≪≫ₗ TensorProduct.assoc R _ _ _ ≪≫ₗ
        (TensorProduct.comm R DW DV).lTensor DP) x)
  apply cancelDeterminantLeft_coefficient b b' u hu
  intro z
  simp only [LinearEquiv.trans_apply]
  rw [hg, tensorCoefficientMap_rTensor v k (tensorMap u w) c c' hc, tensorCoefficientMap_assoc,
      tensorCoefficientMap_lTensor u (tensorMap w v) (tensorMap v w) _ _
        (tensorCoefficientMap_comm w v)]

end Lines

section Exterior

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

local notation "includeTensor" => TensorProduct.mk R A

/-- The map on exterior powers induced by a coefficient-linear map of
the underlying modules. -/
def exteriorCoefficientMap (n : ℕ) (u : M →ₗ[R] N) : (⋀[R]^n M) →ₗ[R] (⋀[A]^n N) :=
  (((exteriorPower.map n ((TensorProduct.isBaseChange R M A).lift u)).comp
    (exteriorPowerBaseChange R A M n).toLinearMap).restrictScalars R).comp
      (includeTensor (⋀[R]^n M) 1)

@[simp] theorem exteriorCoefficientMap_ιMulti (n : ℕ) (u : M →ₗ[R] N) (x : Fin n → M) :
    exteriorCoefficientMap (A := A) n u (exteriorPower.ιMulti R n x) =
      exteriorPower.ιMulti A n (u ∘ x) := by
  change exteriorPower.map n ((TensorProduct.isBaseChange R M A).lift u)
    (exteriorPowerBaseChange R A M n ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R n x)) = _
  rw [exteriorPowerBaseChange_tmul_ιMulti, one_smul, exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact (TensorProduct.isBaseChange R M A).lift_eq u (x i)

/-- The exterior coefficient map factors through the exterior scalar-extension isomorphism. -/
theorem exteriorCoefficientMap_of_equiv (n : ℕ) (u : A ⊗[R] M ≃ₗ[A] N) (x : ⋀[R]^n M) :
    exteriorCoefficientMap (A := A) n ((u.toLinearMap.restrictScalars R).comp (includeTensor M 1)) x =
      exteriorMapEquiv n u (exteriorPowerBaseChange R A M n ((1 : A) ⊗ₜ[R] x)) := by
  let v := (u.toLinearMap.restrictScalars R).comp (includeTensor M 1)
  have hv : (TensorProduct.isBaseChange R M A).lift v = u.toLinearMap :=
    (TensorProduct.isBaseChange R M A).algHom_ext _ _ (fun y ↦
      (TensorProduct.isBaseChange R M A).lift_eq v y)
  change exteriorPower.map n ((TensorProduct.isBaseChange R M A).lift v)
    (exteriorPowerBaseChange R A M n ((1 : A) ⊗ₜ[R] x)) = _
  rw [hv]
  rfl

theorem exteriorCoefficientMap_includeTensor (n : ℕ) (x : ⋀[R]^n M) :
    exteriorCoefficientMap (A := A) n (includeTensor M 1) x =
      exteriorPowerBaseChange R A M n ((1 : A) ⊗ₜ[R] x) := by
  have h := exteriorCoefficientMap_of_equiv n (LinearEquiv.refl A (A ⊗[R] M)) x
  change exteriorCoefficientMap (A := A) n (includeTensor M 1) x =
    exteriorPower.map n LinearMap.id (exteriorPowerBaseChange R A M n ((1 : A) ⊗ₜ[R] x)) at h
  simpa using h

end Exterior

section ExtensionOfSplit

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {M K Q M' K' Q' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup K'] [Module R K'] [Module A K'] [IsScalarTower R A K']
  [AddCommGroup Q'] [Module R Q'] [Module A Q'] [IsScalarTower R A Q']
  {n m : ℕ}

local notation "extMap" => exteriorCoefficientMap (A := A)
local notation "tensorMap" => tensorCoefficientMap (A := A)

/-- The exterior product map of a split sequence commutes with coefficient
maps respecting the splitting, without any freeness assumption. -/
theorem splitDeterminantLineMap_coefficient
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[A] K' × Q')
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (he : ∀ z : K × Q, f (e.symm z) = e'.symm (u z.1, v z.2))
    (x : (⋀[R]^n K) ⊗[R] (⋀[R]^m Q)) :
    splitDeterminantLineMap n m e' (tensorMap (extMap n u) (extMap m v) x) =
      extMap (n + m) f (splitDeterminantLineMap n m e x) := by
  let left := ((splitDeterminantLineMap n m e').restrictScalars R).comp
    (tensorMap (extMap n u) (extMap m v))
  let right := (extMap (n + m) f).comp (splitDeterminantLineMap n m e)
  have h : left = right := by
    apply TensorProduct.ext'
    intro x y
    have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := K))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R m (M := Q))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    refine Submodule.span_induction₂
      (p := fun a b _ _ ↦ left (a ⊗ₜ[R] b) = right (a ⊗ₜ[R] b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      change splitDeterminantLineMap n m e'
          (tensorMap (extMap n u) (extMap m v) (exteriorPower.ιMulti R n a ⊗ₜ[R] exteriorPower.ιMulti R m b)) =
        extMap (n + m) f (splitDeterminantLineMap n m e (exteriorPower.ιMulti R n a ⊗ₜ[R] exteriorPower.ιMulti R m b))
      simp only [tensorCoefficientMap_tmul, exteriorCoefficientMap_ιMulti, splitDeterminantLineMap_ιMulti_tmul]
      congr 1
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa using (he (a j, 0)).symm
      · intro j
        simpa using (he (0, b j)).symm
    · intros
      simp
    · intros
      simp
    · intro a b c _ _ _ ha hb
      simp only [TensorProduct.add_tmul, map_add, ha, hb]
    · intro a b c _ _ _ hb hc
      simp only [TensorProduct.tmul_add, map_add, hb, hc]
    · intro a x y _ _ hxy
      simp only [← TensorProduct.smul_tmul', map_smul, hxy]
    · intro a x y _ _ hxy
      simp only [TensorProduct.tmul_smul, map_smul, hxy]
  exact DFunLike.congr_fun h x

/-- The determinant of a split sequence commutes with coefficient maps
respecting its chosen splitting. -/
theorem splitDeterminantLineEquiv_coefficient
    (bK : Basis (Fin n) R K) (bK' : Basis (Fin n) A K')
    (bQ : Basis (Fin m) R Q) (bQ' : Basis (Fin m) A Q')
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[A] K' × Q')
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (he : ∀ z : K × Q, f (e.symm z) = e'.symm (u z.1, v z.2))
    (x : (⋀[R]^n K) ⊗[R] (⋀[R]^m Q)) :
    splitDeterminantLineEquiv bK' bQ' e' (tensorMap (extMap n u) (extMap m v) x) =
      extMap (n + m) f (splitDeterminantLineEquiv bK bQ e x) := by
  exact splitDeterminantLineMap_coefficient e e' u f v he x

theorem splitDeterminantLineEquiv_symm_coefficient
    (bK : Basis (Fin n) R K) (bK' : Basis (Fin n) A K')
    (bQ : Basis (Fin m) R Q) (bQ' : Basis (Fin m) A Q')
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[A] K' × Q')
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (he : ∀ z : K × Q, f (e.symm z) = e'.symm (u z.1, v z.2)) (x : ⋀[R]^(n + m) M) :
    (splitDeterminantLineEquiv bK' bQ' e').symm (extMap (n + m) f x) =
      tensorMap (extMap n u) (extMap m v) ((splitDeterminantLineEquiv bK bQ e).symm x) := by
  apply (splitDeterminantLineEquiv bK' bQ' e').injective
  rw [LinearEquiv.apply_symm_apply, splitDeterminantLineEquiv_coefficient bK bK' bQ bQ' e e' u f v he,
    LinearEquiv.apply_symm_apply]

end ExtensionOfSplit

section ModuleComplex

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {P K I V W H P' K' I' V' W' H' : Type*}
  [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
  [AddCommGroup I] [Module R I] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
  [AddCommGroup P'] [Module R P'] [Module A P'] [IsScalarTower R A P']
  [AddCommGroup K'] [Module R K'] [Module A K'] [IsScalarTower R A K']
  [AddCommGroup I'] [Module R I'] [Module A I'] [IsScalarTower R A I']
  [AddCommGroup V'] [Module R V'] [Module A V'] [IsScalarTower R A V']
  [AddCommGroup W'] [Module A W']
  [AddCommGroup H'] [Module R H'] [Module A H'] [IsScalarTower R A H']
  {p k i v w h : ℕ}

local notation "extMap" => exteriorCoefficientMap (A := A)
local notation "tensorMap" => tensorCoefficientMap (A := A)

/-- A coefficient extension carries the degree-one scalar generator to the
degree-one scalar generator over the new ring. -/
theorem exteriorScalarOne_coefficient :
    extMap 1 (Algebra.linearMap R A) ((exteriorPower.oneEquiv R R).symm (1 : R)) =
      (exteriorPower.oneEquiv A A).symm (1 : A) := by
  have hR : (exteriorPower.oneEquiv R R).symm (1 : R) =
      exteriorPower.ιMulti R 1 (fun _ ↦ (1 : R)) := by
    apply (exteriorPower.oneEquiv R R).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.oneEquiv_ιMulti]
  have hA : (exteriorPower.oneEquiv A A).symm (1 : A) =
      exteriorPower.ιMulti A 1 (fun _ ↦ (1 : A)) := by
    apply (exteriorPower.oneEquiv A A).injective
    rw [LinearEquiv.apply_symm_apply, exteriorPower.oneEquiv_ιMulti]
  rw [hR, hA, exteriorCoefficientMap_ιMulti]
  congr 1
  funext i
  exact map_one (algebraMap R A)

end ModuleComplex

section ModuleScalarExtension

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {M N K Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]

/-- Base change of a split equivalence between two products. -/
def productSplitBaseChange (e : (M × N) ≃ₗ[R] K × Q) :
    ((A ⊗[R] M) × (A ⊗[R] N)) ≃ₗ[A] (A ⊗[R] K) × (A ⊗[R] Q) :=
  (TensorProduct.prodRight R A A M N).symm.trans (splitLinearEquivBaseChange R A (M × N) K Q e)

@[simp] theorem productSplitBaseChange_symm_tmul (e : (M × N) ≃ₗ[R] K × Q)
    (a : A) (k : K) (q : Q) :
    (productSplitBaseChange (A := A) e).symm (a ⊗ₜ[R] k, a ⊗ₜ[R] q) =
      (a ⊗ₜ[R] (e.symm (k, q)).1, a ⊗ₜ[R] (e.symm (k, q)).2) := by
  change TensorProduct.prodRight R A A M N
    ((splitLinearEquivBaseChange R A (M × N) K Q e).symm (a ⊗ₜ[R] k, a ⊗ₜ[R] q)) = _
  rw [splitLinearEquivBaseChange_symm_tmul, TensorProduct.prodRight_tmul]

variable {W : Type*} [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Free R W]

/-- Base change of the test splitting uses the canonical dual comparison
and multiplication on the scalar summand. -/
def testSplitBaseChange (e : M ≃ₗ[R] K × (Dual R W × R)) :
    (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] K) × (Dual A (A ⊗[R] W) × A) :=
  (splitLinearEquivBaseChange R A M K (Dual R W × R) e).trans
    ((LinearEquiv.refl A (A ⊗[R] K)).prodCongr
      ((TensorProduct.prodRight R A A (Dual R W) R).trans
        ((moduleDualBaseChange R A W).prodCongr (TensorProduct.AlgebraTensorModule.rid R A A))))

@[simp] theorem testSplitBaseChange_symm_tmul (e : M ≃ₗ[R] K × (Dual R W × R))
    (k : K) (d : Dual R W) (s : R) :
    (testSplitBaseChange (A := A) e).symm
        ((1 : A) ⊗ₜ[R] k, moduleDualBaseChange R A W ((1 : A) ⊗ₜ[R] d), algebraMap R A s) =
      (1 : A) ⊗ₜ[R] e.symm (k, d, s) := by
  apply (testSplitBaseChange (A := A) e).injective
  simp [testSplitBaseChange, splitLinearEquivBaseChange, TensorProduct.AlgebraTensorModule.rid_tmul,
    Algebra.smul_def]

end ModuleScalarExtension

end QtSelection.Algebra
