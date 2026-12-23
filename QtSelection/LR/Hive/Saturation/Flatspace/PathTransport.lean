import Mathlib.Logic.Relation
import Mathlib.Order.Basic

/-!
# Transport along marked sides

Each eligible side of a patch crosses to a reciprocal side of its neighbor.
Inside a patch it can continue through at most one reciprocal mate. The
rank strictly separates all entering sides from all leaving sides in a
patch, so a path never marks two entering or two leaving sides of a patch.
-/

namespace QtSelection.LR.Hive.Saturation

/-- `S` indexes the oriented incidences of eligible sides with patches `P`.
The height of a shared side is the same on both sides of that incidence. -/
structure SideTransport (S P R : Type*) [LinearOrder R] where
  patch : S → P
  enter : S → Prop
  rank : S → R
  cross : S → S
  cross_involutive : Function.Involutive cross
  cross_enter : ∀ s, enter (cross s) ↔ ¬ enter s
  rank_cross : ∀ s, rank (cross s) = rank s
  mate : S → Option S
  mate_reciprocal : ∀ {s t}, mate s = some t → mate t = some s
  mate_patch : ∀ {s t}, mate s = some t → patch s = patch t
  mate_enter : ∀ {s t}, mate s = some t → (enter t ↔ ¬ enter s)
  rank_separates : ∀ {s t}, patch s = patch t → enter s → ¬ enter t → rank s < rank t

namespace SideTransport

variable {S P R : Type*} [LinearOrder R] (T : SideTransport S P R)

abbrev Entering := {s : S // T.enter s}

/-- A step continues through the current patch, then crosses the next side. -/
def Step (x y : T.Entering) : Prop := T.mate x.val = some (T.cross y.val)

abbrev Reaches := Relation.ReflTransGen T.Step

private theorem step_rightUnique : Relator.RightUnique T.Step := by
  intro x y z hy hz
  exact Subtype.ext (T.cross_involutive.injective (Option.some.inj (hy.symm.trans hz)))

private theorem step_leftUnique : Relator.RightUnique (Function.swap T.Step) := by
  intro x y z hy hz
  exact Subtype.ext (Option.some.inj ((T.mate_reciprocal hy).symm.trans (T.mate_reciprocal hz)))

private theorem rank_lt_of_step {x y : T.Entering} (h : T.Step x y) :
    T.rank x.val < T.rank y.val := by
  rw [← T.rank_cross y.val]
  exact T.rank_separates (T.mate_patch h) x.property (fun hy ↦ (T.cross_enter y.val).mp hy y.property)

private theorem rank_le_of_reaches {x y : T.Entering} (h : T.Reaches x y) :
    T.rank x.val ≤ T.rank y.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hStep ih => exact ih.trans (T.rank_lt_of_step hStep).le

/-- The directed chain reachable forward or backward from the starting
entering incidence. -/
def OnChain (root x : T.Entering) : Prop := T.Reaches root x ∨ T.Reaches x root

private theorem reaches_total_onChain {root x y : T.Entering}
    (hx : T.OnChain root x) (hy : T.OnChain root y) : T.Reaches x y ∨ T.Reaches y x := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Relation.ReflTransGen.total_of_right_unique T.step_rightUnique hx hy
  · exact Or.inr (hy.trans hx)
  · exact Or.inl (hx.trans hy)
  · simpa only [Relation.reflTransGen_swap, or_comm] using
      Relation.ReflTransGen.total_of_right_unique T.step_leftUnique (Relation.ReflTransGen.swap _ _ hx)
        (Relation.ReflTransGen.swap _ _ hy)

private theorem onChain_iff_of_step (root : T.Entering) {x y : T.Entering} (h : T.Step x y) :
    T.OnChain root x ↔ T.OnChain root y := by
  have hR : T.Reaches x y := .single h
  constructor
  · rintro (hx | hx)
    · exact Or.inl (hx.trans hR)
    · exact Relation.ReflTransGen.total_of_right_unique T.step_rightUnique hx hR
  · rintro (hy | hy)
    · simpa only [OnChain, Relation.reflTransGen_swap, or_comm] using
        Relation.ReflTransGen.total_of_right_unique T.step_leftUnique
          (Relation.ReflTransGen.swap _ _ hy) (Relation.ReflTransGen.swap _ _ hR)
    · exact Or.inr (hR.trans hy)

/-- The entering side of the geometric edge underlying an incidence. -/
noncomputable def enteringSide (s : S) : T.Entering := by
  classical
  exact if hs : T.enter s then ⟨s, hs⟩ else ⟨T.cross s, (T.cross_enter s).mpr hs⟩

theorem enteringSide_of_enter {s : S} (hs : T.enter s) : T.enteringSide s = ⟨s, hs⟩ :=
  dite_eq_left hs

theorem enteringSide_of_leave {s : S} (hs : ¬ T.enter s) :
    T.enteringSide s = ⟨T.cross s, (T.cross_enter s).mpr hs⟩ :=
  dite_eq_right hs

@[simp] theorem enteringSide_cross (s : S) : T.enteringSide (T.cross s) = T.enteringSide s := by
  by_cases hs : T.enter s
  · have hc : ¬ T.enter (T.cross s) := fun h ↦ (T.cross_enter s).mp h hs
    rw [T.enteringSide_of_leave hc, T.enteringSide_of_enter hs]
    exact Subtype.ext (T.cross_involutive s)
  · rw [T.enteringSide_of_enter ((T.cross_enter s).mpr hs), T.enteringSide_of_leave hs]

/-- An incidence is marked when its geometric side lies on the chain
through the starting side. -/
def Marked (seed s : S) : Prop := T.OnChain (T.enteringSide seed) (T.enteringSide s)

@[simp] theorem marked_seed (seed : S) : T.Marked seed seed := Or.inl .refl

@[simp] theorem marked_cross_iff (seed s : S) : T.Marked seed (T.cross s) ↔ T.Marked seed s := by
  simp [Marked]

private theorem step_enteringSide_of_mate {s t : S} (h : T.mate s = some t) (hs : T.enter s) :
    T.Step (T.enteringSide s) (T.enteringSide t) := by
  have ht : ¬ T.enter t := fun ht ↦ (T.mate_enter h).mp ht hs
  rw [T.enteringSide_of_enter hs, T.enteringSide_of_leave ht]
  change T.mate s = some (T.cross (T.cross t))
  rwa [T.cross_involutive t]

theorem marked_iff_of_mate (seed : S) {s t : S} (h : T.mate s = some t) :
    T.Marked seed s ↔ T.Marked seed t := by
  by_cases hs : T.enter s
  · exact T.onChain_iff_of_step _ (T.step_enteringSide_of_mate h hs)
  · exact (T.onChain_iff_of_step _
      (T.step_enteringSide_of_mate (T.mate_reciprocal h) ((T.mate_enter h).mpr hs))).symm

private theorem enter_eq_of_marked {seed s t : S} (hm : T.Marked seed s)
    (hn : T.Marked seed t) (hp : T.patch s = T.patch t) (hs : T.enter s) (ht : T.enter t) : s = t := by
  let x : T.Entering := ⟨s, hs⟩
  let y : T.Entering := ⟨t, ht⟩
  rw [Marked, T.enteringSide_of_enter hs] at hm
  rw [Marked, T.enteringSide_of_enter ht] at hn
  have hNo {x y : T.Entering} (hp : T.patch x.val = T.patch y.val)
      (hx : T.Reaches x y) : x = y := by
    rcases hx.cases_head with he | ⟨z, hStep, hReach⟩
    · exact he
    have hP : T.patch y.val = T.patch (T.cross z.val) := hp.symm.trans (T.mate_patch hStep)
    have hN : ¬ T.enter (T.cross z.val) := fun hz ↦ (T.cross_enter z.val).mp hz z.property
    have hLt := T.rank_separates hP y.property hN
    rw [T.rank_cross] at hLt
    exact ((not_lt_of_ge (T.rank_le_of_reaches hReach)) hLt).elim
  have h := T.reaches_total_onChain (x := x) (y := y) hm hn
  exact congrArg Subtype.val (h.elim (hNo hp) (fun h' ↦ (hNo hp.symm h').symm))

private theorem leave_eq_of_marked {seed s t : S} (hm : T.Marked seed s)
    (hn : T.Marked seed t) (hp : T.patch s = T.patch t) (hs : ¬ T.enter s) (ht : ¬ T.enter t) : s = t := by
  let x : T.Entering := ⟨T.cross s, (T.cross_enter s).mpr hs⟩
  let y : T.Entering := ⟨T.cross t, (T.cross_enter t).mpr ht⟩
  rw [Marked, T.enteringSide_of_leave hs] at hm
  rw [Marked, T.enteringSide_of_leave ht] at hn
  have hNo {a b : S} (ha : ¬ T.enter a) (hb : ¬ T.enter b) (hp : T.patch a = T.patch b)
      (h : T.Reaches ⟨T.cross a, (T.cross_enter a).mpr ha⟩
        ⟨T.cross b, (T.cross_enter b).mpr hb⟩) : a = b := by
    rcases h.cases_tail with he | ⟨z, hReach, hStep⟩
    · exact T.cross_involutive.injective (congrArg Subtype.val he.symm)
    have hMate : T.mate z.val = some b := by
      change T.mate z.val = some (T.cross (T.cross b)) at hStep
      rwa [T.cross_involutive b] at hStep
    have hLt := T.rank_separates ((T.mate_patch hMate).trans hp.symm) z.property ha
    have hLe := T.rank_le_of_reaches hReach
    rw [T.rank_cross] at hLe
    exact ((not_lt_of_ge hLe) hLt).elim
  have h := T.reaches_total_onChain (x := x) (y := y) hm hn
  exact h.elim (hNo hs ht hp) (fun h' ↦ (hNo ht hs hp.symm h').symm)

private theorem mate_of_marked_enter_leave {seed s t : S} (hm : T.Marked seed s)
    (hn : T.Marked seed t) (hp : T.patch s = T.patch t) (hs : T.enter s) (ht : ¬ T.enter t) :
    T.mate s = some t := by
  let x : T.Entering := ⟨s, hs⟩
  let y : T.Entering := ⟨T.cross t, (T.cross_enter t).mpr ht⟩
  have hx : T.OnChain (T.enteringSide seed) x := by simpa [Marked, T.enteringSide_of_enter hs] using hm
  have hy : T.OnChain (T.enteringSide seed) y := by simpa [Marked, T.enteringSide_of_leave ht] using hn
  have hLt : T.rank x.val < T.rank y.val := by
    change T.rank s < T.rank (T.cross t)
    rw [T.rank_cross]
    exact T.rank_separates hp hs ht
  have hReach : T.Reaches x y := (T.reaches_total_onChain hx hy).resolve_right
    (fun h ↦ (not_lt_of_ge (T.rank_le_of_reaches h)) hLt)
  rcases hReach.cases_tail with he | ⟨z, _, hStep⟩
  · exact ((ne_of_lt hLt) (congrArg (fun e : T.Entering ↦ T.rank e.val) he.symm)).elim
  have hMate : T.mate z.val = some t := by
    change T.mate z.val = some (T.cross (T.cross t)) at hStep
    rwa [T.cross_involutive t] at hStep
  have hz : T.Marked seed z.val := by
    rw [Marked, T.enteringSide_of_enter z.property]
    exact (T.onChain_iff_of_step _ hStep).mpr hy
  rw [T.enter_eq_of_marked hm hz (hp.trans (T.mate_patch hMate).symm) hs z.property]
  exact hMate

/-- A marked side and its mate account for all marks in their patch. -/
theorem marked_iff_eq_or_mate_of_same_patch {seed s t : S}
    (hm : T.Marked seed s) (hp : T.patch s = T.patch t) :
    T.Marked seed t ↔ t = s ∨ T.mate s = some t := by
  constructor
  · intro hn
    by_cases hs : T.enter s <;> by_cases ht : T.enter t
    · exact Or.inl (T.enter_eq_of_marked hm hn hp hs ht).symm
    · exact Or.inr (T.mate_of_marked_enter_leave hm hn hp hs ht)
    · exact Or.inr (T.mate_reciprocal (T.mate_of_marked_enter_leave hn hm hp.symm ht hs))
    · exact Or.inl (T.leave_eq_of_marked hm hn hp hs ht).symm
  · rintro (rfl | h)
    · exact hm
    · exact (T.marked_iff_of_mate seed h).mp hm

end SideTransport

end QtSelection.LR.Hive.Saturation
