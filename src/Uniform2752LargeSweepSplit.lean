import Uniform2752LargeSweepResidual

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [DecidableEq X]

/-- Total assignments are padded with none off the destination set.
The edge relation records the chronological restrictions. -/
def admissible (E : X → X → Prop) (A R : Finset X) (f : X → Option X) : Prop :=
  distinct f ∧ ∀ y x, f y = some x → x ∈ A ∧ y ∈ R ∧ E x y

def keep (U : Finset X) (z : Option X) : Option X :=
  z.bind (fun x => if x ∈ U then some x else none)

theorem keep_iff (U : Finset X) (z : Option X) (x : X) :
    keep U z = some x ↔ z = some x ∧ x ∈ U := by
  cases z with
  | none => simp [keep]
  | some y =>
    by_cases hy : y ∈ U <;> by_cases eq : y = x <;> simp_all [keep]

/-- Edges supplied by the newest root, whose monomial is U. -/
def newest (U R : Finset X) (f : X → Option X) (y : R) := keep U (f y.val)

def earlier (U : Finset X) (f : X → Option X) (y : X) :=
  if keep U (f y) = none then f y else none

theorem earlier_iff (U : Finset X) (f : X → Option X) (y x : X) :
    earlier U f y = some x ↔ f y = some x ∧ x ∉ U := by
  unfold earlier
  cases f y with
  | none => simp [keep]
  | some z =>
    by_cases h : z ∈ U <;> by_cases eq : z = x <;> simp_all [keep]

theorem newest_distinct (U R : Finset X) {f : X → Option X} (d : distinct f) :
    distinct (newest U R f) := by
  intro y z x hy hz
  exact Subtype.ext (d _ _ x ((keep_iff _ _ _).mp hy).1 ((keep_iff _ _ _).mp hz).1)

theorem split_valid {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) :
    admissible E A (W ∪ residual R (newest U R f)) (earlier U f) := by
  constructor
  · exact fun y z x hy hz => ok.1 y z x ((earlier_iff _ _ _ _).mp hy).1
      ((earlier_iff _ _ _ _).mp hz).1
  · intro y x hx
    obtain ⟨eq,ne⟩ := (earlier_iff _ _ _ _).mp hx
    obtain ⟨mem,place,edge⟩ := ok.2 y x eq
    refine ⟨(mem_union.mp mem).resolve_right ne,?_,edge⟩
    rcases mem_union.mp place with hy | hy
    · exact mem_union_left _ hy
    · refine mem_union_right _ (mem_filter.mpr ⟨hy,fun h => ?_⟩)
      simp [newest,eq,keep,ne]

#print axioms split_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
