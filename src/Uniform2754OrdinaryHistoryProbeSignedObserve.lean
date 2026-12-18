import Uniform2754OrdinaryHistoryProbeSignedPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (w : Path)
structure Ranks (J : Type) where
  helper : J → ℕ → ℕ
  goal : ℕ → ℕ
  column : PhysicalRanks.Column → GuardWord
  last : GuardWord
variable (r : Ranks J)
def serves (a : Path) (c : PhysicalRanks.Column) (j : J) : Probe → Prop
  | .later t ys => 36 ≤ t ∧ t < 44 ∧ ys.length = 45-t ∧
      (Direct (unitTape a) w (fun _ => r.helper j) r.goal t ∨
        branchHit (unitTape a) () ys (t+1) (Sibling w t))
  | .last i => Masks.supplies (endAt a (r.column c)) (endAt w r.last) i
  | _ => False

theorem possible {a : Path} {c : PhysicalRanks.Column} {j : J} {q : Probe}
    (h : serves w r a c j q) : Possible w a q := by
  cases q with
  | early | cover => exact False.elim h
  | last i => exact ⟨_,_,h⟩
  | later t ys =>
    obtain ⟨u,v,f,h⟩ := h
    refine ⟨u,v,f,h.imp_left ?_⟩
    rintro (⟨_,e⟩|⟨_,e,_⟩)
    · change a.site (t+1) = Sibling w t at e
      rw [a.follows] at e
      exact e ▸ pairStep _ _
    change step (a.site t) (!(a.dir t))=Sibling w t at e
    exact e ▸ pairStep _ _

variable (S : Finset Probe)
def recorded (x : Leaf w J) : Finset Probe :=
  S.filter fun q => ∃ a c,(completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x.1 ∧ serves w r (completePath a c) c x.2 q

def allFires (x : Report (entire w)) : Finset Probe :=
  S.filter fun q => ∃ a c,(completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x ∧ Possible w (completePath a c) q

theorem recordsFit : Fits w (allFires w S) := fun _ _ h => (mem_filter.mp h).2

theorem recordsIn (x : Report (entire w)) (j : J) :
    recorded w r S (x,j) ⊆ allFires w S x := by
  intro q h
  obtain ⟨h,a,c,st,eq,ok⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨h,a,c,st,eq,possible w r ok⟩

theorem records {a : Path} {c : PhysicalRanks.Column} {j : J} {q : Probe}
    (st : (completePath a c).site 36 ≠ w.site 36) (need : q ∈ S)
    (h : serves w r (completePath a c) c j q) :
    q ∈ recorded w r S (report (entire w) a c,j) :=
  mem_filter.mpr ⟨need,_,_,st,rfl,h⟩

variable [Fintype J] [DecidableEq J] {X : Type} {p : X → Path}
theorem terminalCharge (j0 : J) (v : J → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (Account p w)) (bound : reserved L)
    (special : Account p w) (U : Finset Probe) :
    Signed.eval (recorded w r S) ((special::L).map (Account.source j0 v)) U ≤
    Signed.eval (recorded w r S) ((special::L).map (Account.price j0 v)) U :=
  guardedPrice j0 v tot low (recordsFit w S) (recordsIn w r S) L bound special U

#print axioms records
#print axioms terminalCharge
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
