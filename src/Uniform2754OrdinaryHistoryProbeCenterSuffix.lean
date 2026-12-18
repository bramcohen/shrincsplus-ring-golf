import Uniform2754OrdinaryHistoryProbeCenterInvoice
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
variable {H J : Type} (r : Ranks J) (a : H → Path) (c : H → PhysicalRanks.Column)
  (j : H → J) (w : Path)
def tapesOf : Tapes H := ⟨fun i => (a i).site,fun i => (a i).dir,fun i => (a i).follows⟩
def required : Probe → Prop
  | .later t ys => 36≤t ∧ t<44 ∧ ys.length=45-t
  | .last _ => True
  | _ => False

def terminal :=
  (∀ t,36≤t → t<44 → Valid (tapesOf a) w (r.helper ∘ j) r.goal t) ∧
  Guard (fun i => endAt (a i) (r.column (c i))) (endAt w r.last)

theorem oneBranch (i : H) (ys : List Bool) (t : ℕ) (x : Site) :
    branchHit (unitTape (a i)) () ys t x ↔ branchHit (tapesOf a) i ys t x := by
  induction ys generalizing t x with
  | nil => simp [branchHit]
  | cons b ys ih => rw [branchHit,branchHit,ih];rfl

theorem suppliesAll (h : terminal r a c j w) :
    ∀ q,required q → ∃ i,serves w r (a i) (c i) (j i) q := by
  intro q hq
  cases q with
  | early | cover => exact False.elim hq
  | last i => exact (Masks.splitGuard _ _).mp h.2 i
  | later t ys =>
    obtain ⟨lo,hi,len⟩ := hq
    rcases h.1 t lo hi with e|⟨i,f,g⟩
    · rw [show 45-t=44-t+1 by omega,branchAll] at e
      obtain ⟨i,d⟩ := e ys (by omega)
      exact ⟨i,lo,hi,len,Or.inr ((oneBranch a i ys _ _).mpr d)⟩
    exact ⟨i,lo,hi,len,Or.inl (Or.inr ⟨(),f,g⟩)⟩
#print axioms suppliesAll
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
