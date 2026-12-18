import Uniform2754ChainRepairPhysicalPoolRule
import Uniform2754ChainRepairPhysicalNear
import Uniform2754ChainRepairPhysicalChoices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
def Lane.honest (a w : Contacts.Path) (s : ℕ) (p : Lane) :=
  (p=.centered ↔ live a w s=true) ∧ (p=.a → near a w s)

def Operation.fits (a w : Contacts.Path) (s : ℕ) (u : Operation) :=
  u.starts=live a w s ∧ u.finishes=live a w (s+4) ∧
  (u.fresh=true ∨ u=.early → near a w s) ∧
  (u.finishes=false → near a w (s+4) → u=.idle)

theorem stepLaws : ∀ u : Operation, ∀ p : Lane,∀ last : Bool,
    ((u.advances last p=.centered ↔ u.starts=true) ∧
      (u.advances last p=.a → u.fresh=true ∨ u=.early)) := by intro u p last; cases u <;> cases p <;> cases last <;> decide +kernel

theorem follow {u : Operation} {p : Lane} (m : u.fits a w s) (h : p.honest a w (s+4))
    (last : Bool) : u.agrees p ∧ (u.advances last p).honest a w s := by
  obtain ⟨first,ends,here,next⟩ := m
  obtain ⟨x,y⟩ := stepLaws u p last
  refine ⟨⟨by rw [ends];exact h.1.symm,?_⟩,by rw [x,first],fun t => here (y t)⟩
  intro e
  apply next _ (h.2 e)
  rw [ends,Bool.eq_false_iff]
  exact fun k => by have := h.1.mpr k;rw [e] at this;contradiction

def view (r : Run) (vs : List Visit) : Operation :=
  if r=.dark then
    match vs with
    | [] => .idle
    | u::_ => if u.now then .early else .late
  else if (r.atSlot 0).central then
    if (r.atSlot 3).live then .follows else .leaves
  else if (r.atSlot 3).live then .joins else .arrives

theorem viewFits {r : Run} {vs : List Visit} (m : Models a w s r)
    (e : ∀ u∈vs,u.block=s ∧ u.holds a w) : (view r vs).fits a w s := by
  have start : live a w s=(r.atSlot 0).central := congrArg Reentry.Event.central (m.2 0 (by decide))
  have fin : live a w (s+4)=(r.atSlot 3).live := by rw [←m.2 3 (by decide),carry];rfl
  unfold Operation.fits
  rw [start,fin]
  unfold view
  split
  · subst r
    cases vs with
    | nil => simp [Run.atSlot,Reentry.Event.central,Reentry.Event.live,Operation.starts,Operation.finishes,Operation.fresh]
    | cons u us =>
      obtain ⟨l,b⟩ := e u List.mem_cons_self
      have no : ¬near a w (s+4) := l ▸ absentVisit b
      simp only;split
      · rename_i n
        exact ⟨rfl,rfl,fun _ => Or.inr ⟨u,l,n,b⟩,fun _ t => False.elim (no t)⟩
      exact ⟨rfl,rfl,by simp [Operation.fresh],fun _ t => False.elim (no t)⟩
  rename_i nz
  have occupied (h : (r.atSlot 0).central=false) : near a w s := by
    have req : r.toll=1 := by
      cases r <;> simp [Run.atSlot,Run.toll,Reentry.Event.central] at h nz ⊢
      split_ifs at h <;> simp at h <;> omega
    have j := Run.span m.1 nz
    exact Or.inl ⟨s+r.first,by omega,by omega,(Reentry.contact m req).1⟩
  have gone (h : (r.atSlot 3).live=false) := absentRun m nz (by rw [h];decide)
  cases h : (r.atSlot 0).central <;> cases k : (r.atSlot 3).live <;>
    simp [Operation.starts,Operation.finishes,Operation.fresh] <;> first | exact occupied h | exact gone k |
      exact ⟨occupied h,gone k⟩

#print axioms viewFits
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

