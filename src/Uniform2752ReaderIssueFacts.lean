import Uniform2752ReaderIssueLoop
import Uniform2752ReaderCarryLog
import Uniform2752ReaderShortListsLog
import Uniform2752MaskFirstFacts

/-! ReaderIssueBuckets2752 §4. Use R2's pairs, carry and loss unchanged.
The machine supplies an initial cursor and the interpretation of a
reachable return-one state for that invocation. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (data newCT)
open Alias29.SignRetry (exhausted)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
attribute [local irreducible] layoutDeep data

variable {D : Finset Query} {J : Type} [Fintype J] [DecidableEq J]
    {l : ℕ} {sp : DrawSplit J}

def Lists.tape (r : Lists l sp) (v : J → Ans) (h : ¬ r.short (sp.equiv v).1) :
    Replies (data l).offers := fun t => BitVec.ofFin ((sp.equiv v).2 (r.pairs _ h t))

structure Invocation (c : Fin (newCT l)) (t : Replies (data l).offers) where
  State : Type
  loop : Cursor State (unitPolicy l c).step
  start : State
  budget : ℕ
  room : (data l).offers ≤ budget
  init : loop.ready t budget 0 start

namespace Invocation
variable {c : Fin (newCT l)} {t : Replies (data l).offers} (a : Invocation c t)

def Exits := ∃ u, Relation.TransGen a.loop.advance a.start u ∧ a.loop.one u

theorem result (ok : exhausted (unitPolicy l c).step (data l).offers 14 () t = false) :
    a.Exits := by
  have step : ∀ s, a.loop.Returns s →
      ∃ u, Relation.TransGen a.loop.advance s u ∧ a.loop.one u := by
    intro s h
    induction h with
    | last e b => exact ⟨_, .single e, b⟩
    | more e _ ih =>
      obtain ⟨u,hu,b⟩ := ih
      exact ⟨u,hu.head e,b⟩
  exact step _ (a.loop.run a.init a.room rfl ok)
end Invocation

variable (hb : Bank.book ⊆ D) {A : Type} {R : RowLayout D A} {H : Set D}
    (s : Step R H l) (a : A) (x : D → Ans)

/-- Even for a putative completed zero, the tag identifies a single
invocation. The machine interface rules out two incompatible exits
from that start. No cursor is required on disabled rows. -/
structure UpperSupply {sp : DrawSplit (R.J a)} (r : Lists (l+1) sp) where
  carry : r.carry = s.carry hb a x
  start : ∀ t c, s.tag hb a x = some (a,t,c) → ∀ v (h : ¬ r.short (sp.equiv v).1),
    s.zero a t c v → Invocation c (r.tape v h)
  incompatible : ∀ t c e v h z, ¬ (start t c e v h z).Exits

def upperFacts {sp : DrawSplit (R.J a)} (r : Lists (l+1) sp)
    (supply : UpperSupply hb s a x r) : UpperFacts (s.row hb) a x (l+1) where
  sp := sp
  short := r.short
  pairs := r.pairs
  carry := r.carry
  loss := r.bound
  issue := by
    rintro v h ok ⟨t,c,e,z⟩
    change s.tag hb a x = some (a,t,c) at e
    change exhausted (unitPolicy (l+1) r.carry).step _ _ _ (r.tape v h) = false at ok
    rw [supply.carry, s.carry_active hb a x t c e] at ok
    exact supply.incompatible t c e v h z ((supply.start t c e v h z).result ok)

variable (C : Calls D) (p : P)

structure OwnerSupply {sp : DrawSplit ((layoutDeep D).leaf.J p)} (r : Lists 0 sp) where
  carry : r.carry = ownerCarry hb C p x
  start : ∀ v (h : ¬ r.short (sp.equiv v).1), Invocation (ownerCarry hb C p x) (r.tape v h)
  readout : ∀ v h, (start v h).Exits → C.ownerExitOne p (ownerCarry hb C p x) v

def ownerFacts {sp : DrawSplit ((layoutDeep D).leaf.J p)} (r : Lists 0 sp)
    (supply : OwnerSupply hb x C p r) : OwnerFacts (Uo₀ hb C) p x where
  sp := sp
  short := r.short
  pairs := r.pairs
  carry := r.carry
  loss := r.bound
  issue := by
    intro v h ok
    change exhausted (unitPolicy 0 r.carry).step _ _ _ (r.tape v h) = false at ok
    rw [supply.carry] at ok
    rw [nb_install hb C p x v]
    exact ⟨rfl, supply.readout v h ((supply.start v h).result ok)⟩

end
end Uniform2752.Reuse.Mask.LogRows
