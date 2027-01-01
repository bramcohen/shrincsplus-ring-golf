import SignLogOwnerFirstPass2752
import SignLogOwnerEnter2752
import SignLogOwnerResolve2752
import SignLogOwnerBody2752
import StepsVerificationPaths

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree count query Pair regs)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Veto Done Resume status)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

structure Ready (l : Tree) (s : MachineState) : Prop where
  pc : s.pc = l.base
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = l.link
  sp : s.getReg .x2 = 0x18d0
  more : count s ≠ 0
  pair : Pair (regs s)
  table : Signer.OfferZero.Table s

variable {ι : Type} {c : Fin (newCT 0)} {f : ι → Ans} {x : ι} {xs : List ι}
    {s : MachineState} {h : Hash} {l : Tree} {I : MachineState → ℕ → List ι → Prop}

theorem Ready.body (ready : Ready l s) (h : Hash) :
    ∃ v i, Prefix image h ownerStop s v i ∧ i ≤ 12240 ∧
      Signer.Scan.Stores.OwnerOffer.Callback.Returned l s v (h (query s)) := by
  obtain ⟨u,first,out⟩ := enter h ready.pc ready.ctrl ready.sp ready.more ready.pair
  obtain ⟨v,d,k,run,r,le,_⟩ :=
    Signer.Scan.Stores.OwnerOffer.Callback.Capped.after_hash out ready.sp ready.table
  have bound := run.le_cycles
  have body := SignerLog.Scan.TargetStages.Issue.OwnerExit.stopped h run
    (by rw [r.pc]; cases l <;> decide)
  exact ⟨v,_,first.trans body,by omega,r⟩

theorem Ready.ordinary (ready : Ready l s)
    (choices : status s (h (query s)) = 0 ∨ status s (h (query s)) = 1) :
    ∃ t j, Prefix image h ownerStop s t j ∧ j ≤ 12265 ∧ Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)) := by
  obtain ⟨v,i,path,bound,r⟩ := ready.body h
  obtain ⟨t,j,last,cost,done⟩ := ordinary_return r ready.link ready.pair choices
  exact ⟨t,_,path.trans (stopped_return h last done),by omega,done⟩

theorem Ready.execute (ready : Ready l s) (carry : (s.getMem 0x18f0).toNat = c.val)
    (small : pad s < 14) (answer : h (query s) = f x) (win : Wins c f (x::xs) s) :
    ∃ t j, Prefix image h ownerStop s t j ∧ j ≤ 12265 ∧ Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)) := by
  have choices : status s (h (query s)) = 0 ∨ status s (h (query s)) = 1 := by
    rw [answer]
    rcases Gate.owner (f := f) (x := x) (xs := xs) c carry small win with yes|⟨no,_⟩
    · exact .inr yes
    · exact .inl no
  exact ready.ordinary choices

def Traversal (h : Hash) (l : Tree) (c : Fin (newCT 0)) (f : ι → Ans)
    (I : MachineState → ℕ → List ι → Prop) : Prop :=
  ∀ s b x xs, I s b (x::xs) → pad s < 14 → Wins c f (x::xs) s →
    ∃ u i left, Prefix image h ownerStop s u i ∧ i + left ≤ b ∧
    pad u = pad s ∧ slots u = slots s ∧ Ready l u ∧
    (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧
    (status u (h (query u)) = 1 → ¬ Veto u) ∧
    ∀ t, Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l u t (h (query u)) →
      (t.getReg .x10 = 1 → Typed t) ∧ (Resume l u t → I t left xs)

theorem Traversal.ordered (walk : Traversal h l c f I) : Ordered h l c f I := by
  intro s b x xs init small win
  obtain ⟨u,i,left,pre,work,eq,credit,ready,carry,answer,safe,post⟩ :=
    walk s b x xs init small win
  have ok : Wins c f (x::xs) u := by unfold Wins; rw [eq]; exact win
  obtain ⟨t,j,path,cost,done⟩ := ready.execute carry (eq.trans_lt small) answer ok
  exact ⟨u,t,i,j,left,pre,work,eq,credit,carry,answer,safe,path,cost,done,post t done⟩

#print axioms Ready.body
#print axioms Ready.ordinary
#print axioms Ready.execute
#print axioms Traversal.ordered
end Alias29.U2752.LogCap.OwnerPass
