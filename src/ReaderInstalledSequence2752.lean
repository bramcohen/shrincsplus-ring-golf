import ReaderInstalledWin2752
import R9aOrders2752

/-! See ReaderInstalledProducer2752 §45. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree query)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
  (Done Resume status drawn refusals decoded)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {ι : Type}

structure OwnerEvent (h : Hash) (l : Tree) (c : Fin (newCT 0)) (f : ι → Ans)
    (s u t : MachineState) (x : ι) (i : ℕ) : Prop where
  pre : Prefix image h ownerStop s u i
  same : pad u = pad s
  credit : slots u = slots s
  more : 0 < slots u
  carry : (u.getMem 0x18f0).toNat = c.val
  answer : h (query u) = f x
  path : ∃ j, Prefix image h ownerStop u t j ∧ j ≤ 12265
  done : Done l u t (h (query u))

inductive OwnerSequence (h : Hash) (l : Tree) (c : Fin (newCT 0)) (f : ι → Ans) :
    MachineState → ℕ → List ι → Prop
  | hit {s u t x i} : OwnerEvent h l c f s u t x i →
      t.getReg .x10 = 1 → Typed t → OwnerSequence h l c f s i [x]
  | next {s u t x i b xs} : OwnerEvent h l c f s u t x i →
      Resume l u t → OwnerSequence h l c f t b xs → OwnerSequence h l c f s (i+b) (x::xs)

variable {h : Hash} {l : Tree} {c : Fin (newCT 0)} {f : ι → Ans}
    {s u t : MachineState} {i b : ℕ} {x : ι} {xs : List ι}

theorem OwnerEvent.zero (ev : OwnerEvent h l c f s u t x i) (go : Resume l u t) :
    status u (h (query u)) = 0 := by
  have reg := go.src
  cases ev.done.exit with
  | stop _ back => exact absurd (reg.symm.trans back.2) (by decide)
  | last no _ _ => exact no
  | resume no _ _ => exact no
  | veto _ _ back => exact absurd (reg.symm.trans back.2) (by decide)
  | select _ _ back _ => exact absurd (reg.symm.trans back.2) (by decide)

theorem OwnerEvent.room (ev : OwnerEvent h l c f s u t x i) (go : Resume l u t)
    (small : pad s < 14) : pad t < 14 := by
  have zero := ev.zero go
  rw [pad,ev.done.pad,refusals]
  split
  next test =>
    by_contra bad
    rw [status,if_pos test.1,if_neg test.2,if_neg bad] at zero
    exact absurd zero (by decide)
  next => exact ev.same.trans_lt small

theorem OwnerSequence.ordered : Ordered h l c f (OwnerSequence h l c f) := by
  intro s b x xs seq _ _
  cases seq with
  | hit ev selected typed =>
    obtain ⟨j,path,bound⟩ := ev.path
    exact ⟨_,_,_,j,0,ev.pre,by omega,ev.same,ev.credit,ev.carry,ev.answer,
      fun _ => (ev.done.selected_iff.mp selected).2,path,bound,ev.done,fun _ => typed,
      fun go => absurd (go.src.symm.trans selected) (by decide)⟩
  | next ev go tail =>
    obtain ⟨j,path,bound⟩ := ev.path
    exact ⟨_,_,_,j,_,ev.pre,le_rfl,ev.same,ev.credit,ev.carry,ev.answer,
      fun yes => absurd ((ev.zero go).symm.trans yes) (by decide),path,bound,ev.done,
      fun yes => absurd (go.src.symm.trans yes) (by decide),fun _ => tail⟩

theorem OwnerSequence.fits (seq : OwnerSequence h l c f s b xs) :
    xs.length ≤ slots s := by
  induction seq with
  | hit ev _ _ => rw [← ev.credit]; exact ev.more
  | @next s u t x i b xs ev _ _ ih =>
    have one : [x].length ≤ slots u := ev.more
    rw [List.length_cons,← ev.credit,← debit ev.done one]
    exact Nat.add_le_add_right ih 1

theorem OwnerSequence.wins (seq : OwnerSequence h l c f s b xs)
    (small : pad s < 14) : Wins c f xs s := by
  induction seq with
  | @hit s u t x i ev selected _ =>
    have yes := (ev.done.selected_iff.mp selected).1
    rw [ev.answer] at yes
    rw [Wins,← ev.same]
    exact winOfStatus (x := x) (xs := []) (f := f) c ev.carry (ev.same.trans_lt small) (.inl yes)
  | @next s u t x i b xs ev go _ ih =>
    have rest := ih (ev.room go small)
    have zero := ev.zero go
    rw [ev.answer] at zero
    rw [Wins,pad,ev.done.pad,ev.answer] at rest
    rw [Wins,← ev.same]
    exact winOfStatus (x := x) (xs := xs) (f := f) c ev.carry (ev.same.trans_lt small)
      (.inr ⟨zero,rest⟩)

#print axioms OwnerEvent.zero
#print axioms OwnerEvent.room
#print axioms OwnerSequence.ordered
#print axioms OwnerSequence.fits
#print axioms OwnerSequence.wins
end Alias29.U2752.LogCap.OwnerPass

namespace Alias29.U2752.SignerLog.Reader.Replay
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders (Index)
open Scan.TargetStages (S launch ownerStart)
open Scan.TargetStages.Issue (Prefix ownerStop)
open InstalledRows (response mask)
open Signer.Scan.Stores.OwnerOffer (Tree)
open LogCap.OwnerPass (OwnerSequence pad slots first_pass_room)

theorem winningOfSequence {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
    {sa : Salt} {a : BitVec 256} {c : Fin (newCT 0)} {xs : List Index}
    {s : MachineState} {l : Tree} {n b : ℕ}
    (start : Prefix image (mask p h) ownerStop
      (ownerStart (evalWithAnswerFn h (launch sk m)) sa a p ((S sk m sa a).r1 h p).2.2) s n)
    (zero : pad s = 0) (cap : slots s ≤ 1150000) (work : n+b ≤ 700000000)
    (seq : OwnerSequence (mask p h) l c (response p (mask p h)) s b xs) :
    WinningOrder sk m h p sa a := by
  refine ⟨c,xs,⟨l,_,s,n,b,OwnerSequence.ordered,seq,start,zero,seq.fits,
    first_pass_room work (seq.fits.trans cap)⟩,?_⟩
  have win := seq.wins (by rw [zero]; decide)
  rw [LogCap.OwnerPass.Wins,zero] at win
  exact win

#print axioms winningOfSequence
end Alias29.U2752.SignerLog.Reader.Replay
