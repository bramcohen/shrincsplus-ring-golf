import SignLogA5DeepReturn2752

/-! See SignLogA5Induction2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
open Stores.Owner.Lazy (source)
variable {d w y z : MachineState} {target : ℕ}

theorem RootExit.seek (e : RootExit x h A c s t) (ok : Sound A c L s t)
    (ctx : Context h x.p s t) (dir : Directory A c s t)
    (born : Origins x h A c L s) : Seeking x A c L s t 1 := by
  obtain ⟨u,v,l,r⟩ := e.lanes
  have := width h
  exact ⟨⟨born,ok,ctx,dir,e.heads,l.active,r.active,l.space,r.space,l.control,r.control,e.twins,e.more⟩,
    le_rfl,by omega,l.pc,r.pc,l.ptr,r.ptr,.root,e.rest⟩

theorem MatchCut.indexedReturn (cut : MatchCut x A c L s t j n k r)
    (child : j = 2 ∨ j = 3) (f : Front x d w target y z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : Smaller x h a b B) (less : rank A c L s j - 40 < B) :
    Within x a b s t (rank A c L s j - 40) := by
  have old := cut.both
  have floor := Reserve.floor A c L s j
  obtain ⟨b₁,b₂,left,right⟩ := cut.rows
  let R := rank A c L s j - 40 - 2613 + 40*slots s
  have budget : rank A c L s j - 40 + 40*slots s = R+2613 := by unfold R; omega
  unfold Within
  rw [budget]
  apply old.ctx.indexed eq old.ok old.heads old.dir left right child cut.draw cut.room
    old.twins old.ctrl old.ctrl' held (by unfold R; omega)
  intro u v keep one two amount write pair
  obtain ⟨m,src,prev,wait⟩ := cut.spine.pop cut.deep
  have rest := cut.rest.returnTo src pair.left.update pair.right.update (fun _ => pair.rest child cut.draw)
  have sup := wait.supplied src pair.left.update pair.right.update
  rw [show j/2 = 1 by omega] at src rest sup
  have saved := left.hit.saved (Deep.rowLink h left.row)
  have cost := Reserve.chargeIndexed old.ok.book.left pair.sound.book.left child cut.draw
    saved.1 saved.2 pair.left cut.room L
  have room := Reserve.floor A (bump c j 1) L u 1
  have more : Stores.OwnerOffer.count u ≠ 0 := by rw [amount]; exact old.more
  have same : slots u = slots s := congrArg BitVec.toNat amount
  have born := old.origins.indexed old.ctx.desc.left old.ctx.desc.root left cut.draw write
  have path := pair.bucket f launch init eq room keep src sup rest born one two more (by
    intro i o held' ok ctx tables origins exit update
    have rankEq := Reserve.rankSame update A (bump c j 1) L 1
    have smaller : rank A (bump c j 1) L i 1 < B := by omega
    have next := ih smaller held' (.seek (exit.seek ok ctx tables origins))
    rw [rankEq] at next
    exact next)
  exact path.weaken (by unfold R; omega) (by unfold R; omega)

theorem handleMatch (f : Front x d w target y z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) (ih : Smaller x h a b B) :
    HandleMatch x h a b B := by
  intro A c L s t j n k r held cut less
  by_cases deep : 4 ≤ j
  · exact cut.deepReturn deep held ih less
  have := cut.deep
  exact cut.indexedReturn (by omega) f launch init eq held ih less

theorem MatchCut.indexedBlocks (cut : MatchCut x A c L s t j n k r)
    (child : j = 2 ∨ j = 3) (f : Front x d w target y z a b)
    (launch : Launch x d w) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : BlockSmaller x h a b B) (less : rank A c L s j - 40 < B) :
    OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  have old := cut.both
  have pos := Reserve.slotCredit_pos old.left.toInventory (by omega : 1 ≤ j)
    (by omega : j < 2*h.count) cut.room
  obtain ⟨b₁,b₂,left,right⟩ := cut.rows
  let remaining := Reserve.slotCredit h s c - 1 + Cache.blockCredit L
  have price : blockAllowance c L s = remaining + slots s + 1 := by
    unfold blockAllowance remaining
    omega
  rw [price]
  apply old.ctx.indexedBlocks eq old.ok old.heads old.dir left right child cut.draw cut.room
    old.twins old.ctrl old.ctrl' held
  intro u v keep one two amount write pair
  obtain ⟨m,src,prev,wait⟩ := cut.spine.pop cut.deep
  have rest := cut.rest.returnTo src pair.left.update pair.right.update (fun _ => pair.rest child cut.draw)
  have sup := wait.supplied src pair.left.update pair.right.update
  rw [show j/2 = 1 by omega] at src rest sup
  have saved := left.hit.saved (Deep.rowLink h left.row)
  have cost := Reserve.chargeIndexed old.ok.book.left pair.sound.book.left child cut.draw
    saved.1 saved.2 pair.left cut.room L
  have more : Stores.OwnerOffer.count u ≠ 0 := by rw [amount]; exact old.more
  have born := old.origins.indexed old.ctx.desc.left old.ctx.desc.root left cut.draw write
  have spent := Reserve.slotCredit_debit old.left.toInventory (by omega : 1 ≤ j)
    (by omega : j < 2*h.count) cut.room pair.left.update
  refine pair.bucketBlocks f launch init eq keep src sup rest born one two more ?_
  intro i o held' ok ctx tables origins exit update
  have rankEq := Reserve.rankSame update A (bump c j 1) L 1
  have smaller : rank A (bump c j 1) L i 1 < B := by omega
  have next := ih smaller held' (.seek (exit.seek ok ctx tables origins))
  have same := Reserve.slotCredit_same update h (bump c j 1)
  have charge : blockAllowance (bump c j 1) L i = remaining + slots i := by
    unfold blockAllowance remaining
    rw [same]
    omega
  rw [charge] at next
  exact next

theorem handleMatchBlocks (f : Front x d w target y z a b) (launch : Launch x d w)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) (ih : BlockSmaller x h a b B) :
    HandleMatchBlocks x h a b B := by
  intro A c L s t j n k r held cut less
  by_cases deep : 4 ≤ j
  · exact cut.deepBlocks deep held ih less
  have := cut.deep
  exact cut.indexedBlocks (by omega) f launch init eq held ih less

#print axioms RootExit.seek
#print axioms MatchCut.indexedReturn
#print axioms handleMatch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
