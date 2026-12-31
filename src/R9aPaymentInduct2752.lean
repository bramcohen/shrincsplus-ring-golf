import R9aPaymentSteps2752

/-! Retain the caller and selection through the A5 owner traversal.
See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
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
open TopSeek (loc)

theorem MatchCut.deepReturnReceipt (cut : MatchCut x A c L s t j n k r) (deep : 4 ≤ j)
    (held : Held a b s t) (ih : SmallerReceipts x h a b B) (less : rank A c L s j - 40 < B) :
    Receipts x a b s t (rank A c L s j - 40) := by
  have w := cut.both
  obtain ⟨b₁,b₂,l,z⟩ := cut.rows
  obtain ⟨u,v,walk,ok,left,right,write,twins,desc⟩ :=
    w.ctx.desc.matchPair w.ok x.h l z deep cut.hi cut.draw cut.room w.twins
  have both : Both x A (bump c j 1) L u v := by
    refine ⟨w.origins.deep w.ctx.desc.left l cut.draw write,ok,⟨desc,w.ctx.data.move left.copy right.copy⟩,
      w.dir.deep w.ctx.desc w.space w.other deep left right,headUpdate w.heads left.update,
      left.active,right.active,left.space,right.space,left.control w.ctrl,right.control w.ctrl',
      twins,?_⟩
    rw [walk.left.quiet.number]; exact w.more
  obtain ⟨m,src,prev,last⟩ := cut.spine.pop cut.deep
  have next := both.fresh (by omega : 1 < j/2) (last.supplied src left.update right.update)
    (prev.returnTo src left.update right.update)
    (cut.rest.returnTo src left.update right.update
      (fun hi => deepRest left right ok.book cut.deep hi cut.draw))
    left.pc right.pc (by rw [left.ptr,← src]) (by rw [right.ptr,← src])
  have saved := l.hit.saved (Deep.rowLink h l.row)
  have cost := Reserve.chargeDeep w.ok.book.left ok.book.left deep cut.hi cut.draw
    saved.1 saved.2 left cut.room last.left src L
  have le : rank A (bump c j 1) L u (j/2) + suffix m 0 < B := by omega
  exact (ih le (walk.held held) (.fresh next)).prepend walk cost

#print axioms MatchCut.deepReturnReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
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

theorem MatchCut.indexedReturnReceipt (cut : MatchCut x A c L s t j n k r)
    (child : j = 2 ∨ j = 3) (f : Front x d w target y z a b)
    (launch : Launch x d w)
    (ready : nextReady x d w .ht0 target y) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : SmallerReceipts x h a b B) (less : rank A c L s j - 40 < B) :
    Receipts x a b s t (rank A c L s j - 40) := by
  have old := cut.both
  have floor := Reserve.floor A c L s j
  obtain ⟨b₁,b₂,left,right⟩ := cut.rows
  let R := rank A c L s j - 40 - 2613 + 40*slots s
  have budget : rank A c L s j - 40 + 40*slots s = R+2613 := by unfold R; omega
  unfold Receipts
  rw [budget]
  apply old.ctx.indexedReceipt eq old.ok old.heads old.dir left right child cut.draw cut.room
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
  have path := pair.bucketReceipt f launch ready init eq room keep src sup rest born one two more (by
    intro i o held' ok ctx tables origins exit update
    have rankEq := Reserve.rankSame update A (bump c j 1) L 1
    have smaller : rank A (bump c j 1) L i 1 < B := by omega
    have next := ih smaller held' (.seek (exit.seek ok ctx tables origins))
    rw [rankEq] at next
    exact next)
  exact path.weaken (by unfold R; omega) (by unfold R; omega)

#print axioms MatchCut.indexedReturnReceipt


theorem keepMatch (f : Front x d w target y z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 target y)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) (ih : SmallerReceipts x h a b B) :
    KeepMatch x h a b B := by
  intro A c L s t j n k r held cut less
  by_cases deep : 4 ≤ j
  · exact cut.deepReturnReceipt deep held ih less
  have := cut.deep
  exact cut.indexedReturnReceipt (by omega) f launch ready init eq held ih less

#print axioms keepMatch

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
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

theorem Seeking.tipReceipt (a' : Seeking x A c L s t j)
    (leaf : h.count ≤ j) (room : endAt s j < limitAt s j)
    (f : Front x d w target y z a b) (held : Held a b s t)
    (ih : SmallerReceipts x h a b (rank A c L s j)) : Receipts x a b s t (rank A c L s j) := by
  have old := a'.both
  have free := old.room a'.lo a'.hi room
  obtain ⟨i,run,pc,ptr,one⟩ := tipTest old.left a'.pc a'.ptr leaf a'.hi room
  obtain ⟨o,run',pc',ptr',two⟩ := tipTest old.right a'.pc' a'.ptr' leaf a'.hi free
  have enter := staticWalk x run run' one two (by rw [pc]; cases h <;> decide) (pc'.trans pc.symm)
  have here := enter.held held
  have now := old.same one two
  have left : AtTip h c i j :=
    ⟨now.left,now.space,menuParams f.pair.first here.left,pc,ptr,by
      simpa only [(sameFrames one two c j).finish,(sameFrames one two c j).limit] using room⟩
  have right : AtTip h c o j :=
    ⟨now.right,now.other,menuParams f.pair.second here.right,pc',ptr',now.room a'.lo a'.hi left.room⟩
  obtain ⟨u,v,len,M,walk,cut,cost⟩ := tipReturn f here now leaf a'.hi left right
    (a'.spine.move (fun i _ _ _ => sameFrames one two c i))
    (a'.rest.move (fun i _ _ _ => sameFrames one two c i))
  rw [Reserve.rankSame (sameUpdate one)] at cost
  have next := ih (by omega : M < rank A c L s j) (walk.held here) cut
  exact (next.prepend (B := M+len) walk le_rfl).prepend enter (by omega)

#print axioms Seeking.tipReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {d w y z : MachineState} {target : ℕ}

theorem Seeking.runReceipt (atNode : Seeking x A c L s t j) (f : Front x d w target y z a b)
    (launch : Launch x d w)
    (ready : nextReady x d w .ht0 target y) (init : nextBank .ht0 x.v) (eq : h = height x.p)
    (held : Held a b s t) (ih : SmallerReceipts x h a b (rank A c L s j)) :
    Receipts x a b s t (rank A c L s j) := by
  have lo := atNode.lo
  have size : 3 < h.count := by cases h <;> decide
  by_cases room : j = 1 ∨ endAt s j < limitAt s j
  · by_cases inner : j < h.count
    · cases atNode.rest j lo inner (by omega) with
      | idle l r => exact atNode.descendReceipt inner room l r ih held
      | paused deep draw seen l r =>
        exact atNode.pausedReceipt inner room deep draw seen l r held ih (keepMatch f launch ready init eq ih)
    · exact atNode.tipReceipt (by omega) (by omega) f held ih
  · exact atNode.fullReceipt eq (by omega) (by omega)

#print axioms Seeking.runReceipt


theorem receiptProgress (f : Front x d w target y z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 target y)
    (init : nextBank .ht0 x.v) (eq : h = height x.p) : ReceiptProgress x h a b := by
  intro s t B ih held atCut
  cases atCut with
  | seek node => exact node.runReceipt f launch ready init eq held ih
  | fresh row => exact row.runReceipt held ih (keepMatch f launch ready init eq ih)

#print axioms receiptProgress


theorem pairedReceipts (f : Front x d w target y z a b) (rows : OrdinaryRows x a)
    (launch : Launch x d w)
    (ready : nextReady x d w .ht0 target y)
    (init : nextBank .ht0 x.v) :
    receiptBudget x.h x.p (AtPair x a b) a b 666311421 (CYCLE_LIMIT - 33688580) :=
  initialReceipts f rows (receiptProgress f launch ready init rfl)

#print axioms pairedReceipts

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
