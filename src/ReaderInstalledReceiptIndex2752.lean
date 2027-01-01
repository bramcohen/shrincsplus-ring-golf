import ReaderInstalledReceiptBuckets2752

/-! Specialize R9aPayment to the logged first seek. See ReaderInstalledProducer2752 §§41, 51. -/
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
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

theorem linkedReceiptBucketContext {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j →
      orderBudget x.h x.p x.caller (LinkedSelection x) i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply linkedReceiptBucketReads f launch logged ready init eq room held st live
  intro s t u v i j path now scan moved keep sound
  exact empty path now scan moved keep sound ((ctx.reach path).empty now scan moved)

#print axioms linkedReceiptBucketContext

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
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

theorem linkedReceiptBucketDirectory {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r) (dir : Directory A c l r)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j → Directory A c i j →
      orderBudget x.h x.p x.caller (LinkedSelection x) i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply linkedReceiptBucketContext f launch logged ready init eq room held st live ctx
  intro s t u v i j path now scan moved keep sound next
  exact empty path now scan moved keep sound next
    ((dir.reach live path).empty (live.reach path).book.left now scan moved)

#print axioms linkedReceiptBucketDirectory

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
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

theorem linkedReceiptBucketExit {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (origins : Origins x h A c L l) (ctx : Context h x.p l r) (dir : Directory A c l r)
    (rest : Resting h A c l r 1) (carry : RootCarry h l r n)
    (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (empty : ∀ {i j}, Held a b i j → Sound A c L i j → Context h x.p i j →
      Directory A c i j → Origins x h A c L i → RootExit x h A c i j → Update l i 1 0 →
      orderBudget x.h x.p x.caller (LinkedSelection x) i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply linkedReceiptBucketDirectory f launch logged ready init eq room held st live ctx dir
  intro s t u v i j path now scan moved keep sound next tables
  exact empty keep sound next tables
    ((origins.reach live path).advance (live.reach path).book.left now scan moved)
    ((carry.reach path).exit eq small draw now scan moved (rest.reach path)) (rootEnd path now scan moved)

#print axioms linkedReceiptBucketExit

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
open Alias29.U2752.LogCap.OwnerPass (credit)
open Alias29.U2752.LogHeads.Append (Accept loaded Outcome clobber)
open Stores.Owner.LogRows (appending)
open Stores.Owner.Heap (Active headPtr)
open OwnerMatched (request)
variable {A c : ℕ → ℕ} {a : BitVec 256} {b d e g : MachineState}
  {q : Word} {xs : List Word} {L : Finset (Slot h)} {r : ℕ} {x : Paid}

theorem Context.linkedIndexedReceipt {B : ℕ} (ctx : Context h x.p s t) (eq : h = height x.p)
    (ok : Sound A c L s t) (heads : HeadRoom s) (dir : Directory A c s t)
    (l : MatchedRow h A c b s j n k r) (m : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26)
    (one : Control x s) (two : Control x t) (keep : Held e g s t) (enough : 4 ≤ B)
    (next : ∀ {u v}, Held e g u v → Control x u → Control x v →
      Stores.OwnerOffer.count u = Stores.OwnerOffer.count s →
      (∃ stage q val, Pending h A c j s stage (x.h (request s)) ∧
        Terminal h A c stage j q ∧ Linked h stage u j q val) →
      IndexedPair h A c L x.p s t u v j n (k+r+1) →
      orderBudget x.h x.p x.caller (LinkedSelection x) u v (B+credit u) (B+credit v)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) s t (B+2613+credit s) (B+2613+credit t) := by
  obtain ⟨i,o,enter,st⟩ := ctx.childPair ok x.h l m child draw room same
  have tables := dir.pending ctx.desc st l.space m.space
  obtain ⟨items,ends,table,live,keys⟩ := tables j child
  have head := headUpdate heads st.left.unchanged
  obtain ⟨u,v,walk,lu,rv,out,yes,no⟩ := headWrite x.h x.p head st.sound.book.frames child
    st.first st.second st.low st.high (st.context.desc.head child) st.left.roomAfter table
    (fun i y hy => (live i y hy).index st.sound.book.left child)
  suffices tail : orderBudget x.h x.p x.caller (LinkedSelection x) u v (B+3+credit u) (B+3+credit v) from
    by rw [show B+2613 = B+3+2568+42 by omega]; exact enter.prependOrder (walk.prependOrder tail)
  by_cases accept : Accept i (items (childTag (x.h (request s)))) 256
  · obtain ⟨pc,changed⟩ := yes accept
    obtain ⟨save,⟨q',val,term,link⟩,pair⟩ := st.accepted x.h l m draw head tables table live keys lu rv out accept pc changed
    exact save.prependOrder (next (save.held (walk.held (enter.held keep)))
      (pair.left.control one) (pair.right.control two)
      (save.left.quiet.number.trans (walk.left.quiet.number.trans enter.left.quiet.number))
      ⟨_,q',val,st.left,term,link⟩ pair)
  · have size : 3 < h.count := by cases h <;> decide
    have pc := (no accept).1
    exact heapOrderZero x.h x.p (st.left.miss eq one (l.active (by omega)) lu out.left pc)
      (st.right.miss eq two (m.active (by omega)) rv out.right (out.pc.trans pc))
      (by omega) (by omega)

#print axioms Context.linkedIndexedReceipt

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
open Stores.Owner.Lazy (source peer drawn)
open Stores.Owner.LogRows (Tagged rootTag common_tag scan_at)
open Stores.Owner.Heap (headPtr)
open TopSeek (field)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {q : Word}
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {x : Paid} {b d : MachineState} {m : ℕ}

theorem IndexedPair.linkedBucketReceipt {a b' e w y z : MachineState} {target B : ℕ}
    (pair : IndexedPair h A c L x.p b d s t j m k)
    (f : Front x e w target y z a b') (launch : Launch x e w)
    (logged : ForwardStored x.h x.p x.entry z a)
    (ready : nextReady x e w .ht0 target y) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b' s t)
    (src : j = source 1 n) (sup : Supplied h (bump c j 1) s t 1 n)
    (rest : Resting h A (bump c j 1) s t 1)
    (origins : Origins x h A (bump c j 1) L s)
    (left : Control x s) (right : Control x t) (more : Stores.OwnerOffer.count s ≠ 0)
    (empty : ∀ {i o}, Held a b' i o → Sound A (bump c j 1) L i o → Context h x.p i o →
      Directory A (bump c j 1) i o → Origins x h A (bump c j 1) L i →
      RootExit x h A (bump c j 1) i o → Update s i 1 0 →
      orderBudget x.h x.p x.caller (LinkedSelection x) i o (B+40*slots i+credit i) (B+40*slots i+credit o)) :
    orderBudget x.h x.p x.caller (LinkedSelection x) s t (B+33+40*slots s+credit s) (B+33+40*slots s+credit t) := by
  have l := pair.left.root src sup.draw sup.step sup.zero left
  have r := pair.right.root src sup.draw sup.other sup.zero' right
  obtain ⟨u,v,walk,enter,off,cut⟩ := rootPair eq sup.draw l r pair.sound pair.context pair.heads
    pair.directory rest pair.twins more
  obtain ⟨xs,q,st,live⟩ := cut.start
  have path := linkedReceiptBucketExit f launch logged ready init eq room (walk.held held) st live
    (origins.same pair.sound.book.left (unchangedOff off) (copyOff off)) cut.context cut.dir cut.rest
    cut.carry l.ready.row.small sup.draw (by
      intro i o keep ok ctx dir born exit leave
      exact empty keep ok ctx dir born exit (rootTrans enter leave))
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  exact (walk.prependOrder path).weaken (by omega) (by omega)

#print axioms IndexedPair.linkedBucketReceipt

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
