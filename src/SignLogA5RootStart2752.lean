import SignLogA5RootPair2752

/-! See SignLogA5RootStart2752.md. -/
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

open Stores.Owner.Lazy (source peer drawn)
open Stores.Owner.LogRows (Tagged rootTag common_tag scan_at)
open Stores.Owner.Heap (headPtr)
open TopSeek (field)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {q : Word}

open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {x : Paid} {b d : MachineState} {m : ℕ}

theorem IndexedRow.root (a : IndexedRow h A c b s j m k)
    (src : j = source 1 n) (d : Drawn (bump c j 1) 1 n)
    (step : (word s (framePtr 1) 24).toNat = n) (zero : word s (framePtr 1) 28 = 0)
    (ctrl : Control x s) : RootInput x h A s n := by
  subst j
  have size : 3 < h.count := by cases h <;> decide
  have count := d.fromCount
  rw [bump,if_pos rfl] at count
  have old : c (source 1 n) = n/2 := by omega
  refine ⟨readyAfter a.active le_rfl (by omega) step d a.pc a.ptr,
    ctrl,a.active.base,a.active.ports,a.space,?_,zero⟩
  rw [supplier,← old]
  exact a.tag

theorem IndexedPair.bucket {a b' e w y z : MachineState} {target B : ℕ}
    (pair : IndexedPair h A c L x.p b d s t j m k)
    (f : Front x e w target y z a b') (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b' s t)
    (src : j = source 1 n) (sup : Supplied h (bump c j 1) s t 1 n)
    (rest : Resting h A (bump c j 1) s t 1)
    (origins : Origins x h A (bump c j 1) L s)
    (left : Control x s) (right : Control x t) (more : Stores.OwnerOffer.count s ≠ 0)
    (empty : ∀ {i o}, Held a b' i o → Sound A (bump c j 1) L i o → Context h x.p i o →
      Directory A (bump c j 1) i o → Origins x h A (bump c j 1) L i →
      RootExit x h A (bump c j 1) i o → Update s i 1 0 →
      pairBudgetFor (SuccessAt x a b') x.h x.p i o (B+40*slots i+credit i) (B+40*slots i+credit o)) :
    pairBudgetFor (SuccessAt x a b') x.h x.p s t (B+33+40*slots s+credit s) (B+33+40*slots s+credit t) := by
  have l := pair.left.root src sup.draw sup.step sup.zero left
  have r := pair.right.root src sup.draw sup.other sup.zero' right
  obtain ⟨u,v,walk,enter,off,cut⟩ := rootPair eq sup.draw l r pair.sound pair.context pair.heads
    pair.directory rest pair.twins more
  obtain ⟨xs,q,st,live⟩ := cut.start
  have path := bucketExit f launch init eq room (walk.held held) st live
    (origins.same pair.sound.book.left (unchangedOff off) (copyOff off)) cut.context cut.dir cut.rest
    cut.carry l.ready.row.small sup.draw (by
      intro i o keep ok ctx dir born exit leave
      exact empty keep ok ctx dir born exit (rootTrans enter leave))
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  exact (walk.prepend path).weaken (by omega) (by omega)

theorem IndexedPair.bucketBlocks {a b' e w y z : MachineState} {target B : ℕ}
    (pair : IndexedPair h A c L x.p b d s t j m k)
    (f : Front x e w target y z a b') (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (held : Held a b' s t)
    (src : j = source 1 n) (sup : Supplied h (bump c j 1) s t 1 n)
    (rest : Resting h A (bump c j 1) s t 1)
    (origins : Origins x h A (bump c j 1) L s)
    (left : Control x s) (right : Control x t) (more : Stores.OwnerOffer.count s ≠ 0)
    (empty : ∀ {i o}, Held a b' i o → Sound A (bump c j 1) L i o → Context h x.p i o →
      Directory A (bump c j 1) i o → Origins x h A (bump c j 1) L i →
      RootExit x h A (bump c j 1) i o → Update s i 1 0 →
      OwnerBlockRun (SuccessAt x a b') x.h x.p i (B+slots i)) :
    OwnerBlockRun (SuccessAt x a b') x.h x.p s (B+slots s) := by
  have l := pair.left.root src sup.draw sup.step sup.zero left
  have r := pair.right.root src sup.draw sup.other sup.zero' right
  obtain ⟨u,v,walk,dry,enter,off,cut⟩ := rootPairDry eq sup.draw l r pair.sound pair.context pair.heads
    pair.directory rest pair.twins more
  obtain ⟨xs,q,st,live⟩ := cut.start
  have path := bucketExitBlocks f launch init eq (walk.held held) st live
    (origins.same pair.sound.book.left (unchangedOff off) (copyOff off)) cut.context cut.dir cut.rest
    cut.carry l.ready.row.small sup.draw (by
      intro i o keep ok ctx dir born exit leave
      exact empty keep ok ctx dir born exit (rootTrans enter leave))
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  rw [same] at path
  exact path.prependDry walk dry

#print axioms IndexedRow.root
#print axioms IndexedPair.bucket
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
