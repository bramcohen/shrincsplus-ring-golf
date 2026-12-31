import SignLogA5RootLane2752

/-! See SignLogA5RootStart2752.md. -/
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

def supplier (A : ℕ → ℕ) (n : ℕ) := w (A (source 1 n)+32*(n/2))

theorem supplierAt (A : ℕ → ℕ) (d : Drawn c 1 n) : At A c (source 1 n) (supplier A n) :=
  ⟨n/2,by rw [d.fromCount]; omega,rfl⟩

theorem drawnSupplier (l : Layout h A c s) (d : Drawn c 1 n) :
    drawn s 1 n = supplier A n := by
  have size : 3 < h.count := by cases h <;> decide
  exact l.address (j := source 1 n) (i := n/2) (by unfold source; omega)
    (by unfold source; omega) (by rw [d.fromCount]; omega)

theorem rootSelect (ok : Sound A c L s t) (dir : Directory A c s t)
    (desc : Descriptors h p s t) (d : Drawn c 1 n)
    (l : Supply h s (peer 1 n) (supplier A n)) (r : Supply h t (peer 1 n) (supplier A n))
    (one : Reload.Lane h s) (two : Reload.Lane h t)
    (number : (field s 24).toNat = n) (step : field t 24 = field s 24) (twins : t.getReg .x26 = s.getReg .x26)
    (more : Stores.OwnerOffer.count s ≠ 0) :
    ∃ xs q, Reload.BucketState h c s t xs q ∧ Evidence A c L s t xs := by
  have size : 3 < h.count := by cases h <;> decide
  have src : source 1 n = 2 ∨ source 1 n = 3 := by unfold source; omega
  have child : peer 1 n = 2 ∨ peer 1 n = 3 := by unfold peer; omega
  have bound : peer 1 n < 128 := by omega
  have atSrc := supplierAt A d
  have used := atSrc.occupied ok.book.left (by omega) (by omega)
  obtain ⟨items,ends,table,live,keys⟩ := dir _ child
  obtain ⟨x,y⟩ := common_tag ok.book.frames.live used l.tag r.tag l.source r.source
  let tag := rootTag (s.getMem (supplier A n))
  have right := table.right tag
  rw [← desc.head child] at right
  refine ⟨items tag,ends tag,⟨ok.book.frames,one,two,
    scan_at bound l.child l.start x (table.left tag),scan_at bound r.child r.start y right,
    ?_,fun z hz => (live tag z hz).occupied ok.book.left (by omega) (by omega),
    r.source.trans l.source.symm,step,twins,more⟩,ok,?_,fun z hz => (live tag z hz).levelZero child,?_,?_⟩
  · rw [l.source]; exact used
  · rw [l.source]; exact atSrc.levelZero src
  · intro z hz
    have atPeer := live tag z hz
    have bit : s.getReg .x14 = 0 ↔ n%2 = 0 := by
      rw [one.bit,← BitVec.toNat_inj,TopSeek.side,BitVec.toNat_and,number,
        show (1 : Word).toNat = 1 from rfl,Nat.and_one_is_mod] <;> rfl
    rw [l.source,RootOrder]
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with even|odd
    · rw [if_pos (bit.mpr even),if_pos (bit.mpr even)]
      rw [source,even] at atSrc
      rw [peer,even] at atPeer
      exact ⟨atSrc,atPeer⟩
    · have ne : s.getReg .x14 ≠ 0 := fun e => by have := bit.mp e; omega
      rw [if_neg ne,if_neg ne]
      rw [source,odd] at atSrc
      rw [peer,odd] at atPeer
      exact ⟨atPeer,atSrc⟩
  · intro z hz
    rw [l.source]
    exact keys tag z hz

#print axioms supplierAt
#print axioms drawnSupplier
#print axioms rootSelect
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
