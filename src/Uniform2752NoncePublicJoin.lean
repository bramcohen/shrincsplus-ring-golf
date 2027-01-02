import Uniform2752NoncePublicWalk
import SignLogA5DescriptorMoves2752

/-! NonceTrackedBoundary2752. -/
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

open Alias29.U2752.LogHeap.Logical (Stored TwinSpec)
open HT3.Matched (old equal)
open Stores.Owner.Heap (slot_eq)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {L : Finset (Slot h)}
  {j n i m : ℕ} {a : BitVec 256} {p q : Option ℕ}

open Stores.Owner.Heap (Active width)
open TopSeek (word loc)

open Uniform2752.Digest (Place)
open OwnerMatched (request)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (Ordered)

variable {b d : MachineState} {k r : ℕ}

theorem Sound.publicMatch (ok : Sound A c L s t) (oracle : Hash) (pos : Place) {g : Hash}
    (answers : JoinAnswers oracle g pos)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (limit : limitAt t j = limitAt s j)
    (desc : TopSeek.word t (framePtr (j/2)) 12 = TopSeek.word s (framePtr (j/2)) 12)
    (header : t.getMem (framePtr j+32) = s.getMem (framePtr j+32))
    (tag : (s.getMem (framePtr j+32)).toNat % 4096 = 1536)
    (tree : t.getMem 0x2008 = s.getMem 0x2008)
    (place : (s.getMem 0x2008).toNat = Packets.pos pos)
    (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, PublicWalk oracle g pos s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 := by
  have lo : 1 < j := Nat.lt_of_lt_of_le (by decide : 1 < 4) deep
  have posRow := Nat.le_of_lt lo
  have upper := publicRowUpper hi
  have other : endAt t j < limitAt t j := by
    rw [limit,ok.book.frames.finish posRow upper]
    exact room
  have op := ok.book.operands l.hit z.hit lo hi draw
  have eq := op.request ok.book lo hi l.hit.ptr z.hit.ptr header tree
  obtain ⟨m,left,right⟩ := ok.book.tables lo hi l.hit.ptr z.hit.ptr room limit desc
  obtain ⟨u,p,i,path,physicalTrace,bound,one,first,x⟩ := l.run oracle deep hi room left draw
  obtain ⟨v,q,o,path',trace,le,two,second,y⟩ := z.run g deep hi other right draw
  have tag' : (TopHash.header s).toNat % 4096 = 1536 := by rw [TopHash.header,l.hit.ptr,tag]
  rw [eq,answers tag' place] at two second
  have twins := ok.book.twins l.hit.ptr z.hit.ptr posRow upper first second
  subst q
  have allowed : ownerChecked (.leaf pos) (request t) := by
    rw [eq]
    exact joinChecked tag' place
  refine ⟨u,v,⟨one.stable,two.stable,⟨i,⟨path,[request s],physicalTrace,by
      intro q hq
      rw [List.mem_singleton] at hq
      rw [hq,← eq]
      exact allowed⟩,bound⟩,o,fun {_} _ => GoodAt.singleton
        (q := request t) ⟨path',trace,?_⟩ (by rw [eq]; exact Ordered.publicJoin tag' place),le⟩,
    ok.stored op one two first second l.space z.space,x,y,⟨m,p,left,one⟩,veto one.out two.out same⟩
  intro query mem
  rw [List.mem_singleton] at mem
  rw [mem]
  exact allowed.1

#print axioms Sound.publicMatch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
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

open Stores.Owner.Heap (menu_update baseAt)
open Stores.OwnerOffer.Callback (Resume)
open Reload (answered reload callbackHeap)
variable {A c : ℕ → ℕ} {L M : Finset (Slot h)} {b d : MachineState} {r : ℕ}

theorem Descriptors.publicMatch (f : Descriptors h p s t) (ok : Sound A c L s t) (oracle : Hash)
    {g : Hash} (answers : JoinAnswers oracle g p)
    (l : MatchedRow h A c b s j n k r) (z : MatchedRow h A c d t j n k r)
    (deep : 4 ≤ j) (hi : j < h.count) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26) :
    ∃ u v, PublicWalk oracle g p s t u v (7*c j+55) ∧ Sound A (bump c j 1) L u v ∧
      Returned h A c s u j n (k+r+1) ∧ Returned h A c t v j n (k+r+1) ∧
      (∃ m flag, HT3.Matched.Table s (c j) m ∧
        WriteAt h A c j s u (oracle (OwnerMatched.request s)) m flag) ∧ v.getReg .x26 = u.getReg .x26 ∧ Descriptors h p u v := by
  have pos : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 4) deep
  have low : 1 ≤ j/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (Nat.le_trans (by decide : 1*2 ≤ 4) deep)
  have high := Nat.lt_of_le_of_lt (Nat.div_le_self j 2) hi
  have header := f.left.headers j pos hi
  have tag : (s.getMem (framePtr j+32)).toNat % 4096 = 1536 := by
    rw [header]
    exact Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.residue (Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.plan h) hi pos
  obtain ⟨u,v,walk,book,one,two,write,veto⟩ :=
    ok.publicMatch oracle p answers l z deep hi draw room (f.limits j pos (publicRowUpper hi))
      (f.divisors (j/2) low high)
      ((f.right.headers j pos hi).trans header.symm) tag
      (BitVec.eq_of_toNat_eq (f.right.tree.trans f.left.tree.symm)) f.left.tree same
  exact ⟨u,v,walk,book,one,two,write,veto,f.move (Transfer.update h one.update walk.left one.tree)
    (Transfer.update h two.update walk.right two.tree)⟩

#print axioms Descriptors.publicMatch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
