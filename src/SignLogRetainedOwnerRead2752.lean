import SignLogRetainedStamp2752

/-! See SignLogRetainedOwnerRead2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open Stores.Owner.Heap (Drawn baseAt)
open OwnerMatched (request)
variable {p : Place} {oracle : Hash} {v a z : MachineState} {m n r : ℕ}
open Stores.Owner.LogRows (rows)
open HT3.Matched (Table Record)
variable {ptr : Word}

def rowKey (h : Height) (i : ℕ) : ℕ :=
  (((Stores.atByte (Stores.Owner.Heap.rowModulus (Stores.Owner.moduli h) 1 i)).truncate 32).zeroExtend 64).toNat

theorem MatchedRow.modKey (row : MatchedRow h A c a s j n k r)
    (f : Fixed h p s) (lo : 1 < j) (hi : j < h.count) (table : Table s (c j) m) :
    m = rowKey h (j/2) := by
  have eq := table.modEq
  rw [TopHash.modulus,row.layout.parent lo hi row.hit.ptr] at eq
  change TopSeek.word s (framePtr (j/2)) 12 = Uniform2752.JoinLabel.divisor m at eq
  rw [f.installed _ (by omega) (by omega)] at eq
  have bound := table.fit.2.1
  exact (show m = (Uniform2752.JoinLabel.divisor m).toNat by
    rw [Uniform2752.JoinLabel.divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]).trans
    (congrArg BitVec.toNat eq.symm)

theorem MatchedRow.stamps (row : MatchedRow h A c a s j n k r)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n) :
    stamp s (s.getReg .x17) = stamp s (s.getReg .x18) := by
  have := Stores.Owner.Heap.width h
  have eq (x : Word) (min : 0x104000 ≤ x.toNat) (max : x.toNat+32 ≤ 0x800000) :
      TopSeek.label s x = TopSeek.label (Deep.linked h a) x := by
    have add : (24 : Word).toNat = 24 := rfl
    have bound : 0x103000 ≤ (x+24).toNat := by rw [BitVec.toNat_add_of_lt (by omega)]; omega
    rw [TopSeek.label,TopSeek.label,TopSeek.word,TopSeek.word,
      show alignToDword (24#64) = 24#64 by rfl,
      row.hit.outside (by omega) _ (.inr bound)]
  obtain ⟨_,_,l,g⟩ := row.layout.operands row.hit lo hi draw
  obtain ⟨l₁,l₂⟩ := l.addressBound row.layout (by omega) (by omega)
  obtain ⟨r₁,r₂⟩ := g.addressBound row.layout (by omega) (by omega)
  rw [stamp,stamp,eq _ l₁ l₂,eq _ r₁ r₂,row.hit.lo,row.hit.hi,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.left,Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.right]
  have same := row.hit.same
  unfold Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.equal at same
  split <;> first | exact congrArg BitVec.toNat same | exact congrArg BitVec.toNat same.symm

def ownerHeader (h : Height) (j : ℕ) := Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.JoinHeaders.header (rows h) 1 j

def childValues (t : MachineState) (ptr : Word) :=
  (packCell t (Lower.children t ptr).1,packCell t (Lower.children t ptr).2)

structure InnerRead (oracle : Hash) (p : Place) (h : Height) (t : MachineState)
    (j : ℕ) (ptr : Word) : Prop where
  matched : stamp t (Lower.children t ptr).1 = stamp t (Lower.children t ptr).2
  merge : PairWriteAt oracle (ownerHeader h j) (w (Packets.pos p))
    (childValues t ptr) (packCell t ptr)
  stored : StoredTag (packCell t ptr) (rowKey h (j/2)) (stamp t ptr)

#print axioms MatchedRow.modKey
#print axioms MatchedRow.stamps
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
