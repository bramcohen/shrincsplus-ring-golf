import Uniform2752JoinPhysicalAppend
import Uniform2752JoinIssue

/-! Turn a real internal insertion into one more linked slot. A marker
at offset 24 cannot overwrite either child word at offset 16. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinProducer (Tree)
open JoinSweep (Issued AllSaved Covered Plan)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000


open JoinSweep (start start_align buffer room)
open LowerFrames (capacity)
open TopBatch (w small)
variable {l : Layer} {s t : MachineState} {j : Nat} {x y : Word} {n r : Nat → Nat}


open HT3.Matched (Table)
open TopHash (slot)
variable {i : Nat}

theorem Point.addr (h : Point l n i x) (hi : i < LowerFrames.count l)
    (size : n i ≤ 2 * capacity l i) :
    ∃ k < n i, x.toNat = start l i + 32*k ∧ (x+16).toNat = start l i + 32*k+16 := by
  obtain ⟨k,lt,rfl⟩ := h
  have := room hi
  unfold buffer at this
  have eq := TopBatch.small (by omega : start l i + 32*k ≤ 2^24)
  refine ⟨k,lt,eq,?_⟩
  rw [BitVec.toNat_add_of_lt (by change (w (start l i + 32*k)).toNat + 16 < 2^64;omega),eq]
  rfl

theorem Graph.gap (g : Graph l n s) (lo : 1 < i) (hi : i < LowerFrames.count l)
    (point : Point l n i x) (bound : j < LowerFrames.count l)
    (space : n j < 2 * capacity l j) :
    0xc0000 ≤ (x+16).toNat ∧
      ((x+16).toNat < start l j+32*n j ∨ start l j+32*n j+32 ≤ (x+16).toNat) ∧
      (∀ k < n j, (x+16).toNat ≠ start l j+32*k+24) := by
  obtain ⟨v,lt,_,eq⟩ := point.addr hi (g.bound i lo hi)
  have low : 0xc0000 ≤ start l i := (LowerFrames.list_span hi.le).1
  have size := g.bound i lo hi
  rcases lt_trichotomy i j with e | rfl | e
  · have sep := JoinSweep.separation e bound
    unfold buffer at sep
    exact ⟨by omega,.inl (by omega),by intros;omega⟩
  · exact ⟨by omega,.inl (by omega),by intros;omega⟩
  · have sep := JoinSweep.separation e hi
    unfold buffer at sep
    exact ⟨by omega,.inr (by omega),by intros;omega⟩

theorem Graph.insert {b : Word} {a : BitVec 256} {m : Nat}
    (g : Graph l n s) (lo : 1 ≤ j) (frame : (s.getReg .x4).toNat < 0xc0000)
    (hi : j < LowerFrames.count l) (space : n j < 2 * capacity l j)
    (table : Table s (n j) m) (base : (TopHash.start s).toNat = start l j)
    (out : OwnerMatched.Inserted b i s t a (n j) m)
    (left : Point l n (2*j) (s.getReg .x17)) (right : Point l n (2*j+1) (s.getReg .x18))
    (inside : 2*j+1 < LowerFrames.count l) :
    Graph l (bump n j) t := by
  have count := table.count
  have total := room hi
  unfold buffer at total
  have pos : slot s = w (start l j + 32*n j) := by
    apply BitVec.eq_of_toNat_eq
    rw [TopBatch.small (by omega)]
    omega
  refine g.append (x := s.getReg .x17) (y := s.getReg .x18) space ?_ ?_
  · intro k low high z h
    obtain ⟨addr,gap,sep⟩ := g.gap low (by omega) h hi space
    refine out.mem _ (.inr (by omega)) (by intro eq;rw [eq] at addr;omega) (by omega) ?_
    intro v lt eq
    have old := table.old lt
    have e := congrArg BitVec.toNat eq.symm
    rw [BitVec.toNat_add_of_lt (by change (HT3.Matched.old s v).toNat + 24 < 2^64;omega)] at e
    have val : (24 : Word).toNat = 24 := rfl
    exact sep v lt (by omega)
  · intro _
    have validL := left.entry (by omega) (g.bound _ (by omega) (by omega))
    have validR := right.entry inside (g.bound _ (by omega) inside)
    unfold Entry at validL validR
    refine ⟨?_,left,right⟩
    have restore (v : Word) (h : v.toNat+32 ≤ 0x1000000) :
        (v.truncate 32).zeroExtend 64 = v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
      change v.toNat % 2^32 = v.toNat
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Lower.children,← pos,out.record.left,out.record.right,restore _ validL.2.1,restore _ validR.2.1]

#print axioms Graph.insert
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
