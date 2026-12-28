import Uniform2752JoinWords
import OwnerMatched2752
import Top2752ScanFlags
import Alias29TreeHash

/-! The pair handler writes the two words of the completed internal
value. A distinct extension of the physical store cannot set x26. -/

namespace Alias29.U2752.JoinWrite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinPackets Uniform2752.JoinClean
open Uniform2752.JoinHeap
open TopSeek (loc)
open LowerSeek (matchedIndex)
open HT3.Matched (Record Twins equal old Table)
open TopHash (PairReady slot)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {s t : MachineState} {j n m : Nat} {T : Tree} {x y : Value} {a : BitVec 256}

def At (s : MachineState) (p : Word) (v : Value) :=
  node v = (s.getMem p,s.getMem (p+8))

theorem packet_eq (head : TopHash.header s = BitVec.ofNat 64
      (header (T.producer j) (pack x y))) (tree : s.getMem 0x2008 = (T.producer j).tree)
    (l : At s (s.getReg .x17) x) (r : At s (s.getReg .x18) y) :
    TopHash.pairWords s = words (T.producer j) (pack x y) := by
  unfold At at l r
  rw [← Uniform2752.JoinWords.ordered,← head,← tree,l,r]
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

theorem internal (hj : j < leaves T.layer) (a : BitVec 256) :
    (decode T j a).val = (Alias29.Images.FieldTree.merkleNodeOf a).toNat := by
  rw [Alias29.Images.FieldTree.merkleNodeOf_toNat]
  have e : bits T j = 120 := if_neg (fun h => Nat.not_le_of_lt hj h.2)
  change Uniform2752.JoinSplit.value (bits T j) a = _
  exact congrArg (fun l => Uniform2752.JoinSplit.value l a) e

theorem encoded (hj : j < leaves T.layer) (a : BitVec 256) :
    node (decode T j a) = (a.extractLsb' 0 64,TopHash.high a) := by
  apply Uniform2752.JoinWords.node_of
  rw [internal hj,Top.Flags.merkle_words]

theorem stored (hj : j < leaves T.layer) (record : Record s t a m) :
    At t (slot s) (decode T j a) ∧
    (extractWord32 (t.getMem (slot s+24)) 0).toNat = (decode T j a).val % 2^120 % m := by
  constructor
  · rw [At,record.lo,record.hi,encoded hj]
  · rw [record.label,internal hj,Top.Flags.label_merkle]

theorem clear {read : Body → Value} {A : List Body} {body : Body}
    (hj : j < leaves T.layer) (oldValues : ∀ i (hi : i < A.length), At s (old s i) (read A[i]))
    (ans : decode T j a = read body) (unique : ((A ++ [body]).map read).Nodup)
    (tw : Twins s t a A.length) :
    t.getReg .x26 = s.getReg .x26 ∧ extractWord32 (t.getMem (slot s+24)) 1 = 0 := by
  rcases tw with clean | ⟨i,hi,_,hit,_⟩
  · exact clean.2
  exfalso
  apply Uniform2752.JoinWords.fresh unique i hi
  apply node_inj
  have e := oldValues i hi
  unfold At at e
  rw [← ans,encoded hj,e,hit.1,hit.2]

def table (q : Hash) : G := Uniform2752.JoinWords.oneBlock (fun z => q z)

theorem run (q : Hash) (f : Tree.Prepare) {b : Word} (site : LowerSeek.Site b)
    (pc : s.pc = loc b (matchedIndex b)) (pair : PairReady s)
    (hj : j < leaves T.layer)
    (head : TopHash.header s = BitVec.ofNat 64 (header (T.producer j) (pack x y)))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (l : At s (s.getReg .x17) x) (r : At s (s.getReg .x18) y)
    (A : List Body) (h : Table s A.length m)
    (oldValues : ∀ i (hi : i < A.length),
      At s (old s i) ((scan T f).read (table q) j A[i]))
    (unique : ((A ++ [pack x y]).map ((scan T f).read (table q) j)).Nodup) :
    let v := (scan T f).read (table q) j (pack x y)
    ∃ t k, k ≤ 7*A.length+2 ∧ FixedSegment Signer.image q (Eq t) s 1
      (60 + (k+TopTwins.charge (s.getReg .x7))) ∧
      OwnerMatched.Inserted b (matchedIndex b) s t (q (OwnerMatched.request s)) A.length m ∧
      At t (slot s) v ∧ (extractWord32 (t.getMem (slot s+24)) 0).toNat = v.val % 2^120 % m ∧
      t.getReg .x26 = s.getReg .x26 ∧ extractWord32 (t.getMem (slot s+24)) 1 = 0 := by
  have ans : decode T j (q (OwnerMatched.request s)) =
      (scan T f).read (table q) j (pack x y) :=
    Uniform2752.JoinWords.decoded T f (fun z => q z) j x y _ (packet_eq head tree l r)
  obtain ⟨t,k,bound,path,ins⟩ := OwnerMatched.fixed q (.lower site) pc pair h
  have e := stored hj ins.record
  rw [ans] at e
  exact ⟨t,k,bound,path,ins,e.1,e.2,clear hj oldValues ans unique ins.twins⟩

#print axioms packet_eq
#print axioms run
end
end Alias29.U2752.JoinWrite
