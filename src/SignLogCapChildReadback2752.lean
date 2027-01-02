import SignLogOwnerRows2752
import SignLogCapChildPool2752
import SignOwnerHeapBounds
import SignLogCapChildHeaderExit2752
import SignLogCapChildSaved2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (slotsF)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
def rowCap : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | c::cs,i,j => if j < 2*i then c else rowCap cs (2*i) j

def rowPrior : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | c::cs,i,j => if j < 2*i then (j-i)*c else i*c + rowPrior cs (2*i) j

def rowTotal : List Nat → Nat → Nat
  | [],_ => 0
  | c::cs,i => i*c + rowTotal cs (2*i)

theorem rowPrior_self (cs : List Nat) (i : Nat) (pos : 0 < i) : rowPrior cs i i = 0 := by
  cases cs with
  | nil => rfl
  | cons => rw [rowPrior,if_pos (by omega),Nat.sub_self,Nat.zero_mul]

theorem rowPrior_step (cs : List Nat) (i j : Nat) (pos : 0 < i) (lo : i ≤ j) :
    rowPrior cs i (j+1) = rowPrior cs i j + rowCap cs i j := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [rowPrior,rowPrior,rowCap]
    by_cases earlier : j < 2*i
    · rw [if_pos earlier,if_pos earlier]
      split
      · rw [show j+1-i = j-i+1 by omega,Nat.succ_mul]
      · rw [show j+1 = 2*i by omega,rowPrior_self cs _ (by omega),Nat.add_zero,
          ← Nat.succ_mul,show (j-i).succ = i by omega]
    · rw [if_neg (by omega : ¬ j+1 < 2*i),if_neg earlier,if_neg earlier,
        ih _ (by omega) (by omega),Nat.add_assoc]

theorem rowPrior_bound (cs : List Nat) (i j : Nat) :
    rowPrior cs i j ≤ rowTotal cs i := by
  induction cs generalizing i with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [rowPrior,rowTotal]
    split
    · exact le_trans (Nat.mul_le_mul_right c (by omega)) (Nat.le_add_right _ _)
    · exact Nat.add_le_add_left (ih _) _

def childLayout (h : Height) : ChildLayout h.value.toNat where
  height := by cases h <;> decide
  cap := rowCap (caps h) 1
  prior := rowPrior (caps h) 1
  start := by cases h <;> rfl
  step i hi := rowPrior_step _ _ _ (by decide) (by omega)
  bound i _ := by
    have total : rowTotal (caps h) 1 = slotsF h.value.toNat := by cases h <;> rfl
    rw [← total]
    exact rowPrior_bound _ _ _
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word)
open Heap (FitsRows beginAt limitAt)
variable {s t : MachineState} {i j n : Nat} {a : Word} {h : Height}

private theorem moved (a : Word) (c k : Nat) :
    rowEnd a c k = a + atByte (72*(k*c)) := by
  rw [rowEnd,show k*(72*c) = 72*(k*c) by ring]

theorem nodeFace {cs : List Nat} (nodes : Nodes cs i a s) (fit : FitsRows cs i a n)
    (lo : i ≤ j) (hi : j < 2*n) :
    ∃ leaf o, Face j leaf (a + atByte (72*rowPrior cs i j)) (atByte (32*rowCap cs i j)) o s := by
  induction cs generalizing i a with
  | nil => rw [FitsRows] at fit; omega
  | cons c cs ih =>
    rw [Nodes] at nodes
    rw [rowPrior,rowCap]
    by_cases here : j < 2*i
    · rw [if_pos here,if_pos here]
      have one := (nodes.1 (j-i) (by omega)).toFace
      rw [Nat.add_sub_of_le lo,moved] at one
      exact ⟨_,_,one⟩
    · rw [if_neg here,if_neg here]
      rw [FitsRows] at fit
      obtain ⟨leaf,o,f⟩ := ih nodes.2 fit.2.2.2.2 (by omega)
      rw [moved,BitVec.add_assoc,atByte,atByte,← BitVec.ofNat_add,← Nat.mul_add] at f
      exact ⟨leaf,o,f⟩

theorem nodeStart {leaf : Bool} {o : Word} (lo : 2 ≤ j)
    (f : Face j leaf (atByte ((childLayout h).base j))
      (atByte (32*(childLayout h).cap j)) o t) :
    beginAt t j = (childLayout h).base j ∧
    limitAt t j = (childLayout h).slot j ((childLayout h).cap j) := by
  let L := childLayout h
  have bound := L.bound (j+1) (by omega)
  rw [L.step j lo] at bound
  have stop : 0x104000 + 72 * Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.slotsF h.value.toNat <
      0x800000 := by cases h <;> decide
  have base : L.base j < 2^32 := by
    unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.base
    omega
  have lim : L.base j + 32*L.cap j < 2^32 := by
    unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.base
    omega
  have small (x : Nat) (hx : x < 2^32) :
      (((atByte x).truncate 32).zeroExtend 64).toNat = x := by
    rw [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64),Nat.mod_eq_of_lt hx]
  constructor
  · have first : TopSeek.first t (framePtr j) = ((atByte (L.base j)).truncate 32).zeroExtend 64 := by
      rw [TopSeek.first_eq]
      exact congrArg (BitVec.zeroExtend 64) f.start
    rw [beginAt,first]
    exact small _ base
  · have limit : word t (framePtr j) 8 =
        (((atByte (L.base j) + atByte (32*L.cap j))).truncate 32).zeroExtend 64 :=
      congrArg (BitVec.zeroExtend 64) f.limit
    rw [limitAt,limit,atByte,atByte,← BitVec.ofNat_add]
    exact small _ lim
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Placed beginAt limitAt)
open TopSeek (word)
variable {s t : MachineState} {h : Height} {i : Nat}

theorem Ready.addresses (a : Ready h s t) (lo : 2 ≤ i) (hi : i < 2*h.count) :
    beginAt t i = (childLayout h).base i ∧
    limitAt t i = (childLayout h).slot i ((childLayout h).cap i) := by
  obtain ⟨u,nodes,prior,_⟩ := a.allocated
  obtain ⟨leaf,o,f⟩ := nodeFace nodes (fits h) (by omega : 1 ≤ i) hi
  have bound := (Heap.width h).2
  have face := prior.face (by omega : i < 128) f
  have pos : (0x104000 : Word) + atByte (72*rowPrior (caps h) 1 i) =
      atByte ((childLayout h).base i) := by
    change atByte 0x104000 + atByte _ = atByte (0x104000 + 72*rowPrior (caps h) 1 i)
    rw [atByte,atByte,atByte,BitVec.ofNat_add]
  rw [pos] at face
  exact nodeStart lo face

theorem Ready.placed (a : Ready h s t) : Placed (childLayout h) h t (fun _ => 0) :=
  ⟨a.inventory,fun _ lo hi => (a.addresses lo hi).1,fun _ lo hi => (a.addresses lo hi).2⟩

theorem Ready.emptyCursor (a : Ready h s t) (lo : 1 ≤ i) (hi : i < 2*h.count) :
    word t (framePtr i) 24 = 0 ∧ word t (framePtr i) 28 = 0 := by
  obtain ⟨u,nodes,prior,_⟩ := a.allocated
  have raw := (Heap.read (h := h) nodes (fits h) lo hi).2
  have bound := (Heap.width h).2
  have ptr := Lazy.frame_nat (j := i) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  have eq := prior (framePtr i+24) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
  have zero := eq.trans raw
  change (extractWord32 (t.getMem (framePtr i+24)) 0).zeroExtend 64 = 0 ∧
    (extractWord32 (t.getMem (framePtr i+24)) 1).zeroExtend 64 = 0
  rw [zero]
  exact ⟨rfl,rfl⟩

theorem installReadback (pc : s.pc = h.entry) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧ Ready h s t ∧
      Placed (childLayout h) h t (fun _ => 0) ∧
      (∀ j, 1 ≤ j → j < 2*h.count → word t (framePtr j) 24 = 0 ∧ word t (framePtr j) 28 = 0) ∧
      ∀ d j : Nat, d < h.value.toNat → 2^d ≤ j → j < 2*2^d →
        t.getMem (framePtr j+32) = Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.joinHeader
          h.value.toNat d j := by
  obtain ⟨t,run,ready⟩ := install pc
  exact ⟨t,run,ready,ready.placed,fun _ => ready.emptyCursor,fun _ _ => Readback.headerAt pc run⟩
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
