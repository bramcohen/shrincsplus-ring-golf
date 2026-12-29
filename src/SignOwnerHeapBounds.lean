import SignOwnerAllRows
import SignOwnerLazyRow

/-! Capacity, links and owner identifiers for every row of the
2,752-byte signer's initialized heap. The record count will change
throughout the first pass. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}

def beginAt (s : MachineState) (i : Nat) := (TopSeek.first s (framePtr i)).toNat
def endAt (s : MachineState) (i : Nat) := (word s (framePtr i) 4).toNat
def limitAt (s : MachineState) (i : Nat) := (word s (framePtr i) 8).toNat

structure Bounds (h : Height) (s : MachineState) (i n : Nat) : Prop where
  low : 0x104000 ≤ beginAt s i
  align : beginAt s i % 8 = 0
  count : beginAt s i + 32*n = endAt s i
  capacity : ∃ cap, n ≤ cap ∧ beginAt s i + 32*cap = limitAt s i ∧ (h.count ≤ i → cap ≤ 616)
  high : limitAt s i ≤ 0x800000
  parent : word s (framePtr i) 20 = framePtr (i/2)
  inner : i < h.count → word s (framePtr i) 16 = framePtr (2*i)
  leaf : h.count ≤ i → word s (framePtr i) 16 = 0 ∧
    (word s (framePtr i) 40).toNat = i-h.count

theorem width (h : Height) : 1 ≤ h.count ∧ h.count ≤ 64 := by cases h <;> decide

theorem Bounds.room (a : Bounds h s i n) (lt : endAt s i < limitAt s i) :
    endAt s i+32 ≤ limitAt s i := by
  obtain ⟨_,_,_,_⟩ := a.capacity
  have := a.count
  omega

theorem Bounds.size (a : Bounds h s i n) : endAt s i ≤ limitAt s i := by
  obtain ⟨_,_,_,_⟩ := a.capacity
  have := a.count
  omega

theorem Bounds.records (a : Bounds h s i n) (le : r ≤ n) : Lazy.Records s i r := by
  have eq := a.count
  refine ⟨a.low,a.align,?_,?_⟩
  · change beginAt s i + 32*r ≤ endAt s i
    omega
  · exact (a.size.trans a.high).trans (by decide)

private theorem extend_nat (x : Word) (lt : x.toNat < 2^32) : (extend x).toNat = x.toNat := by
  rw [extend,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt lt]

private theorem linked (lt : j < 128) : extend (parentPtr j) = framePtr (j/2) :=
  (show ∀ y : Fin 128, extend (parentPtr y.val) = framePtr (y.val/2) by decide) ⟨j,lt⟩

private theorem children (lt : j < 64) : extend (child j false) = framePtr (2*j) :=
  (show ∀ y : Fin 64, extend (child y.val false) = framePtr (2*y.val) by decide) ⟨j,lt⟩

def FitsRows : List Nat → Nat → Word → Nat → Prop
  | [],i,_,lim => 2*lim ≤ i
  | d::ds,i,a,lim => 0x104000 ≤ a.toNat ∧ a.toNat % 8 = 0 ∧
      a.toNat + i*(72*d) ≤ 0x800000 ∧
      (if ds.isEmpty then i = lim ∧ d ≤ 616 else 2*i ≤ lim) ∧
      FitsRows ds (2*i) (rowEnd a d i) lim

private theorem fitsRows (h : Height) : FitsRows (capacity h) 1 0x104000 h.count := by
  cases h <;> simp only [capacity,List.cons_append,List.nil_append,FitsRows] <;> decide

private theorem position {a : Word} (low : 0x104000 ≤ a.toNat) (al : a.toNat % 8 = 0)
    (size : a.toNat + i*(72*cap) ≤ 0x800000) (lt : j < i) :
    let p := rowEnd a cap j
    0x104000 ≤ p.toNat ∧ p.toNat%8 = 0 ∧ p.toNat + 32*cap ≤ 0x800000 ∧
      (p+atByte (32*cap)).toNat = p.toNat + 32*cap := by
  have fits := Nat.mul_le_mul_right (72*cap) lt
  rw [Nat.succ_mul] at fits
  have multiple : j*(72*cap)%8 = 0 := by
    rw [show j*(72*cap) = 8*(j*(9*cap)) by ring]
    omega
  dsimp only [rowEnd]
  have p : (a+atByte (j*(72*cap))).toNat = a.toNat+j*(72*cap) := by
    rw [BitVec.toNat_add,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [p,BitVec.toNat_add,p,show (atByte (32*cap)).toNat = 32*cap by
    rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]]
  omega

private theorem build {a : Word} {ds : List Nat}
    (node : Node (i+j) ds.isEmpty (rowEnd a cap j) (atByte (32*cap)) (counter ds.isEmpty 0 j) s)
    (valid : FitsRows (cap::ds) i a h.count) (lt : j < i) :
    Bounds h s (i+j) 0 ∧ s.getMem (framePtr (i+j)+24) = 0 := by
  rw [FitsRows] at valid
  obtain ⟨lo,al,upper,last,_⟩ := valid
  obtain ⟨low,aligned,high,endEq⟩ := position lo al upper lt
  have width := width h
  have size : i+j < 128 := by split at last <;> omega
  have first : beginAt s (i+j) = (rowEnd a cap j).toNat := by
    have eq : TopSeek.first s (framePtr (i+j)) = extend (rowEnd a cap j) := by
      rw [TopSeek.first_eq]
      exact congrArg (BitVec.zeroExtend 64) node.start
    rw [beginAt,eq,extend_nat _ (by omega)]
  have lastPtr : endAt s (i+j) = (rowEnd a cap j).toNat := by
    have eq : word s (framePtr (i+j)) 4 = extend (rowEnd a cap j) :=
      congrArg (BitVec.zeroExtend 64) node.finish
    rw [endAt,eq,extend_nat _ (by omega)]
  have limit : limitAt s (i+j) = (rowEnd a cap j).toNat + 32*cap := by
    have eq : word s (framePtr (i+j)) 8 = extend (rowEnd a cap j + atByte (32*cap)) :=
      congrArg (BitVec.zeroExtend 64) node.limit
    rw [limitAt,eq,extend_nat _ (by omega),endEq]
  refine ⟨?_,node.step⟩
  refine ⟨by omega,by omega,by omega,⟨cap,by omega,by omega,?_⟩,by omega,
    (congrArg (BitVec.zeroExtend 64) node.link).trans (linked size),?_,?_⟩
  · split at last <;> omega
  · intro inner
    have active : ds.isEmpty = false := by
      split at last
      · omega
      · simp_all only [Bool.not_eq_true]
    have eq := node.left
    rw [active] at eq
    exact (congrArg (BitVec.zeroExtend 64) eq).trans (children (by omega))
  · intro leaf
    have final : ds.isEmpty = true ∧ i = h.count := by
      split at last
      · exact ⟨by assumption,last.1⟩
      · omega
    have eq := node.left
    have number := node.number final.1
    rw [final.1] at eq
    rw [counter,final.1,if_pos rfl,show (0:Word) = 0#64 from rfl,BitVec.zero_add] at number
    have owner : word s (framePtr (i+j)) 40 = extend (atByte j) :=
      congrArg (BitVec.zeroExtend 64) number
    have small : (atByte j).toNat = j := by rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    refine ⟨(congrArg (BitVec.zeroExtend 64) eq).trans rfl,?_⟩
    rw [owner,extend_nat _ (by omega),small]
    omega

theorem initial_of_nodes {cs : List Nat} {a : Word}
    (nodes : Nodes cs i a s) (fit : FitsRows cs i a h.count)
    (low : i ≤ j) (hi : j < 2*h.count) :
    Bounds h s j 0 ∧ s.getMem (framePtr j+24) = 0 := by
  induction cs generalizing i a with
  | nil => rw [FitsRows] at fit; omega
  | cons d ds ih =>
    rw [Nodes] at nodes
    by_cases here : j < 2*i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
      exact build (nodes.1 k (by omega)) fit (by omega)
    · rw [FitsRows] at fit
      exact ih nodes.2 fit.2.2.2.2 (by omega)

theorem initial (e : Installed h s) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    Bounds h s j 0 := (initial_of_nodes e.nodes (fitsRows h) lo hi).1

theorem initial_step (e : Installed h s) (lo : 1 ≤ j) (hi : j < 2*h.count) :
    s.getMem (framePtr j+24) = 0 := (initial_of_nodes e.nodes (fitsRows h) lo hi).2

#print axioms initial
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
