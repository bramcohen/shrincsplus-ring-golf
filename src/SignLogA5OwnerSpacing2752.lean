import SignLogA5OwnerRank2752

/-! Owner capacity occupies less than half the allocation stride.
See SignLogA5OwnerSpacing2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height Nodes extend rowEnd framePtr Prior)
open Stores.Owner.Heap (FitsRows beginAt limitAt)
open Stores.Owner.LogRows (caps fits)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {i j k n c : ℕ} {a : Word} {cs : List ℕ} {d : Height}

private theorem untruncated (x : Word) (lt : x.toNat < 2^32) : (extend x).toNat = x.toNat := by
  rw [extend,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,Nat.mod_eq_of_lt lt]

private theorem rowAddr (upper : a.toNat + i*(72*c) ≤ 0x800000) :
    (rowEnd a c i).toNat = a.toNat + i*(72*c) := by
  rw [rowEnd,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem frameInterval (nodes : Nodes (c::cs) i a s)
    (upper : a.toNat + i*(72*c) ≤ 0x800000) (lt : j < i) :
    beginAt s (i+j) = a.toNat + j*(72*c) ∧
    limitAt s (i+j) = beginAt s (i+j) + 32*c := by
  rw [Nodes] at nodes
  have node := nodes.1 j lt
  have room := Nat.mul_le_mul_right (72*c) lt
  rw [Nat.succ_mul] at room
  have addr := rowAddr (a := a) (i := j) (c := c) (by omega)
  have off : (atByte (32*c)).toNat = 32*c := by
    rw [atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have first : TopSeek.first s (framePtr (i+j)) = extend (rowEnd a c j) := by
    rw [TopSeek.first_eq]
    exact congrArg (BitVec.zeroExtend 64) node.start
  have last : TopSeek.word s (framePtr (i+j)) 8 = extend (rowEnd a c j + atByte (32*c)) :=
    congrArg (BitVec.zeroExtend 64) node.limit
  have stop : (rowEnd a c j + atByte (32*c)).toNat = (rowEnd a c j).toNat + 32*c := by
    rw [BitVec.toNat_add_of_lt (by omega),off]
  rw [beginAt,first,untruncated _ (by omega),limitAt,last,untruncated _ (by omega),stop]
  exact ⟨addr,rfl⟩

def SpacedFrom (s : MachineState) (i n : ℕ) (a : Word) : Prop :=
  ∀ j, i ≤ j → j < 2*n → a.toNat ≤ beginAt s j ∧
    ∀ k, j < k → k < 2*n → 2*limitAt s j ≤ beginAt s j + beginAt s k

theorem rowSpacing (nodes : Nodes cs i a s) (fit : FitsRows cs i a n) :
    SpacedFrom s i n a := by
  induction cs generalizing i a with
  | nil =>
    rw [FitsRows] at fit
    intro j lo hi
    omega
  | cons c cs ih =>
    rw [FitsRows] at fit
    have upper := fit.2.2.1
    have rest : Nodes cs (2*i) (rowEnd a c i) s := by rw [Nodes] at nodes; exact nodes.2
    have tail := ih rest fit.2.2.2.2
    have next := rowAddr upper
    intro j lo hi
    by_cases here : j < 2*i
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
      obtain ⟨start,stop⟩ := frameInterval nodes upper (show r < i by omega)
      refine ⟨by omega,?_⟩
      intro k later top
      by_cases same : k < 2*i
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ k by omega)
        have b := (frameInterval nodes upper (show m < i by omega)).1
        have gap := Nat.mul_le_mul_right (72*c) (show r+1 ≤ m by omega)
        rw [Nat.succ_mul] at gap
        omega
      · have b := (tail k (by omega) top).1
        have gap := Nat.mul_le_mul_right (72*c) (show r+1 ≤ i by omega)
        rw [Nat.succ_mul] at gap
        omega
    · obtain ⟨start,rest⟩ := tail j (by omega) hi
      exact ⟨by omega,rest⟩

/-- Exact capacity of one leaf list. See ReaderPhysicalCapacity2752.md. -/
def tipLimit : Height → ℕ
  | .four => 616
  | .five => 274
  | .six => 211

private theorem nextAllocation
    (row : Nodes (c::cs) i a s ∧ FitsRows (c::cs) i a n) :
    Nodes cs (2*i) (rowEnd a c i) s ∧ FitsRows cs (2*i) (rowEnd a c i) n := by
  obtain ⟨nodes,fit⟩ := row
  rw [Nodes] at nodes
  rw [FitsRows] at fit
  exact ⟨nodes.2,fit.2.2.2.2⟩

private theorem lastAllocation (row : Nodes [c] i a s ∧ FitsRows [c] i a n)
    (lt : j < i) : limitAt s (i+j) = beginAt s (i+j) + 32*c := by
  obtain ⟨nodes,fit⟩ := row
  rw [FitsRows] at fit
  exact (frameInterval nodes fit.2.2.1 lt).2

theorem allocatedTips (nodes : Nodes (caps d) 1 0x104000 s)
    (lo : d.count ≤ j) (hi : j < 2*d.count) :
    limitAt s j = beginAt s j + 32*tipLimit d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : r < d.count := by omega
  have alloc := And.intro nodes (fits d)
  change Nodes (0 :: 12250 :: 2640 :: 1250 :: (Stores.Owner.capacity d).drop 4) 1 0x104000 s ∧
    FitsRows (0 :: 12250 :: 2640 :: 1250 :: (Stores.Owner.capacity d).drop 4) 1 0x104000 d.count at alloc
  have tail := nextAllocation (nextAllocation (nextAllocation (nextAllocation alloc)))
  cases d <;> simp only [Stores.Owner.capacity,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero] at tail
  · exact lastAllocation tail lt
  · exact lastAllocation (nextAllocation tail) lt
  · exact lastAllocation (nextAllocation (nextAllocation tail)) lt

structure Spacing (d : Height) (s : MachineState) : Prop where
  ordered : ∀ j k, 1 ≤ j → j < k → k < 2*d.count →
    2*limitAt s j ≤ beginAt s j + beginAt s k
  indexed : ∀ j, j = 2 ∨ j = 3 → limitAt s j = beginAt s j + 32*12250
  tips : ∀ j, d.count ≤ j → j < 2*d.count → limitAt s j = beginAt s j + 32*tipLimit d

theorem Spacing.move (f : Spacing d s)
    (eq : ∀ j, 1 ≤ j → j < 2*d.count →
      beginAt t j = beginAt s j ∧ limitAt t j = limitAt s j) : Spacing d t := by
  constructor
  · intro j k lo lt hi
    rw [(eq j lo (by omega)).2,(eq j lo (by omega)).1,(eq k (by omega) hi).1]
    exact f.ordered j k lo lt hi
  · intro j child
    have size : 1 < d.count := by cases d <;> decide
    obtain ⟨a,b⟩ := eq j (by omega) (by omega)
    rw [a,b]
    exact f.indexed j child
  · intro j lo hi
    obtain ⟨a,b⟩ := eq j ((Stores.Owner.Heap.width d).1.trans lo) hi
    rw [a,b]
    exact f.tips j lo hi

theorem allocatedSpacing (nodes : Nodes (caps d) 1 0x104000 s) : Spacing d s := by
  have all := rowSpacing nodes (fits d)
  constructor
  · intro j k lo lt hi
    exact (all j lo (by omega)).2 k lt hi
  · intro j child
    change Nodes (0 :: 12250 :: 2640 :: 1250 :: (Stores.Owner.capacity d).drop 4) 1 0x104000 s at nodes
    rw [Nodes] at nodes
    obtain ⟨r,lt,rfl⟩ : ∃ r, r < 2 ∧ j = 2+r := ⟨j-2,by omega,by omega⟩
    have eq := (frameInterval nodes.2 (by decide) lt).2
    change limitAt s (2+r) = beginAt s (2+r) + 32*12250 at eq
    exact eq
  · exact fun _ lo hi => allocatedTips nodes lo hi

theorem initialSpacing (start : SearchStart d s t) : Spacing d t := by
  obtain ⟨_,ready,_⟩ := start.installed
  obtain ⟨w,nodes,prior,_⟩ := ready.allocated
  apply (allocatedSpacing nodes).move
  intro j lo hi
  have width := Stores.Owner.Heap.width d
  have loc := Stores.Owner.Lazy.frame_nat (show j < 128 by omega)
  constructor
  · rw [beginAt,beginAt,TopSeek.first,TopSeek.first,prior _ (by omega)]
  · have off : (8 : Word).toNat = 8 := rfl
    have keep := prior (framePtr j + 8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
    unfold limitAt TopSeek.word
    rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep]

#print axioms frameInterval
#print axioms rowSpacing
#print axioms nextAllocation
#print axioms lastAllocation
#print axioms allocatedTips
#print axioms Spacing.move
#print axioms allocatedSpacing
#print axioms initialSpacing
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
