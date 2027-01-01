import SignLogOwnerAppend2752

/-! Lift paired frame updates to paired inventories. Capacities and
counts used for indexing belong to the two real inventories. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open PathWire (CommonRecords Occupied words)
open Lazy (frame_nat record)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {h : Height} {s t u v : MachineState} {c : ℕ → ℕ} {j d : ℕ}

theorem Update.starts (a : Update s t j d) (m : ℕ) (_ : 1 ≤ m) (hi : m < 2*h.count) :
    TopSeek.first t (framePtr m) = TopSeek.first s (framePtr m) := by
  by_cases eq : m = j
  · subst m
    exact a.start
  have size := (width h).2
  have x := frame_nat (j := m) (by omega)
  have y := frame_nat a.bound
  unfold TopSeek.first
  rw [a.keep (framePtr m) (by omega) (by omega)]
  · intro same
    rw [same] at x
    omega
  · intro same
    have off : (24 : Word).toNat = 24 := rfl
    rw [same,BitVec.toNat_add_of_lt (by omega)] at x
    omega

structure PairedInventory (h : Height) (c : ℕ → ℕ) (s t : MachineState) : Prop where
  left : Inventory h s c
  right : Inventory h t c
  starts : ∀ m, 1 ≤ m → m < 2*h.count →
    TopSeek.first t (framePtr m) = TopSeek.first s (framePtr m)
  live : CommonRecords h c s t

theorem PairedInventory.address (f : PairedInventory h c s t)
    (lo : 1 ≤ j) (hi : j < 2*h.count) (i : ℕ) : record t j i = record s j i := by
  rw [record,record,f.starts j lo hi]

theorem PairedInventory.finish (f : PairedInventory h c s t)
    (lo : 1 ≤ j) (hi : j < 2*h.count) : endAt t j = endAt s j := by
  rw [← (f.right.cells j lo hi).count,← (f.left.cells j lo hi).count,
    beginAt,beginAt,f.starts j lo hi]

theorem PairedInventory.append (f : PairedInventory h c s t)
    (a : Update s u j 1) (b : Update t v j 1) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (room' : endAt t j < limitAt t j)
    (left : CommonRecords h c s u) (right : CommonRecords h c t v)
    (label : words v (record t j (c j)) = words u (record s j (c j)))
    (ptr : v.getMem (record t j (c j)+16) = u.getMem (record s j (c j)+16)) :
    PairedInventory h (bump c j 1) u v := by
  rw [f.address lo hi] at label ptr
  refine ⟨f.left.append a lo hi room,f.right.append b lo hi room',?_,
    f.live.append (a.starts (h := h)) left ?_ label ptr⟩
  · intro m low high
    rw [b.starts (h := h) m low high,a.starts (h := h) m low high,f.starts m low high]
  · intro x old
    have used : Occupied h c t x := by
      obtain ⟨m,i,low,high,lt,eq⟩ := old
      exact ⟨m,i,low,high,lt,eq.trans (f.address low high i).symm⟩
    exact ⟨right.label x used,right.child x used⟩

#print axioms Update.starts
#print axioms PairedInventory.address
#print axioms PairedInventory.finish
#print axioms PairedInventory.append
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
