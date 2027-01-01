import SignLogOwnerLive2752

/-! A paired append needs only the new label and child word and
the surviving live fields. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (bump)
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {h : Height} {s t u v : MachineState} {c : ℕ → ℕ} {x : Word} {j : ℕ}

theorem CommonRecords.empty (h : Height) (s t : MachineState) :
    CommonRecords h (fun _ => 0) s t := by
  constructor <;> rintro _ ⟨_,_,_,_,lt,_⟩ <;> exact absurd lt (Nat.not_lt_zero _)

theorem Occupied.append_cases (used : Occupied h (bump c j 1) u x)
    (start : ∀ m, 1 ≤ m → m < 2*h.count →
      TopSeek.first u (framePtr m) = TopSeek.first s (framePtr m)) :
    Occupied h c s x ∨ x = record s j (c j) := by
  obtain ⟨m,i,lo,hi,lim,eq⟩ := used
  have same : record u m i = record s m i := by rw [record,record,start m lo hi]
  rw [same] at eq
  by_cases old : i < c m
  · exact .inl ⟨m,i,lo,hi,old,eq⟩
  right
  unfold bump at lim
  split at lim
  · subst m
    rw [show i = c j by omega] at eq
    exact eq
  · contradiction

theorem CommonRecords.append (f : CommonRecords h c s t)
    (start : ∀ m, 1 ≤ m → m < 2*h.count →
      TopSeek.first u (framePtr m) = TopSeek.first s (framePtr m))
    (left : CommonRecords h c s u) (right : ∀ x, Occupied h c s x →
      words v x = words t x ∧ v.getMem (x+16) = t.getMem (x+16))
    (label : words v (record s j (c j)) = words u (record s j (c j)))
    (ptr : v.getMem (record s j (c j)+16) = u.getMem (record s j (c j)+16)) :
    CommonRecords h (bump c j 1) u v := by
  constructor
  · intro x used
    rcases used.append_cases start with old|rfl
    · exact (right x old).1.trans ((f.label x old).trans (left.label x old).symm)
    · exact label
  · intro x used
    rcases used.append_cases start with old|rfl
    · exact (right x old).2.trans ((f.child x old).trans (left.child x old).symm)
    · exact ptr

#print axioms CommonRecords.empty
#print axioms Occupied.append_cases
#print axioms CommonRecords.append
end Alias29.U2752.Signer.Scan.PathWire
