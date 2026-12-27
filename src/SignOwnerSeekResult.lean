import SignOwnerSeekPath
import SignOwnerSeekEarlier

/-! A request at a nonroot seek ends at a saturated frame in its
subtree, or returns exactly one new entry to the caller. An intermediate
prefix before that return can include any number of child services. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

structure Request (h : Height) (s : MachineState) (c : Nat → Nat) (j : Nat) : Prop where
  ready : Prepared h s c 0
  lo : 1 < j
  hi : j < 2*h.count
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr j

inductive Below : Nat → Nat → Prop
  | here (j : Nat) : Below j j
  | child {j i n : Nat} : Below (source j n) i → Below j i

theorem Below.le (p : Below j i) : j ≤ i := by
  induction p with
  | here => omega
  | child _ ih => unfold source at ih; omega

structure Saturated (h : Height) (t : MachineState) (d : Nat → Nat) (i : Nat) : Prop where
  ready : Prepared h t d 0
  lo : 1 < i
  hi : i < 2*h.count
  pc : t.pc = loc h.seek 150
  ptr : t.getReg .x4 = framePtr i
  full : endAt t i = limitAt t i

structure Returned (h : Height) (t : MachineState) (d : Nat → Nat) (j : Nat) : Prop where
  ready : Prepared h t d (j/2)
  pc : t.pc = loc h.seek 18
  ptr : t.getReg .x4 = framePtr j

structure Result (h : Height) (q : Hash) (s t : MachineState) (c d : Nat → Nat)
    (j : Nat) : Prop where
  path : Path h q s t
  earlier : Earlier s t c d j
  exit : (∃ i, Below j i ∧ Saturated h t d i) ∨
    (Returned h t d j ∧ d j = c j + 1 ∧ remaining h t < remaining h s)

def Solved (h : Height) (q : Hash) (s : MachineState) (c : Nat → Nat) (j : Nat) :=
  ∃ t d, Result h q s t c d j

structure Prefix (h : Height) (q : Hash) (s t : MachineState) (c d : Nat → Nat)
    (j : Nat) : Prop where
  path : Path h q s t
  earlier : Earlier s t c d j
  same : d j = c j

theorem Prefix.steps (x : Steps image s a b t) (f : Kept s t) : Prefix h q s t c c j :=
  ⟨.steps x f,.kept f,rfl⟩

theorem Prefix.refl : Prefix h q s s c c j := .steps (.refl _) ⟨fun _ _ => rfl,rfl⟩

theorem Prefix.scan (x : Steps image s a b t) (f : Scanned h s t c j n k r) :
    Prefix h q s t c c j :=
  ⟨.scan x f,.scan f.result.change (by have := f.row.high; omega),rfl⟩

theorem Prefix.trans (x : Prefix h q s t c d j) (y : Prefix h q t u d e j) :
    Prefix h q s u c e j :=
  ⟨x.path.trans y.path,x.earlier.trans y.earlier,y.same.trans x.same⟩

theorem Prefix.finish (x : Prefix h q s t c d j) (y : Solved h q t d j) :
    Solved h q s c j := by
  obtain ⟨u,e,z⟩ := y
  refine ⟨u,e,x.path.trans z.path,x.earlier.trans z.earlier,?_⟩
  rcases z.exit with stop | ⟨back,add,less⟩
  · exact .inl stop
  exact .inr ⟨back,by rw [add,x.same],lt_of_lt_of_le less x.path.debit⟩

theorem Request.full (r : Request h s c j) (q : Hash) (done : limitAt s j ≤ endAt s j) :
    Solved h q s c j := by
  obtain ⟨t,run,here,ptr,f,_,eq⟩ := r.ready.active.full r.lo r.hi r.pc r.ptr done
  exact ⟨_,_,.steps run f,.kept f,.inl ⟨_,.here _,r.ready.kept f,r.lo,r.hi,here,ptr,eq⟩⟩

#print axioms Prefix.finish
#print axioms Request.full
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
