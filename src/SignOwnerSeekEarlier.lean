import SignOwnerSeekPhase

/-! A return from node j can change j and its descendants. Preserve
all indices below 2*j except j. This includes the caller and the other
child, even after repeated nested visits. -/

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

structure Cell (s t : MachineState) (c d : Nat → Nat) (i : Nat) : Prop where
  count : d i = c i
  state : t.getMem (framePtr i+24) = s.getMem (framePtr i+24)
  finish : endAt t i = endAt s i
  limit : limitAt t i = limitAt s i

theorem Cell.trans (x : Cell s t c d i) (y : Cell t u d e i) : Cell s u c e i :=
  ⟨y.count.trans x.count,y.state.trans x.state,y.finish.trans x.finish,y.limit.trans x.limit⟩

theorem Cell.step (x : Cell s t c d i) (a : (word s (framePtr i) 24).toNat = n) :
    (word t (framePtr i) 24).toNat = n := by
  rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,x.state]
  exact a

theorem Cell.room (x : Cell s t c d i) (a : endAt s i < limitAt s i) :
    endAt t i < limitAt t i := by rw [x.finish,x.limit]; exact a

def Earlier (s t : MachineState) (c d : Nat → Nat) (j : Nat) :=
  ∀ i, i < 128 → i < 2*j → i ≠ j → Cell s t c d i

theorem Earlier.trans (x : Earlier s t c d j) (y : Earlier t u d e j) : Earlier s u c e j :=
  fun i lt hi ne => (x i lt hi ne).trans (y i lt hi ne)

theorem Earlier.kept (f : Kept s t) : Earlier s t c c j := by
  intro i _ _ _
  refine ⟨rfl,congrFun f.mem _,?_,?_⟩
  · simp only [endAt,word,MachineState.getMem,f.mem]
  · simp only [limitAt,word,MachineState.getMem,f.mem]

theorem Earlier.append (f : Update s t j a) : Earlier s t c (bump c j a) j := by
  intro i lt _ ne
  refine ⟨by rw [bump,if_neg ne],f.untouched lt ne.symm,?_,?_⟩
  · rw [f.length lt,if_neg ne,Nat.mul_zero,Nat.add_zero]
  · exact congrArg BitVec.toNat (f.field lt 8 (by decide))

theorem Earlier.scan (f : Lazy.Change s t j) (lt : j < 128) : Earlier s t c c j := by
  have head := f.mem (framePtr j) (by simp)
  have update : Update s t j 0 := by
    refine ⟨lt,?_,?_,fun x _ _ _ ne => f.mem x ne⟩
    · rw [TopSeek.first,TopSeek.first,head]
    · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]
  have same : bump c j 0 = c := by funext i; simp [bump]
  have result := Earlier.append (c := c) update
  rw [same] at result
  exact result

theorem Earlier.lower (x : Earlier s t c d (source j n)) : Earlier s t c d j := by
  intro i lt hi ne
  exact x i lt (by unfold source; omega) (by unfold source; omega)

theorem Earlier.parent (x : Earlier s t c d (source j n)) (lo : 1 ≤ j) (hi : j < 64) :
    Cell s t c d j :=
  x _ (by omega) (by unfold source; omega) (by unfold source; omega)

theorem Earlier.draw (x : Earlier s t c d (source j n)) (lo : 1 ≤ j) (hi : j < 64)
    (a : Waiting s c j n) (added : d (source j n) = c (source j n)+1) : Drawn d j n := by
  have other := x (peer j n) (by unfold peer; omega) (by unfold source peer; omega)
    (by unfold source peer; omega)
  exact ⟨by rw [added,a.fromCount],other.count.trans a.otherCount⟩

#print axioms Earlier.scan
#print axioms Earlier.draw
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
