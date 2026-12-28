import Uniform2752JoinPut
import Uniform2752JoinInputs

/-! The pair links are two adjacent 32-bit fields in each first-pass
record. They still address the same two child slots during replay. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open JoinRecover (Child PairAt)
open TopHash (start slot)
open HT3.Matched (Table old)
open TopBatch (w small)
open TopBatch.Next (Layout)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def Links (s : MachineState) (a : Nat) (l r : Child) (A : List Body) :=
  ∀ i (hi : i < A.length), PairAt l r A[i]
    (w (extractWord32 (s.getMem (w (a+32*i)+16)) 0).toNat)
    (w (extractWord32 (s.getMem (w (a+32*i)+16)) 1).toNat)

variable {s t : MachineState} {x : Body} {A : List Body} {l r : Child} {a m : Nat}

private theorem fits32 (x : Word) (hi : x.toNat+16 ≤ MEMORY_BYTES) :
    w (x.truncate 32).toNat = x := by
  change x.toNat+16 ≤ 2^24 at hi
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ofNat,BitVec.truncate,BitVec.toNat_setWidth]
  omega

theorem Links.push {b : Word} {k : Nat} {ans : BitVec 256} (h : Links s a l r A)
    (base : start s = w a) (endEq : slot s = w (a+32*A.length))
    (table : Table s A.length m) (keep : JoinExtend.Kept s t)
    (ins : OwnerMatched.Inserted b k s t ans A.length m)
    (pair : PairAt l r x (s.getReg .x17) (s.getReg .x18))
    (vals : Loaded s x (s.getReg .x17) (s.getReg .x18)) : Links t a l r (A ++ [x]) := by
  intro i hi
  by_cases lt : i < A.length
  · have mem := JoinExtend.old_cell table keep lt 16 (by decide)
    have addr : old s i = w (a+32*i) := by rw [old,base];exact bv_ofNat_add _ _
    rw [addr] at mem
    rw [mem,List.getElem_append_left lt]
    exact h i lt
  · simp only [List.length_append,List.length_singleton] at hi
    have last : i = A.length := by omega
    subst i
    rw [← endEq,List.getElem_append_right le_rfl,ins.record.left,ins.record.right,
      fits32 _ vals.1.hi,fits32 _ vals.2.1.hi]
    simpa only [Nat.sub_self,List.getElem_cons_zero] using pair

theorem Links.move {d : Nat} (h : Links s a l r A) (band : JoinBand.Band s t a d)
    (lim : d ≤ 2^24) (al : a%8 = 0) (room : a+32*A.length ≤ d) : Links t a l r A := by
  intro i hi
  rw [band.part lim al (i := i) (by omega) 16 (by decide) (by decide)]
  exact h i hi

theorem Links.old {g : TopBatch.Next.Layout} (h : Links s g.a l r A) (al : g.a%8 = 0)
    (room : g.a+32*A.length ≤ 2^24) : JoinAction.Old g s l r A := by
  intro i hi
  let p := w (g.a+32*i)+16
  have pos : p.toNat = g.a+32*i+16 := by
    have e : (w (g.a+32*i)).toNat = g.a+32*i := small (by omega)
    unfold p
    rw [BitVec.toNat_add_of_lt (by change (w (g.a+32*i)).toNat + 16 < 2^64;omega),e]
    rfl
  have align : p.toNat%8 = 0 := by omega
  rw [show g.a+32*i+20 = p.toNat+4 by omega,← pos,JoinBand.low s p align,JoinBand.high s p align]
  exact h i hi

#print axioms Links.push
#print axioms Links.old
end Alias29.U2752.JoinPick
