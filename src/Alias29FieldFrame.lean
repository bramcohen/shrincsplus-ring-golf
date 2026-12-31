import Alias29FieldReturn
import Alias29FieldData
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
def Reads (s : MachineState) (a n b : Nat) :=
 ∀ i : Nat, i < n → s.getHalfword (BitVec.ofNat 64 (b+2*i)) = BitVec.ofNat 16 (Alias29.Alphabet.word a i)
def Outside (a : Word) := (a.toNat < 4320 ∨ 4384 ≤ a.toNat) ∧ (a.toNat < 5120 ∨ 5168 ≤ a.toNat)
def Preserve (s t : MachineState) := ∀ a, Outside a → t.getMem a = s.getMem a
theorem Preserve.trans {s t u : MachineState} (h : Preserve s t) (g : Preserve t u) :
 Preserve s u := fun a ha => (g a ha).trans (h a ha)
theorem Preserve.reads {s t : MachineState} {a n b : Nat} (h : Preserve s t)
  (r : Reads s a n b) (hl : 5168 ≤ b) (hu : b+2*n < 2^64) : Reads t a n b := by
 intro i hi
 rw [←r i hi]
 unfold MachineState.getHalfword
 rw [h _ (by
  unfold Outside
  rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega)]
theorem mem0 (base : Word) (s : MachineState) : Preserve s (st0 base s) := by
 intro a ha
 unfold Outside at ha
 have h4320 : a ≠ 4320#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4320#64) ha
 have h4328 : a ≠ 4328#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4328#64) ha
 have h4336 : a ≠ 4336#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4336#64) ha
 have h4344 : a ≠ 4344#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4344#64) ha
 have h4352 : a ≠ 4352#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4352#64) ha
 have h4360 : a ≠ 4360#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4360#64) ha
 have h4368 : a ≠ 4368#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4368#64) ha
 have h4376 : a ≠ 4376#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 4376#64) ha
 change memEval s b0.res.st.mem a = _
 simp only [b0.res,memEval]
 refine Eq.trans (if_neg ?_) ?_
 · exact h4360
 refine Eq.trans (if_neg ?_) ?_
 · exact h4368
 refine Eq.trans (if_neg ?_) ?_
 · exact h4376
 refine Eq.trans (if_neg ?_) ?_
 · exact h4320
 refine Eq.trans (if_neg ?_) ?_
 · exact h4352
 refine Eq.trans (if_neg ?_) ?_
 · exact h4344
 refine Eq.trans (if_neg ?_) ?_
 · exact h4336
 refine Eq.trans (if_neg ?_) ?_
 · exact h4328
 rfl
theorem mem1 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st1 base s) := by
 intro a ha
 unfold Outside at ha
 have h5120 : a ≠ 5120#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5120#64) ha
 change memEval s b1.res.st.mem a = _
 simp only [b1.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1024#64 = 5120#64 from rfl]
 simp only [if_neg h5120]
theorem mem2 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st2 base s) := by
 intro a ha
 unfold Outside at ha
 have h5120 : a ≠ 5120#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5120#64) ha
 change memEval s b2.res.st.mem a = _
 simp only [b2.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1024#64 = 5120#64 from rfl]
 simp only [if_neg h5120]
theorem mem3 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st3 base s) := by
 intro a ha
 unfold Outside at ha
 have h5160 : a ≠ 5160#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5160#64) ha
 change memEval s b3.res.st.mem a = _
 simp only [b3.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1064#64 = 5160#64 from rfl]
 simp only [if_neg h5160]
theorem mem4 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st4 base s) := by
 intro a ha
 unfold Outside at ha
 have h5128 : a ≠ 5128#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5128#64) ha
 change memEval s b4.res.st.mem a = _
 simp only [b4.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1032#64 = 5128#64 from rfl]
 simp only [if_neg h5128]
theorem mem5 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st5 base s) := by
 intro a ha
 unfold Outside at ha
 have h5128 : a ≠ 5128#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5128#64) ha
 change memEval s b5.res.st.mem a = _
 simp only [b5.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1032#64 = 5128#64 from rfl]
 simp only [if_neg h5128]
theorem mem6 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st6 base s) := by
 intro a ha
 unfold Outside at ha
 have h5136 : a ≠ 5136#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5136#64) ha
 change memEval s b6.res.st.mem a = _
 simp only [b6.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1040#64 = 5136#64 from rfl]
 simp only [if_neg h5136]
theorem mem7 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st7 base s) := by
 intro a ha
 unfold Outside at ha
 have h5136 : a ≠ 5136#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5136#64) ha
 change memEval s b7.res.st.mem a = _
 simp only [b7.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1040#64 = 5136#64 from rfl]
 simp only [if_neg h5136]
theorem mem8 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st8 base s) := by
 intro a ha
 unfold Outside at ha
 have h5144 : a ≠ 5144#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5144#64) ha
 change memEval s b8.res.st.mem a = _
 simp only [b8.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1048#64 = 5144#64 from rfl]
 simp only [if_neg h5144]
theorem mem9 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st9 base s) := by
 intro a ha
 unfold Outside at ha
 have h5144 : a ≠ 5144#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5144#64) ha
 change memEval s b9.res.st.mem a = _
 simp only [b9.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1048#64 = 5144#64 from rfl]
 simp only [if_neg h5144]
theorem mem10 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st10 base s) := by
 intro a ha
 unfold Outside at ha
 have h5152 : a ≠ 5152#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5152#64) ha
 change memEval s b10.res.st.mem a = _
 simp only [b10.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1056#64 = 5152#64 from rfl]
 simp only [if_neg h5152]
theorem mem11 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st11 base s) := by
 intro a ha
 unfold Outside at ha
 have h5152 : a ≠ 5152#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5152#64) ha
 change memEval s b11.res.st.mem a = _
 simp only [b11.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1056#64 = 5152#64 from rfl]
 simp only [if_neg h5152]
theorem mem12 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (st12 base s) := by
 intro a ha
 unfold Outside at ha
 have h5160 : a ≠ 5160#64 := fun h => by rw [h] at ha;exact (by unfold Outside;decide : ¬ Outside 5160#64) ha
 change memEval s b12.res.st.mem a = _
 simp only [b12.res,memEval,Addr.eval,E.eval,h5]
 rw [show 4096#64 + 1064#64 = 5160#64 from rfl]
 simp only [if_neg h5160]
end Alias29.Images.Fields
