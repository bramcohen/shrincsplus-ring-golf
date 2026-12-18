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
structure Bank (s : MachineState) : Prop where
  top : Reads s Alias29.Alphabet.top 255 16760832
  second : Reads s Alias29.Alphabet.second 255 16761342
  middle : Reads s Alias29.Alphabet.middle 1445 16761852
  last : Reads s Alias29.Alphabet.last 2025 16764742
  guard : Reads s Alias29.Alphabet.guard 255 16768792
theorem bank {s : MachineState} (h : At s 16760832 alphabet) : Bank s := by
  have h0 : At s 16760832 (unpack 8 510 Alias29.Alphabet.top) := h.left.left.left.left
  have h1 : At s 16761342 (unpack 8 510 Alias29.Alphabet.second) := by
    have e := h.left.left.left.right
    simp only [List.length_append,unpack_len] at e
    exact e
  have h2 : At s 16761852 (unpack 8 2890 Alias29.Alphabet.middle) := by
    have e := h.left.left.right
    simp only [List.length_append,unpack_len] at e
    exact e
  have h3 : At s 16764742 (unpack 8 4050 Alias29.Alphabet.last) := by
    have e := h.left.right
    simp only [List.length_append,unpack_len] at e
    exact e
  have h4 : At s 16768792 (unpack 8 510 Alias29.Alphabet.guard) := by
    have e := h.right
    simp only [List.length_append,unpack_len] at e
    exact e
  exact ⟨packedHalf (n:=255) h0 (by decide) (by decide),
    packedHalf (n:=255) h1 (by decide) (by decide),
    packedHalf (n:=1445) h2 (by decide) (by decide),
    packedHalf (n:=2025) h3 (by decide) (by decide),
    packedHalf (n:=255) h4 (by decide) (by decide)⟩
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
theorem Preserve.bank {s t : MachineState} (h : Preserve s t) (r : Bank s) : Bank t :=
  ⟨h.reads r.top (by decide) (by decide),
   h.reads r.second (by decide) (by decide),
   h.reads r.middle (by decide) (by decide),
   h.reads r.last (by decide) (by decide),
   h.reads r.guard (by decide) (by decide)⟩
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
theorem frame12 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix12 base s) :=
  mem12 base s h5
theorem frame11 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix11 base s) :=
  (mem11 base s h5).trans (frame12 base (st11 base s) h5)
theorem frame10 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix10 base s) :=
  (mem10 base s h5).trans (frame11 base (st10 base s) h5)
theorem frame9 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix9 base s) :=
  (mem9 base s h5).trans (frame10 base (st9 base s) h5)
theorem frame8 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix8 base s) :=
  (mem8 base s h5).trans (frame9 base (st8 base s) h5)
theorem frame7 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix7 base s) :=
  (mem7 base s h5).trans (frame8 base (st7 base s) h5)
theorem frame6 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix6 base s) :=
  (mem6 base s h5).trans (frame7 base (st6 base s) h5)
theorem frame5 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix5 base s) :=
  (mem5 base s h5).trans (frame6 base (st5 base s) h5)
theorem frame4 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix4 base s) :=
  (mem4 base s h5).trans (frame5 base (st4 base s) h5)
theorem frame3 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix3 base s) :=
  (mem3 base s h5).trans (frame4 base (st3 base s) h5)
theorem frame2 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix2 base s) :=
  (mem2 base s h5).trans (frame3 base (st2 base s) h5)
theorem frame1 (base : Word) (s : MachineState) (h5 : s.getReg .x5 = 4096#64) : Preserve s (suffix1 base s) :=
  (mem1 base s h5).trans (frame2 base (st1 base s) h5)
theorem frame0 (base : Word) (s : MachineState) : Preserve s (suffix0 base s) :=
  (mem0 base s).trans (frame1 base (st0 base s) rfl)
#print axioms frame0
#print axioms bank
end Alias29.Images.Fields
