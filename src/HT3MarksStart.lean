import HT3MarksChain
import LeafValues2752

/-! Read the starting mark from the actual Horner loop on the
coefficient bank and carry the inputs to the next chain. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {f d n X : Nat} {es : List Node} {h : Hash}

/-- The number of coefficients and the natural number whose base-P_F
digits occupy memory at 0x5000. The leaf number and group position
control the header and the polynomial evaluation point respectively. -/
structure Inputs (s : MachineState) (f n X : Nat) : Prop where
  bound : f < 412
  small : n ≤ 25
  leaf : s.getReg .x4 = BitVec.ofNat 64 f
  offset : s.getReg .x27 = BitVec.ofNat 64 (f % 12)
  tree : s.getMem 0x2008 = 0
  table : LeafPoly.Coefficients s n X

private theorem point (a : Inputs s f n X) (digit : s.getReg .x9 = BitVec.ofNat 64 d) :
    LeafPoly.evalPoint s = BitVec.ofNat 64 (L_MAX * (f % 12) + d + 1) := by
  rw [LeafPoly.evalPoint,a.offset,digit,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem Inputs.initial_mode {m : Mode} (a : Inputs s f n X) (q : LeafAll.Chain m h s u f n d t)
    (hd : d < 22) : NodeRegs t .x13 .x14 .x15 (startOf (coefsOf n X) f d) := by
  have hx : L_MAX * (f % 12) + d + 1 < 2^32 := by unfold L_MAX; omega
  have eq := (q.setup.values a.small a.table q.pre.ports.radix hx (point a q.pre.digit)).2
  simp only [LeafPoly.acc,LeafPoly.encode,Prod.mk.injEq] at eq
  exact nodeRegs_nat (polyAt_lt _ _) eq

theorem Inputs.initial (a : Inputs s f n X) (q : LeafAll.Chain .sign h s u f n d t)
    (hd : d < 22) : NodeRegs t .x13 .x14 .x15 (startOf (coefsOf n X) f d) :=
  Inputs.initial_mode a q hd

theorem Inputs.context_mode {m : Mode} (a : Inputs s f n X) (q : LeafAll.Chain m h s u f n d t)
    (hd : d < 22) (ends : Ends s d es) : Context t f d es := by
  refine ⟨q.setup.hdr.trans (header_eq a.bound hd a.leaf q.pre.digit),
    (q.setup.frame _ (by unfold LeafPoly.OutsidePacket; decide)).trans a.tree,
    fun _ => q.setup.pad,ends.keep hd.le ?_⟩
  intro p lo _
  exact q.setup.frame _ (.inr (by omega))

theorem Inputs.context (a : Inputs s f n X) (q : LeafAll.Chain .sign h s u f n d t)
    (hd : d < 22) (ends : Ends s d es) : Context t f d es :=
  Inputs.context_mode a q hd ends

theorem Inputs.next_mode {m : Mode} (a : Inputs s f n X) (q : LeafAll.Chain m h s u f n d t)
    (hd : d < 22) : Inputs u f n X := by
  refine ⟨a.bound,a.small,(q.regs _ (by decide)).trans a.leaf,
    (q.regs _ (by decide)).trans a.offset,
    (q.keep hd 0x2008 (by cases m <;> unfold Outside <;> decide)
      (.inl (by change 0x2008 < 0x6000+24*d; omega))).trans a.tree,?_⟩
  have keep (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x6000) :
      u.getMem p = s.getMem p := by
    apply q.keep hd
    · exact ⟨.inr (.inl (by omega)),fun _ => ⟨.inl (by omega),.inl (by omega)⟩⟩
    · omega
  intro i hi
  have := a.small
  obtain ⟨c0,c1,c2⟩ := LeafPoly.coeff_offsets (i := i) (by omega)
  rw [← a.table i hi,LeafPoly.words,LeafPoly.words,keep,keep,keep] <;> omega

theorem Inputs.next (a : Inputs s f n X) (q : LeafAll.Chain .sign h s u f n d t)
    (hd : d < 22) : Inputs u f n X :=
  Inputs.next_mode a q hd

/-- The selected coefficient list drives the same ideal chain used by
Top.leafMarks, including the final step. -/
theorem from_table (q : LeafAll.Chain .sign h s u f n d t)
    (hd : d < 22) (a : Inputs s f n X) (ends : Ends s d es) :
    Marks u f d 0 (LeafMark.last d)
      (evalWithAnswerFn h (Top.chain f d es 0 (Top.width d - 1) (startOf (coefsOf n X) f d))) :=
  on_chain q a.bound hd (a.context q hd ends) (a.initial q hd)

#print axioms Inputs.initial_mode
#print axioms Inputs.context_mode
#print axioms Inputs.next_mode
#print axioms Inputs.initial
#print axioms Inputs.next
#print axioms from_table
end Alias29.U2752.Signer.HT3Marks
