import SplitDecoder

/-! Recover the 2,752 draw specification using the digits actually
written by the RV64 decoder. The quotient cutoff and carry extraction
in `observe` are a mathematical readback. Neither operation is billed
as an executed instruction of the decoder. -/

namespace Alias29.U2752.SplitDecoder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding rank
open Uniform2753.CountScreen.Rates (hits)
open RankFront (rank rank_eq)
set_option autoImplicit false

/-- The full draw result, read from x29 and the output window alone. -/
def observe (l : Fin 4) (t : MachineState) : Option (Draw.Entry l.val) :=
  let q := t.getReg .x29
  if q < BitVec.ofNat 64 (hits * newCT l.val) then
    let carry := ((q % BitVec.ofNat 64 (newCT l.val)).setWidth 16).toNat
    let d := digits t l
    some ⟨carry, Uniform2752.CountScreen.rank (layer l.val) d, d⟩
  else none

variable {im : Image} {s t : MachineState} {l : Fin 4} {x : BitVec 144}

theorem Done.observe_eq (out : Done s t l (rank l x))
    (q : (s.getReg .x29).toNat = x.toNat / newNX l.val) :
    observe l t = Draw.decode l.val x := by
  have eq : t.getReg .x29 = (Draw.divide l.val x).1 := by
    rw [out.regs .x29 (by decide)]
    exact BitVec.eq_of_toNat_eq (q.trans (Draw.divide_eq l.isLt x).1.symm)
  have back := (out.total (rank_eq l x).2).2.2
  simp only [observe, eq, back]
  rw [out.words]
  rfl

/-- Register interface after quotient correction and reduction. Even
on an input in the rejected tail the remainder is an in-range rank. -/
structure InputWords (s : MachineState) (l : Fin 4) (x : BitVec 144) : Prop where
  index : s.getReg .x23 = BitVec.ofNat 64 l.val
  quotient : (s.getReg .x29).toNat = x.toNat / newNX l.val
  remainder : DrawResidual.words (s.getReg .x6) (s.getReg .x5) = x.toNat % newNX l.val

theorem fromDraw (hc : CodeAt im s.pc code) (h : RankFront.Loaded s)
    (ready : InputWords s l x) :
    ∃ t, Steps im s (instructions l (rank l x)) (cycles l (rank l x)) t ∧
      Done s t l (rank l x) ∧ observe l t = Draw.decode l.val x := by
  obtain ⟨p,go,front,_⟩ := RankFront.fromDraw (headCode hc) h ready.index x ready.remainder
  obtain ⟨t,steps,out⟩ := continueAt hc h (rank_eq l x).2 go front
  exact ⟨t,steps,out,out.observe_eq ready.quotient⟩

/-- Ordinary-only path with the fixed layer allowance, suitable for
composition with later hash segments. -/
theorem segment (hc : CodeAt im s.pc code) (h : RankFront.Loaded s)
    (ready : InputWords s l x) :
    Segment im (fun t => Done s t l (rank l x) ∧ RankFront.Loaded t ∧
      observe l t = Draw.decode l.val x) s 0 (allowance l) := by
  obtain ⟨t,steps,out,eq⟩ := fromDraw hc h ready
  exact .weaken (.steps steps (.next ⟨out,out.keep h,eq⟩)) le_rfl out.price

#print axioms Done.observe_eq
#print axioms fromDraw
#print axioms segment
end Alias29.U2752.SplitDecoder
