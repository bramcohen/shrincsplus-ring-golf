import HT3LiveSeekPackedHeader

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the machine memory and the frame register keeps every word of the hash packet of
the tip. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_words_eq (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4) :
    TopHash.tipWords t = TopHash.tipWords s := by
  have read (q : Word) : t.getMem q = s.getMem q := congrFun k.mem q
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
    simp only [TopHash.tipWords,k.tip_packed_header_eq pos,k.tip_triple_eq pos,read]

#print axioms Kept.tip_words_eq
end Alias29.U2752.TopSeek
