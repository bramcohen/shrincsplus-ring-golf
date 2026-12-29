import VerificationFixedHash
import TopHashEntry

/-!
One HT3 insertion as a fixed-hash segment, in any image holding the shared hash code
(docs/reduction/HT3FirstPassWalk2752.md).

* `tip_saved` : from the tip label, the tip query, one HASH, the reply and the entry store reach
  the twin scan at `base + 308` with the saved entry, as `FixedSegment im h (Eq u) s 1 79`.
* `pair_saved` : the same from the nonroot pair query at `base + 136`, ordinary cost 60.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.TopHash
open Uniform2752.JoinLabel

variable {im : Image} {base : Word} {s : MachineState} {m : Nat}

theorem tip_saved (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base)
    (space : Space s) (fit : Fits m) (eq : modulus s = divisor m) (hash : Hash) :
    ∃ u, FixedSegment im hash (Eq u) s 1 79 ∧ u.pc = base+308 ∧
      Saved s u (hash (hashInput (tipState s base))) (nonce s) 0 m := by
  have call := h.call block pc
  let a := hash (hashInput (tipState s base))
  obtain ⟨reply, rpc, data⟩ := h.reply block pc a
  obtain ⟨room, pos, md⟩ := space.move data.toFrame
  have store := room.steps block rpc
  refine ⟨_, ?_, rfl, ⟨_, data, pos, data.entry room fit (md.trans eq) base⟩⟩
  have blocks : (hashInput (tipState s base)).blocks = 1 := by rw [call.input]; rfl
  have path := FixedSegment.steps call.prep (FixedSegment.hash call.op call.ports.mode call.valid
    (FixedSegment.steps reply (FixedSegment.steps store (.next rfl))))
  rw [blocks] at path
  exact path

theorem pair_saved (h : PairReady s) (block : CodeAt im base code) (pc : s.pc = base+136)
    (space : Space s) (fit : Fits m) (eq : modulus s = divisor m) (hash : Hash) :
    ∃ u, FixedSegment im hash (Eq u) s 1 60 ∧ u.pc = base+308 ∧
      Saved s u (hash (hashInput (pairState s base))) (s.getReg .x17) (s.getReg .x18) m := by
  have call := h.call_shared (.full block) pc
  let a := hash (hashInput (pairState s base))
  obtain ⟨reply, rpc, data⟩ := h.reply block pc a
  obtain ⟨room, pos, md⟩ := space.move data.toFrame
  have store := room.steps block rpc
  refine ⟨_, ?_, rfl, ⟨_, data, pos, data.entry room fit (md.trans eq) base⟩⟩
  have blocks : (hashInput (pairState s base)).blocks = 1 := by rw [call.input]; rfl
  have path := FixedSegment.steps call.prep (FixedSegment.hash call.op call.ports.mode call.valid
    (FixedSegment.steps reply (FixedSegment.steps store (.next rfl))))
  rw [blocks] at path
  exact path

#print axioms tip_saved
#print axioms pair_saved

end Alias29.U2752.SignerLog.HT3Walk
