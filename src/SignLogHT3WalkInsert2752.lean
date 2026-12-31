import VerificationFixedHash
import TopHashEntry
import TopTwins

/-!
One HT3 insertion as a fixed-hash segment, in any image holding the shared hash code
(docs/reduction/HT3FirstPassWalk2752.md).

* `tip_saved` : from the tip label, the tip query, one HASH, the reply and the entry store reach
  the twin scan at `base + 308` with the saved entry, as `FixedSegment im h (Eq u) s 1 79`.
* `pair_saved` : the same from the nonroot pair query at `base + 136`, ordinary cost 60.
* `then_twins` : a segment ending at the twin scan with a twin layout of `n` older entries
  continues through the scan and the END save, at most `7n + 8` more ordinary cycles, to the
  twin exit (resume, seek or use, by x7).
-/
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.TopHash
open Uniform2752.JoinLabel

variable {im : Image} {base : Word} {s : MachineState} {m : Nat}

theorem tip_saved (h : TipReady s) (block : CodeAt im base TopHash.code) (pc : s.pc = base)
    (space : Space s) (fit : Fits m) (eq : modulus s = divisor m) (hash : Hash) :
    ∃ u, FixedSegment im hash (Eq u) s 1 79 ∧ u.pc = base+308 ∧
      Saved s u (hash (hashInput (tipState s base))) (nonce s) 0 m := by
  have call := h.call block pc
  let a := hash (hashInput (tipState s base))
  obtain ⟨reply, rpc, data⟩ := h.reply block pc a
  obtain ⟨room, pos, md⟩ := space.move data.toFrame
  have store := room.steps block rpc
  let u := TopHash.stored (TopHash.tipResult s base a) base
  refine ⟨u, ?_, rfl, ⟨_, data, pos, data.entry room fit (md.trans eq) base⟩⟩
  have blocks : (hashInput (tipState s base)).blocks = 1 := by rw [call.input]; rfl
  have path : FixedSegment im hash (Eq u) s (hashInput (tipState s base)).blocks 79 :=
    FixedSegment.steps call.prep (FixedSegment.hash call.op call.ports.mode call.valid
    (FixedSegment.steps reply (FixedSegment.steps store (.next rfl))))
  rw [blocks] at path
  exact path

theorem pair_saved (h : PairReady s) (block : CodeAt im base TopHash.code) (pc : s.pc = base+136)
    (space : Space s) (fit : Fits m) (eq : modulus s = divisor m) (hash : Hash) :
    ∃ u, FixedSegment im hash (Eq u) s 1 60 ∧ u.pc = base+308 ∧
      Saved s u (hash (hashInput (pairState s base))) (s.getReg .x17) (s.getReg .x18) m := by
  have call := h.call_shared (.full block) pc
  let a := hash (hashInput (pairState s base))
  obtain ⟨reply, rpc, data⟩ := h.reply block pc a
  obtain ⟨room, pos, md⟩ := space.move data.toFrame
  have store := room.steps block rpc
  let u := TopHash.stored (TopHash.pairResult s base a) base
  refine ⟨u, ?_, rfl, ⟨_, data, pos, data.entry room fit (md.trans eq) base⟩⟩
  have blocks : (hashInput (pairState s base)).blocks = 1 := by rw [call.input]; rfl
  have path : FixedSegment im hash (Eq u) s (hashInput (pairState s base)).blocks 60 :=
    FixedSegment.steps call.prep (FixedSegment.hash call.op call.ports.mode call.valid
    (FixedSegment.steps reply (FixedSegment.steps store (.next rfl))))
  rw [blocks] at path
  exact path

#print axioms tip_saved
#print axioms pair_saved

theorem then_twins {b o n : Nat} {hash : Hash} {u : MachineState}
    (run : FixedSegment im hash (Eq u) s b o) (twins : CodeAt im (base+308) TopTwins.code)
    (pc : u.pc = base+308) (lay : TopTwins.Layout u n) :
    ∃ t k, FixedSegment im hash (Eq t) s b (o+k) ∧ k ≤ 7*n+8 ∧ TopTwins.Exit u t n (base+308) := by
  obtain ⟨t, k, steps, le, out⟩ := lay.run twins pc
  refine ⟨t, k, ?_, le, out⟩
  have path := run.bind (final := Eq t) (b' := 0) (o' := k) fun v e => by
    subst e
    simpa using FixedSegment.steps steps (.next rfl)
  simpa using path

#print axioms then_twins

end Alias29.U2752.SignerLog.HT3Walk
