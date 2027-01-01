import Uniform2754QueryAddress
import Uniform2754TransportBottomSelectors
import Alias29Rv

/-! The word-zero tests and per-answer path predicates used to prove
that a machine segment preserves cleanliness. These use the ring and
owner packet formats and need no generated tables. -/
set_option autoImplicit false

namespace Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
open ShrincsGolf
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite.Layout
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

/-- A one-block query at a local cell (the set L of §2.1). -/
def IsLocal (q : Query) : Prop := ∃ h : addr q < 2^512, LocalKey (⟨addr q, h⟩ : Cell)

/-- A and M of §2.1 by their word-zero test (2 for seeds, 3 for message queries), as one-block
queries. These contain the note's A and M; `rebase` may use them for `V`. -/
def SeedOrMsg (q : Query) : Prop := addr q < 2^512 ∧ (addr q % 2^64 = 2 ∨ addr q % 2^64 = 3)

/-- L of §2.1 has low byte 231 (ring) or low 16 bits `0x0500` (owner root). -/
theorem local_tags {q : Query} (h : IsLocal q) : addr q % 256 = 231 ∨ addr q % 65536 = 0x0500 := by
  obtain ⟨_, (⟨r, e⟩ | ⟨r, e⟩)⟩ := h
  · left
    have := Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.ring_tag r
    simp only at e
    rw [← e]
    exact this
  · right
    have := Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.root_tag r
    simp only at e
    rw [← e]
    exact this

/-- The header facts of §2.3: a query whose address has low byte 1 (groups), or low twelve bits
0 (upper chains), 256 (tips), 2304 (second tips), 512 (joins, root `0x80003200`) or 2560
(roots `0x80003a00`, `0x280003a00`) lies outside L, A and M. -/
theorem header_outside (q : Query)
    (h : addr q % 256 = 1 ∨ addr q % 4096 = 0 ∨ addr q % 4096 = 256 ∨ addr q % 4096 = 2304 ∨
      addr q % 4096 = 512 ∨ addr q % 4096 = 2560) :
    ¬ (IsLocal q ∨ SeedOrMsg q) := by
  rintro (hl | ⟨_, hm⟩)
  · rcases local_tags hl with e | e <;> omega
  · omega

#print axioms header_outside
end Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses

namespace Uniform2754.StatusPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Every query on `h`'s answer path through `p` satisfies `P`. -/
def PathAll (h : Hash) (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ next (h q)) p

/-- From `s`, `k` steps reach `t`, and a clean continuation from `t` makes the run from `s`
clean. -/
def CleanRuns (im : Image) (h : Hash) (P : Query → Prop) (s t : MachineState) (k : Nat) : Prop :=
  ∀ fuel, PathAll h P (Riscv.execute im fuel t) → PathAll h P (Riscv.execute im (fuel + k) s)

namespace Mark
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (IsLocal SeedOrMsg)

/-- Queries outside L, A and M. -/
def Off (q : Query) : Prop := ¬ (IsLocal q ∨ SeedOrMsg q)

end Mark
end Uniform2754.StatusPath
