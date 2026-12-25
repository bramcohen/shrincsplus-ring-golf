import IssuedSalt2752
import Uniform2752LoopTape
import SignStartupGuard
import PathMemory2752

/-! §3.2. Compare the signer's indexed tag-3 query with one reconstructed
from a freshly loaded verification input. Only the selected salt and
the four message words enter this query. The verifier image is a parameter. -/

namespace Alias29.U2752.Issued.SplitSalt
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire
open Uniform2752.Loop (nonce baseOf message_eq nonce_index)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words)
noncomputable section
set_option autoImplicit false

variable (l : Layout) {s t : MachineState} {kg sg vf : Image}
    {B : Type} (c : Codec B) {m : Message} {sk : SecretKey} {z : Buffer}

def ask (m : Message) (r : Salt) : Query := msg r m

/-- Read only the aligned words that intersect either slice. -/
def Layout.read (s : MachineState) : Salt :=
  l.join (PathMemory.read s l.lo l.low) (PathMemory.read s l.hi l.high)

theorem Layout.read_frame
    (lo : ∀ i < PathMemory.span l.lo l.low,
      PathMemory.word t (l.lo/64+i) = PathMemory.word s (l.lo/64+i))
    (hi : ∀ i < PathMemory.span l.hi l.high,
      PathMemory.word t (l.hi/64+i) = PathMemory.word s (l.hi/64+i)) :
    l.read t = l.read s := by
  rw [read, read, PathMemory.frame lo, PathMemory.frame hi]

private theorem loaded_words (read : readBuffer s 48 32 = m) :
    Uniform2752.Loop.Loaded s m := by
  intro i hi
  rw [BitVec.ofNat_add]
  exact Alias29.Images.StartupGuard.words (s := s) 48 (by decide) (by decide) read i hi

theorem verify_entry (kg sg : Image) (small : vf.byteSize < MAX_PROGRAM_BYTES)
    (m : Message) (pk : PublicKey) (z : Buffer) :
    let v := initialState (submission kg sg vf) .verify (m, pk, z)
    l.read v = l.readSalt z ∧ message v (l.read v) = ask m (l.readSalt z) := by
  intro v
  have state := (loaded (kg := kg) (sg := sg) (vf := vf) .verify (m, pk, z) small).inputs
  have data := congrArg (fun i : Input size .verify => i.1) state
  change readBuffer v 48 32 = m at data
  have salt : l.read v = l.readSalt z := by
    exact congrArg₂ l.join
      (PathMemory.initial (kg := kg) (sg := sg) (m, pk, z) small l.fitLo)
      (PathMemory.initial (kg := kg) (sg := sg) (m, pk, z) small l.fitHi)
  refine ⟨salt, ?_⟩
  rw [salt]
  exact (message_eq (loaded_words data) _).symm

/-- An indexed attempt with n+1 units of fuel left. Even if its nonce
wraps, the stamped buffer yields precisely the same query on a new machine. -/
theorem attempt_query (kg : Image) (sign : sg.byteSize < MAX_PROGRAM_BYTES)
    (verify : vf.byteSize < MAX_PROGRAM_BYTES) (h : Hash) (sk : SecretKey)
    (m : Message) (pk : PublicKey) {top n : Nat} (len : top ≤ 2^64) (live : n < top)
    (b : Salt × B) :
    let s := initialState (submission kg sg vf) .sign (sk, m)
    let r := nonce (baseOf s h) top n
    let z := (wire l c).pack ((wire l c).stamp r b)
    let v := initialState (submission kg sg vf) .verify (m, pk, z)
    (wire l c).parse z = some (r, b.2) ∧ l.read v = r ∧
      message v (l.read v) = index s h (top - (n+1)) := by
  intro s r z v
  have state := (loaded (kg := kg) (sg := sg) (vf := vf) .sign (sk, m) sign).inputs
  have data := congrArg (fun i : Input size .sign => i.2) state
  change readBuffer s 48 32 = m at data
  have stamp : l.readSalt z = r := (wire l c).stamped r b
  obtain ⟨read, query⟩ := verify_entry l kg sg verify m pk z
  refine ⟨(wire l c).recover _, read.trans stamp, query.trans ?_⟩
  rw [stamp]
  exact nonce_index (loaded_words data) len h n live

/-- Apply the same correspondence to the actual output of any signing
path satisfying the issued-signature contract, even with a partial codec. -/
theorem issued_query {h : Hash} {fuel slots : Nat} {valid : Salt × B → BitVec 256 → Prop}
    (small : vf.byteSize < MAX_PROGRAM_BYTES) (pk : PublicKey)
    (sign : Signing (submission kg sg vf) (wire l c) h sk m (ask m) valid fuel slots)
    (out : (evalWithAnswerFn h ((submission kg sg vf).run .sign (sk, m))).output = some z) :
    let v := initialState (submission kg sg vf) .verify (m, pk, z)
    ∃ b, (wire l c).parse z = some b ∧ l.read v = b.1 ∧
      valid b (h (message v (l.read v))) := by
  intro v
  obtain ⟨b, parsed, ok⟩ := sign.parsed out
  obtain ⟨read, query⟩ := verify_entry l kg sg small m pk z
  exact ⟨b, parsed, read.trans (read_parsed l c parsed),
    (congrArg (fun q => valid b (h q)) query).mpr ok⟩

/-- Discharge the query part of `Verify` at an actual one-block ECALL.
`u` can precede the packet stores. Use `Layout.read_frame` up to that read,
then show the eight packet words at the HASH source, wherever it is. -/
theorem query_at (kg sg : Image) (small : vf.byteSize < MAX_PROGRAM_BYTES)
    (m : Message) (pk : PublicKey) (z : Buffer) {u : MachineState}
    (frame : l.read u = l.read (initialState (submission kg sg vf) .verify (m, pk, z)))
    (op : fetch vf t = some (.base .ECALL)) (mode : t.getReg .x5 = 0)
    (valid : hashArgumentsValid t = true) (bytes : t.getReg .x11 = 64)
    (packet : ∀ j < 8, t.getMem (t.getReg .x10 + BitVec.ofNat 64 (8*j)) =
      words (l.read u) m j) :
    QueryAt vf (ask m (l.readSalt z)) t := by
  have salt := frame.trans (verify_entry l kg sg small m pk z).1
  refine ⟨op, mode, valid, ?_⟩
  rw [← salt]
  simp only [hashArgumentsValid, bytes, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  have bound : (t.getReg .x10).toNat + 64 ≤ MEMORY_BYTES := valid.1.1.2
  exact hashInput_eq_mkQuery t (t.getReg .x10) 1 (by decide) _ rfl bytes valid.1.1.1.1
    (lt_of_le_of_lt bound (by decide)) packet

#print axioms Layout.read_frame
#print axioms verify_entry
#print axioms attempt_query
#print axioms issued_query
#print axioms query_at
end
end Alias29.U2752.Issued.SplitSalt
