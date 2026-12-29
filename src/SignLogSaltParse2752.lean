import SignLogSaltFrame2752

/-!
Continue the refreshed tag-3 scan through the parser on `SignerLog.image`. The parser is a
silent 36-instruction suffix. Both the selective repaint and the comparison frame arrive at
the same concrete state at 0x12fc, before the target calculation or any paid visit.
-/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.Signer.Scan (Frame reply reply_frame parsed)
open Alias29.U2752.SignerLog.Cap (Ready)
open Alias29.U2752.SignLoop.Counter (TPrefix)
open Uniform2752.Refresh
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] seed SaltWire.index

/-- Extend a traced prefix by ordinary instructions. Only the ordinary cycle count grows. -/
theorem SignLoop.Counter.TPrefix.append_steps {im : Image} {h : Hash} {s t u : MachineState}
    {tr : List Query} {b o k c : ℕ} (pre : TPrefix im h (Eq t) s tr b o)
    (tail : Steps im t k c u) : TPrefix im h (Eq u) s tr b (o+c) := by
  induction pre with
  | next eq =>
    cases eq
    rw [Nat.zero_add]
    exact .steps tail (.next rfl)
  | steps run _ ih =>
    rw [Nat.add_assoc]
    exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | weaken _ hb ho ih => exact .weaken ih hb (Nat.add_le_add_right ho _)

namespace SignerLog.Scan
variable {entry s : MachineState} {a : BitVec 256}

/-- Facts available just before the target calculation. The reply buffer still contains
the same four words that supplied the parser's input. -/
structure ParsedScan (s : MachineState) (a : BitVec 256) (t : MachineState) : Prop where
  pc : t.pc = 0x12fc
  digest : DigestGate.Parsed a t
  constants : DigestGate.Constants t
  frame : Frame s t
  memory : ∀ p, t.getMem p = (reply s a).getMem p
  buffer : readBuffer t 4160 32 = a

/-- Check the parser at 0x126c on the redesign image using the actual HASH reply. -/
theorem parse_reply (data : readBuffer (reply s a) 4160 32 = a) :
    Steps image (reply s a) 36 54 (parsed s a) ∧ ParsedScan s a (parsed s a) := by
  have code : CodeAt image 0x126c DigestGate.block :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have atGate : CodeAt image (reply s a).pc DigestGate.block := code
  obtain ⟨run, _, out, constants, regs, mem⟩ := DigestGate.full atGate rfl data
  have saved := reply_frame s a
  refine ⟨run, rfl, out, constants, ⟨?_, fun p hp => (mem p).trans (saved.mem p hp)⟩, mem, ?_⟩
  · intro r hr
    apply (regs r ?_).trans (saved.regs r hr)
    cases r <;> first | decide | exact absurd hr (by decide)
  · apply (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr
    intro i hi
    unfold parsed
    rw [mem]
    exact (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mp data i hi

variable {D : Finset Query} {x : Env D (2^25)} {o : Fresh D} {keep : BitVec 256 → Set D}
    {locked : Set D} {h : Hash} {n : ℕ}

/-- One tag-3 query and 12 + 54 ordinary cycles from the scan head through the parser. -/
theorem scan_refresh_parse (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h) (fixed : Kept (keep o.1) (seed entry))
    (hn : n < 2^25) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    h q = o.1 ∧ TPrefix image h (Eq (parsed s o.1)) s [q] 1 66 ∧
      ParsedScan s o.1 (parsed s o.1) := by
  obtain ⟨answer, pre, data⟩ := scan_refresh ready read fixed hn
  obtain ⟨run, done⟩ := parse_reply data
  exact ⟨answer, pre.append_steps run, done⟩

/-- Both runs reach exactly the same parsed state, with no assumption on the later visit. -/
theorem parse_comparison (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept locked (seed entry)) (safe : locked ⊆ keep o.1) (hn : n < 2^25) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let u := prefixHash entry n (refresh (fun _ => locked) n x o)
    TPrefix image h (Eq (parsed s o.1)) s [q] 1 66 ∧
      TPrefix image u (Eq (parsed s o.1)) s [q] 1 66 ∧ ParsedScan s o.1 (parsed s o.1) := by
  have full := prefix_visible (by decide : 2^25 ≤ 2^64) entry n
    (refresh (fun _ => locked) n x o)
  exact ⟨(scan_refresh_parse ready read (fun hq => safe (fixed hq)) hn).2.1,
    (scan_refresh_parse ready full fixed hn).2⟩

#print axioms SignLoop.Counter.TPrefix.append_steps
#print axioms parse_reply
#print axioms scan_refresh_parse
#print axioms parse_comparison
end SignerLog.Scan
end
end Alias29.U2752
