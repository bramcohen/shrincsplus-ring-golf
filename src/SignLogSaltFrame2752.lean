import Uniform2752IssuedFrame
import SignLogImage2752
import SignGateHash
import SignLogRoute2752

/-!
The first request of a refreshed attempt on the redesign image. The scan starts at 0x1238.
Its 12 ordinary instructions set up one tag-3 HASH. The resulting four reply words are the
fresh digest. The remainder of `issuedOf` is an oracle trace, with no machine claim past
the HASH reply.
-/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
open Alias29.U2752.Signer.Scan (copied prepare atHash reply)
open Alias29.U2752.SignerLog.Cap (Ready)
open Alias29.U2752.SignLoop.Counter (TPrefix)
open Uniform2752 Uniform2752.Refresh
open Uniform2752.Loop (Job History issuedOf nonce baseOf)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] seed SaltWire.index

variable {entry s : MachineState} {g h : Hash} {i n : ℕ}

/-- Check the fetched instructions on `SignerLog.image`. The resulting HASH state is the
one used by `Ready.call`, so its input, mode and validity facts apply unchanged. -/
theorem scan_query (ready : Ready entry g i s) (h : Hash) :
    let q := SaltWire.index entry g i
    TPrefix image h (Eq (reply s (h q))) s [q] 1 12 := by
  have copy : CodeAt image 0x1238 [0x000c8913] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have salt : CodeAt image 0x123c scanCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have first : fetch image s = some (.base (.ADDI .x18 .x25 0)) :=
    (CodeAt.fetch_at copy 0 _ rfl s ready.pc).trans rfl
  have pc : (copied s).pc = 0x123c := congrArg (· + 4) ready.pc
  have prep : Steps image s 12 12 (atHash s) :=
    .step first rfl (symRun_sound prepare salt (copied s) pc True.intro)
  have old := ready.call.atHash
  have op : Issued.QueryAt image (SaltWire.index entry g i) (atHash s) :=
    ⟨symRun_ecall prepare salt (copied s) True.intro rfl, old.mode, old.valid, old.input⟩
  intro q
  have trace : TPrefix image h (Eq (reply s (h q))) (atHash s) [q] (q.blocks + 0) 0 :=
    .hash op (.next rfl)
  have one : q.blocks = 1 := ready.call.one
  rw [one] at trace
  exact .steps prep trace

variable {D : Finset Query} {x : Env D (2^25)} {o : Fresh D} {keep : BitVec 256 → Set D}
    {locked : Set D} {m : Message} {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}

/-- The comparison frame and any selective repaint that retains the seed deliver the same
fresh digest to the scan. No read hypothesis on the paid visit is needed here. -/
theorem scan_refresh (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h) (fixed : Kept (keep o.1) (seed entry))
    (hn : n < 2^25) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    h q = o.1 ∧ TPrefix image h (Eq (reply s o.1)) s [q] 1 12 ∧
      readBuffer (reply s o.1) 4160 32 = o.1 := by
  have answer := (read.fresh_index fixed hn).2
  intro q
  have trace : TPrefix image h (Eq (reply s (h q))) s [q] 1 12 := scan_query ready h
  rw [show h q = o.1 from answer] at trace
  exact ⟨answer, trace, (Pack.read_iff _ 4160 4 o.1 (by decide) (by decide)).mpr
    (ready.call.answer o.1)⟩

/-- On selection the concrete scan is followed in the model by just the chosen run's
ordered calls on the comparison hash. -/
theorem selected_frame (ready : Ready entry (extend D ∅ x.1) (2^25 - (n+1)) s)
    (read : Visible entry n (refresh keep n x o) h)
    (fixed : Kept locked (seed entry)) (safe : ∀ a, locked ⊆ keep a)
    (ok : RunCovers J entry n fs (refresh (fun _ => locked) n x o) (locked ∪ (keep o.1)ᶜ)
      (prefixHash entry n (refresh (fun _ => locked) n x o)))
    (loaded : Uniform2752.Loop.Loaded entry m) (hn : n < 2^25) {p : Pl} (pick : J.select fs o.1 = some p) :
    let q := SaltWire.index entry (extend D ∅ x.1) (2^25 - (n+1))
    let u := prefixHash entry n (refresh (fun _ => locked) n x o)
    TPrefix image h (Eq (reply s o.1)) s [q] 1 12 ∧
      issuedOf J m (baseOf entry h) (2^25) h n fs =
        q :: Asked.calls u (J.visit (nonce (baseOf entry (extend D ∅ x.1)) (2^25) n) o.1 p) := by
  have len : 2^25 ≤ 2^64 := by decide
  have full := prefix_visible len entry n (refresh (fun _ => locked) n x o)
  have cover := (eqFrame_issued safe read ok loaded len hn).1
  refine ⟨(scan_refresh ready read (fun hq => safe _ (fixed hq)) hn).2.1, ?_⟩
  rw [cover, full.issued_refresh fixed loaded len hn J fs, pick]

#print axioms scan_query
#print axioms scan_refresh
#print axioms selected_frame
end
end Alias29.U2752.SignerLog.Scan
