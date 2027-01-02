import VerifierRingData

/-! Ordinary execution through a symbolic block and its next LHU.
The only nonzero displacement is the second group of 255 halfwords. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

def disp (alt : Bool) : Word := if alt then 510 else 0
def op (alt : Bool) : Ins := if alt then 0x1fe3d383 else 0x0003d383
def takeHalf (r : Result) (s : MachineState) (alt : Bool := false) :=
  readHalf (r.toState s) (disp alt)

variable {z s : MachineState} {i c : ℕ}

private theorem lhu (code : Here) (pc : s.pc = addr i) {alt : Bool}
    (enc : ringDigits[i]? = some (op alt))
    (ok : accessValid (s.getReg .x7 + disp alt) 2 = true) :
    Steps image s 1 1 (readHalf s (disp alt)) := by
  have w := CodeAt.fetch_at code i _ enc s pc
  have f : fetch image s = some (.base (.LHU .x7 .x7 (if alt then 510 else 0))) :=
    w.trans (by cases alt <;> rfl)
  refine Steps.step f ?_ (Steps.refl _)
  rw [classify_sound (m := .load .hu .x7 .x7 (disp alt)) (by cases alt <;> rfl)]
  rw [Micro.exec, LoadKind.width, if_pos ok]
  rfl

/-- The register tuple and all memory outside the metadata and digit
buffers are unchanged from the start of this block. -/
structure Path (z s : MachineState) (i c : ℕ) : Prop where
  code : Here
  tables : Tables s
  run : Steps image z i c s
  pc : s.pc = addr i
  base : s.getReg .x5 = 4096#64
  regs : tracked s = tracked z
  keep : Preserve z s

theorem enter {a : Uniform2752.Digest.Accepted} (loc : Locate.Located a z)
    (tab : Tables z) : Path z z 0 0 :=
  ⟨by have h := loc.next; rw [loc.pc] at h; exact h, tab, .refl _, loc.pc, loc.base, rfl, fun _ _ => rfl⟩

theorem Path.next (q : Path z s i c) {len : ℕ} {r : Result}
    (cert : symRun { noAlias := true } (block i len) (addr i) len = some r)
    (alt : Bool) (b w x : Word) {a : ℕ}
    (side : Reads s a w.toNat (b.toNat + (disp alt).toNat))
    (room : 5168 ≤ b.toNat ∧ b.toNat + (disp alt).toNat + 2*w.toNat ≤ 16777216 ∧
      b.toNat % 2 = 0 ∧ w ≠ 0#64)
    (enc : ringDigits[i+len]? = some (op alt))
    (ok : r.obligs s) (steps : r.steps = len)
    (pc : (r.toState s).pc = addr (i+len)) (base : (r.toState s).getReg .x5 = 4096#64)
    (regs : tracked (r.toState s) = tracked s)
    (mem : Preserve s (r.toState s))
    (pt : (r.toState s).getReg .x7 = (rv64_remu x w <<< (1 : Nat)) + b) :
    Path z (takeHalf r s alt) (i+len+1) (c+r.cycles+1) ∧
      Images.Fields.loaded (takeHalf r s alt) a (x.toNat % w.toNat) := by
  obtain ⟨low, high, align, nz⟩ := room
  have fit : i + len < 282 := by
    rw [←length]
    exact (List.getElem?_eq_some_iff.mp enc).choose
  have st := symRun_sound cert (part q.code i len fit.le) s q.pc ok
  rw [steps] at st
  have read := lhu q.code pc enc (by
    rw [pt]
    exact validHalf x w b _ nz high align (by cases alt <;> decide))
  have keep : Preserve s (takeHalf r s alt) := mem
  exact ⟨⟨q.code, q.tables.keep keep, (q.run.trans st).trans read, nextPC _ _ _ pc,
    base, regs.trans q.regs, q.keep.trans keep⟩,
    loadedAt b w x pt nz (keep.reads side (by omega) (by omega))⟩

end Alias29.U2752.Verifier.RingDigits
