import VerifierParentLoop
import VerifierTop2752

/-! The owner falls directly into the handoff reader. The layer loop
tests for HT3 before consuming another path record. -/
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Token)
open Last (Field139)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def test := (layers.drop 880).take 2
abbrev chooseLast.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 3#64) }, [], []⟩, (.ite .eq (.reg .x23) (.c 3#64) (.c 0x2ed0#64) (.c 0x2db8#64)), .branch, 2, 2⟩
theorem chooseLast : (symRun {} test 11696 2) = some chooseLast.res := by rfl

private theorem testAt : CodeAt image 11696 test :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

private theorem lastAt : CodeAt image 11984 (layers.drop 952) :=
  CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

variable {s t u : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k} {i j : Fin 36} {n : ℕ}
  {q : Field139} {m : Token} {pk : PublicKey}

/-- Only the layer test can intervene between the end of a climb and
the next ordinary reader. -/
structure Handoff (t u : MachineState) (sig : Wire.Sig2752 k) (j : Fin 36) : Prop where
  entry : Sibling.Entry u k j (sig.path j).val
  site : Sibling.Site u.pc
  regs : RegsPreserved [.x3] t u
  mem : ∀ w, u.getMem w = t.getMem w

private theorem handoff (c : Complete s t sig i n) (slot : j.val = i.val + n)
    (site : Sibling.Site u.pc) (reg : RegsPreserved [.x3] t u)
    (mem : ∀ w, u.getMem w = t.getMem w) : Handoff t u sig j := by
  have tab : Loaded u sig := by
    intro l
    simp only [Combine.record, mem]
    exact c.tab l
  refine ⟨tab.entry ?_, site, reg, mem⟩
  rw [reg .x24 (by decide), slot, c.ptr]

theorem Complete.owner (c : Complete s t sig i n) (pc : s.pc = 7464)
    (slot : j.val = i.val + n) : t.pc = 7896 ∧ Handoff t t sig j := by
  have atEnd : t.pc = 7896 := by rw [c.pc, pc]; rfl
  exact ⟨atEnd, handoff c slot (.inr (.inl atEnd)) (RegsPreserved.refl _ _) (fun _ => rfl)⟩

private theorem dispatch (c : Complete s t sig i n) (pc : s.pc = 11264) :
    ∃ u, Steps image t 2 2 u ∧ u.pc = (if s.getReg .x23 = 3 then 11984 else 11704) ∧
      RegsPreserved [.x3] t u ∧ ∀ w, u.getMem w = t.getMem w := by
  have here : t.pc = 11696 := by rw [c.pc, pc]; rfl
  have run := symRun_sound chooseLast testAt t here trivial
  refine ⟨_, run, ?_, SymState.regsPreserved (st := chooseLast.res.st) (by decide) t _,
    fun _ => rfl⟩
  change (if t.getReg .x23 == 3 then (11984 : Word) else 11704) = _
  simp only [c.regs .x23 (by decide), beq_iff_eq]

theorem Complete.lower (c : Complete s t sig i n) (pc : s.pc = 11264)
    (layer : s.getReg .x23 ≠ 3) (slot : j.val = i.val + n) :
    ∃ u, Steps image t 2 2 u ∧ u.pc = 11704 ∧ Handoff t u sig j := by
  obtain ⟨u, steps, here, reg, mem⟩ := dispatch c pc
  rw [if_neg layer] at here
  exact ⟨u, steps, here, handoff c slot (.inr (.inr (.inr here))) reg mem⟩

/-- The highest layer skips the extra path slot. The top edge uses
the original saved wire field, token and key, with the reduced parent
as its current child. -/
theorem Complete.top (c : Complete s t sig i n) (pc : s.pc = 11264)
    (layer : s.getReg .x23 = 3)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = q.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) :
    ∃ v, Steps image t 6 6 v ∧ v.getReg .x22 = s.getReg .x22 >>> n ∧
      Last.Entry v q m (BitVec.ofNat 128 (Sibling.current t)) pk := by
  obtain ⟨u, steps, here, reg, mem⟩ := dispatch c pc
  rw [if_pos layer] at here
  have last := symRun_sound Order.back lastAt u here trivial
  have index : u.getReg .x23 = 3 := (reg _ (by decide)).trans ((c.regs _ (by decide)).trans layer)
  obtain ⟨lo,hi⟩ := Last.limbs (t.getReg .x20) (t.getReg .x21) (Sibling.current t) rfl
  have frame (w : Word) (ok : w.toNat < 4096 ∨ 4192 ≤ w.toNat) :
      u.getMem w = s.getMem w := (mem w).trans (c.mem w ok)
  refine ⟨_, steps.trans last, (reg _ (by decide)).trans c.index, ?_, ?_, ?_,
    (reg _ (by decide)).trans lo, (reg _ (by decide)).trans hi,
    key.keep (frame 32 (by decide)) (frame 40 (by decide))⟩
  · change (if (u.getReg .x23 + 1).ult 4 then (8188 : Word) else 12000) = 12000
    rw [index]
    rfl
  · change Last.wide (u.getMem 12608) (u.getMem 12616) = _
    rw [frame 12608 (by decide), frame 12616 (by decide), field]
  · exact (congrArg BitVec.toNat (frame 4384 (by decide))).trans mark

#print axioms Complete.owner
#print axioms Complete.lower
#print axioms Complete.top
end Alias29.U2752.Verifier.Parent
