import Top2752LeafWalk
import Top2752ScanRetryField
import Top2752InitialSeek
import Top2752KeygenEvidence

/-!
# The keygen tie for the 2,752 image

Status: constructs `KeygenTie.Tie sk` for every secret key, with no input, and derives from it
the keygen moment bound, the keygen premises of completeness and a complete `KeyEvidence`.

Statements.
* `first_tight`: from `retrySeek ls s`, `firstPass (triples ls)` within `rootBound` steps, at most
  59570 blocks, cycles at most `130 * blocks + 4 * rootBound`, ending in `tiePass`
  (`first_priced` with `firstPass_with_indices`).
* `leaves_tie`: from the state after the 12-step entry, `Top.leaves sk` within 29276211 steps, at
  most 380723 blocks, cycles at most `130 * blocks + 37602250`, ending in `retrySeek`
  (`LeafSim.leaves_run` at the prices `walk_prices`, then `leaves_seek`).
* `tie sk`: `Seek = retrySeek`, `Pass = tiePass`; leaves `29276211, 380723, 37602250`; first pass
  `rootBound, 59570, 4 * rootBound`; picked `0, 0`; retry `retrySteps, retryBlocks,
  4 * retrySteps`.
* `tie_hm`, `tie_fits`: the step fit of `path_of_tie` and `(budgetOf (tie sk)).bound < CYCLE_LIMIT`.
* `moment_2752`: `images2752.budgetMoment sk .keygen BUDGET_KEYGEN ≤ 2^COMPRESSION_TAIL_PARAMETER`.
* `total_2752`: for every hash and secret key, the keygen run of `images2752` outputs a key.
* `off_lost_2752`: hence the keygen premise of `completeness_off_lost` for every key event.
* `keyEvidence`: `keyEvidenceOfTie` at the shared budget.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.Tree (seed128)
set_option autoImplicit false

theorem first_tight (ls : List Leaf) (s : MachineState) (h : retrySeek ls s) :
    SimRun Keygen.Image2752.image s (firstPass (triples ls)) rootBound (fun t o c =>
      c.blocks ≤ 59570 ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        tiePass (triples ls) o t) := by
  obtain ⟨seek, last, outs⟩ := h
  have run := first_priced HT3.Matched.keygen TopCall.keygen (triples ls) seek.1
  refine (firstPass_with_indices run).conseq le_rfl ?_
  rintro t o c ⟨⟨ro, fair, hb⟩, idx⟩ steps
  refine ⟨hb, by have := fair.1; omega, ⟨?_, idx⟩⟩
  cases o with
  | picked a c => exact ⟨⟨s, ro⟩, saved_out seek.2 ro⟩
  | retry x => exact ro.retryAt seek.2 last outs

theorem leaves_tie (sk : SecretKey) (u t : MachineState)
    (inv : Keygen.Invocation Keygen.Image2752.image 300 sk
      (initialState (submission Keygen.Image2752.image Signer.image Verifier.image) .keygen sk) u)
    (lv : TopCall.Leaves 0x1148 u t) :
    SimRun Keygen.Image2752.image t (Top.leaves sk) 29276211 (fun z ls c =>
      c.blocks ≤ 380723 ∧ c.cycles ≤ 130 * c.blocks + 37602250 ∧ retrySeek ls z) := by
  have pc : t.pc = LeafAll.prologue .keygen := lv.pc.trans (by decide)
  have x11 : t.getReg .x11 = 0 := (lv.regs .x11 (by decide)).trans inv.index
  have key : TreeLeaf.Seed t (seed128 sk) := TreeLeaf.Seed.of_words (lv.seed inv.key)
  have saved : t.getMem 0xb2000 = 0x1020 := lv.saved.trans inv.ret
  have index : t.getMem 0xb2008 = 0 := lv.index.trans inv.index
  obtain ⟨p1, p2, p3⟩ := Keygen.LeafSim.walk_prices
  refine (leaves_seek ((Keygen.LeafSim.leaves_run pc x11 key).conseq (le_of_eq p1) ?_)).conseq
    le_rfl ?_
  · rintro z ls c ⟨dn, -, cc, cb⟩ -
    refine ⟨cb.trans p3, cc.trans p2, ?_, dn.common.saved.trans saved,
      dn.common.index.trans index, fun i hi => dn.common.done i (by rw [dn.length]; exact hi)⟩
    rw [dn.pc, lv.ra] <;> rfl
  · rintro z ls c ⟨b, y, seek⟩ -
    exact ⟨b, y, seek.1, seek.2.1, fun i lo hi => seek.2.2 i lo hi⟩

theorem retry_numbers : retrySteps ≤ 14000000000 ∧ retryBlocks ≤ 1000000 := by
  decide +kernel

#print axioms first_tight
#print axioms leaves_tie
#print axioms retry_numbers

end Alias29.U2752.Top.Mem

namespace Alias29.U2752.KeygenTie
open ShrincsGolf OracleComp OracleComp.EvalDist
open Alias29.U2752.Top.Mem (retrySeek tiePass rootBound retrySteps retryBlocks)
set_option autoImplicit false

/-- The keygen tie of the 2,752 image. -/
def tie (sk : SecretKey) : Tie sk where
  Seek := retrySeek
  Pass := tiePass
  mL := 29276211
  BL := 380723
  XL := 37602250
  mP := rootBound
  BP := 59570
  XP := 4 * rootBound
  mK := 0
  XK := 0
  mR := retrySteps
  BR := retryBlocks
  XR := 4 * retrySteps
  leaves := Top.Mem.leaves_tie sk
  first := Top.Mem.first_tight
  picked := Top.Mem.picked_tie
  retry := Top.Mem.retry_tie

theorem tie_hm (sk : SecretKey) :
    (tie sk).mL + ((tie sk).mP + ((tie sk).mK + (tie sk).mR)) ≤
      130 * ((tie sk).BL + (tie sk).BP + (tie sk).BR) +
        ((tie sk).XL + (tie sk).XP + (tie sk).XR + (tie sk).XK) := by
  simp only [tie]
  omega

theorem tie_fits (sk : SecretKey) : (budgetOf (tie sk)).bound < CYCLE_LIMIT := by
  obtain ⟨r1, r2⟩ := Top.Mem.retry_numbers
  have b : rootBound = 2027799506 := rfl
  have l : CYCLE_LIMIT = 68719476736 := rfl
  simp only [budgetOf, tie, Keygen.Budget.bound, Keygen.Budget.ordinary]
  omega

theorem moment_2752 (sk : SecretKey) :
    images2752.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER :=
  keygen_moment_of_tie (tie sk) (tie_hm sk) (tie_fits sk)

theorem total_2752 (h : Hash) (sk : SecretKey) :
    ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk :=
  ⟨_, ((path_of_tie_at (tie sk) rfl (tie_hm sk)).run (tie_fits sk) h).1⟩

theorem keygen_cycles_2752 (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (images2752.run .keygen sk)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt
    (((path_of_tie_at (tie sk) rfl (tie_hm sk)).run (tie_fits sk) h).2.2.2.2)
    (tie_fits sk)

theorem off_lost_2752 (lost : SecretKey → OracleComp HashSpec Bool) :
    ∀ (h : Hash) (sk : SecretKey), evalWithAnswerFn h (lost sk) = false →
      ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk :=
  fun h sk _ => total_2752 h sk

/-- The key evidence of `images2752`, at the budget of `tie`. -/
noncomputable def keyEvidence : KeyEvidence images2752 Keygen.RootPackets.Pair :=
  keyEvidenceOfTie (budgetOf (tie 0)) tie (fun _ => rfl) tie_hm (tie_fits 0)

#print axioms tie_hm
#print axioms tie_fits
#print axioms moment_2752
#print axioms total_2752
#print axioms keygen_cycles_2752
#print axioms off_lost_2752
#print axioms keyEvidence

end Alias29.U2752.KeygenTie
