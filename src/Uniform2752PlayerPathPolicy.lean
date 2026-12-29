import Uniform2752FinalPExtMeterBaseB
import Alias29ColumnCleanTags

/-! The player path, §§1 and 5 of `docs/reduction/Uniform2754WorkerThreePlayerPath.md`: the
first public read of a secret-address form is charged by row 6 of `actionTable2752`.

* `Salt`, `Coef`, `Bottom`: the three one-block forms of §1, given by their public fields:
  - word zero 2 and word seven 0 (salt, candidate α in words 1, 2);
  - low byte 1 and words four to seven 0 (coefficient PRF, σ in words 2, 3, any header);
  - a row-45, degree-35 bottom packet (σ in its x operand, any y).
* `unframed`: none of them is a message query (word zero 3), so `frame q = none`.
* `First`: a snapshot asks one of these forms at an address not yet read publicly in its
  history (`cached q es = none`).  This is a function of the snapshot.  It needs no hidden
  flag and is defined on unreachable snapshots too.
* `seed P`: the policy `P` with row 6 (`⟨1, floorQ, 0⟩`: one slot, input fee floorQ, no
  test, memory unchanged) on `First` snapshots.  All six fields of `ExtPolicy` are proved
  from those of `P`.  `ExtMeterB.posted_pay_ext` therefore applies to `seed P` unchanged: one
  posted estimate covers the joint reward, with no second call and no separate seed alarm.
* `fee_eq`, `fee_sum`, `no_mark`: on a trace, the fee is floorQ at each first read and `P`'s
  fee elsewhere.  The mark never fires at a first read.  So the total fee is
  `floorQ · J + Σ_{other steps}`, where `J` counts the first reads, as in (4).
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

variable {sz : Sizes} {K Mem : Type}

/-! ### The three forms -/

/-- Salt request: word zero is 2 and word seven is 0. -/
def Salt (q : Query) : Prop := q.1 = 0 ∧ q.2.toNat % 2^64 = 2 ∧ q.2.toNat < 2^448

/-- Coefficient request: low byte 1 and words four to seven 0. -/
def Coef (q : Query) : Prop := q.1 = 0 ∧ q.2.toNat % 256 = 1 ∧ q.2.toNat < 2^256

/-- Bottom seed request: a row-45 packet at degree 35, any operands. -/
def Bottom (q : Query) : Prop :=
  q.1 = 0 ∧ ∃ p i x y, (Bottom.packet p Bottom.row45 i ⟨35, by decide⟩ x y).val = q.2.toNat

def Form (q : Query) : Prop := Salt q ∨ Coef q ∨ Bottom q

theorem qLow_eq (q : Query) : Alias29.Shortage.qLow q = q.2.toNat % 65536 := by
  unfold Alias29.Shortage.qLow unpackWord
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (by norm_num)

theorem bottom_low (q : Query) (b : Bottom q) : q.2.toNat % 256 = 231 := by
  obtain ⟨-, p, i, x, y, e⟩ := b
  rw [← e, Bottom.test_layout]
  omega

theorem unframed {q : Query} (f : Form q) : frame q = none := by
  apply Alias29.Shortage.Replay.plain
  rw [qLow_eq]
  have m : q.2.toNat % 65536 % 256 = q.2.toNat % 256 := Nat.mod_mod_of_dvd _ (by norm_num)
  rcases f with ⟨-, s, -⟩ | ⟨-, c, -⟩ | b
  · have : q.2.toNat % 2^64 % 65536 = q.2.toNat % 65536 := Nat.mod_mod_of_dvd _ (by norm_num)
    omega
  · omega
  · have := bottom_low q b
    omega

/-! ### First reads and the policy -/

/-- The first public read of a form at its address. -/
def First : Snapshot sz K → Prop
  | some ((.ask q _, es), _) => Form q ∧ cached q es = none
  | _ => False

theorem first_form {q : Query} {k : BitVec 256 → Raw sz Bool} {es : History sz}
    {rel : K × Coord → Bool} (f : First (some ((.ask q k, es), rel) : Snapshot sz K)) : Form q :=
  f.1

theorem row6 : actionTable2752 6 = ⟨1, floorQ, 0⟩ := rfl

/-- `P`, with row 6 at the first read of a form. -/
def seed (P : ExtPolicy sz K Mem) : ExtPolicy sz K Mem where
  x := P.x
  initMem := P.initMem
  choose m e s := if First s then ⟨actionTable2752 6, (P.choose m e none).mark, fun _ => m⟩
    else P.choose m e s
  valid m e s := by
    split
    · exact actionTable2752_valid 6
    · exact P.valid m e s
  budget m e s := by
    split
    · show 1 ≤ e + 1
      omega
    · exact P.budget m e s
  idle_none m e := by
    have nf : ¬ First (none : Snapshot sz K) := fun h => h
    simp only [if_neg nf]
    exact P.idle_none m e
  idle_frame m e pg es rel h := by
    have nf : ¬ First (some ((pg, es), rel) : Snapshot sz K) := by
      intro f
      cases pg with
      | ask q k =>
        have u := unframed (first_form f)
        change (frame q).isSome = true at h
        rw [u] at h
        exact Bool.false_ne_true h
      | done a => exact f
      | sign m k => exact f
    simp only [if_neg nf]
    exact P.idle_frame m e pg es rel h
  incidence m e s := by
    split
    · have i := P.incidence m e none
      refine i.trans (le_of_eq ?_)
      rw [(P.idle_none m e).1]
      rfl
    · exact P.incidence m e s

/-! ### The fee on a trace -/

variable (P : ExtPolicy sz K Mem) {n : ℕ} (d : Tape n) (snaps : Fin n → Snapshot sz K)
  (m₀ : Mem) (e₀ : ℕ)

theorem choice_first (i : Fin n) (f : First (snaps i)) :
    (traceChoices (seed P) n d snaps m₀ e₀ i).rate = ⟨1, floorQ, 0⟩ := by
  unfold traceChoices
  show (if First (snaps i) then _ else _ : StepChoice Mem).rate = _
  rw [if_pos f]
  rfl

theorem choice_other (i : Fin n) (f : ¬ First (snaps i)) :
    traceChoices (seed P) n d snaps m₀ e₀ i =
      P.choose (stepState (seed P) d snaps m₀ e₀ i.val).1
        (stepState (seed P) d snaps m₀ e₀ i.val).2 (snaps i) := by
  unfold traceChoices
  show (if First (snaps i) then _ else _ : StepChoice Mem) = _
  rw [if_neg f]

theorem fee_eq (i : Fin n) :
    (traceChoices (seed P) n d snaps m₀ e₀ i).rate.fee =
      if First (snaps i) then floorQ else
        (P.choose (stepState (seed P) d snaps m₀ e₀ i.val).1
          (stepState (seed P) d snaps m₀ e₀ i.val).2 (snaps i)).rate.fee := by
  by_cases f : First (snaps i)
  · rw [if_pos f, choice_first P d snaps m₀ e₀ i f]
  · rw [if_neg f, choice_other P d snaps m₀ e₀ i f]

/-- The mark never fires at a first read. -/
theorem no_mark (i : Fin n) (z : Answer) (h : (traceChoices (seed P) n d snaps m₀ e₀ i).mark z) :
    ¬ First (snaps i) := by
  intro f
  unfold traceChoices at h
  change (if First (snaps i) then _ else _ : StepChoice Mem).mark z at h
  rw [if_pos f] at h
  exact (P.idle_none _ _).2.1 z h

/-- The number of first reads on a trace. -/
def J : ℕ := (univ.filter (fun i : Fin n => First (snaps i))).card

/-- The total fee: floorQ per first read, plus `P`'s fees at the other steps. -/
theorem fee_sum :
    (∑ i : Fin n, ENNReal.ofReal ((traceChoices (seed P) n d snaps m₀ e₀ i).rate.fee : ℝ)) =
      (J snaps : ℝ≥0∞) * ENNReal.ofReal (floorQ : ℝ) +
        ∑ i ∈ univ.filter (fun i : Fin n => ¬ First (snaps i)),
          ENNReal.ofReal ((P.choose (stepState (seed P) d snaps m₀ e₀ i.val).1
            (stepState (seed P) d snaps m₀ e₀ i.val).2 (snaps i)).rate.fee : ℝ) := by
  simp only [fee_eq P d snaps m₀ e₀]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => First (snaps i))]
  congr 1
  · rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
    rfl
  · exact Finset.sum_congr rfl (fun i hi => by rw [if_neg (mem_filter.mp hi).2])

#print axioms unframed
#print axioms seed
#print axioms fee_sum
#print axioms no_mark
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
