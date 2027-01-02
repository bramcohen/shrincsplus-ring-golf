import VerifierFixedLoop
import VerificationSegment

/-! The loaded 2,752-byte verifier through all fixed descriptors.
Only the initial digest acceptance is required. The path loop starts
with the dividend for wire field 144, even on malformed input bytes. -/
namespace Alias29.U2752.Verifier.FixedLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot fixedWidth)
open FirstDivide (Active nextIndex instructions cycles)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000
open OracleComp
open Uniform2752.Digest (Accepted good)
open Alias29.Images.Fields (Outside)

variable {s t : MachineState} {input : ShrincsGolf.Input size .verify}
  {a : Accepted} {m : Nat}

/-- The copy and six pointer initializers establish the induction base. -/
theorem start (pc : s.pc = 5856) (live : readInputs .verify s = input)
    (tab : Descriptors.Tables s) :
    ∃ t, Steps image s 1030 1030 t ∧ Cursor t input 0 50 ∧ Frame s t := by
  obtain ⟨t, trace, d⟩ := CopyHigh.first_division pc
  have buf : readBuffer s 80 2752 = input.2.2 := by rw [← live]; rfl
  refine ⟨t, trace, ⟨d.pc, d.descriptor, d.out, d.limit, ?_,
    tab.after_divide d.frame, d.inputs.trans live⟩, fun p _ hi => d.frame p hi⟩
  refine ⟨le_rfl, d.first, d.last, fun _ hi hj => False.elim (by omega), ?_⟩
  exact (d.value buf).trans (Nat.div_one _).symm

/-- The initial state s is at PC 5856. The final state t is at 6192,
before reading the saved path profile. -/
structure Done (s t : MachineState) (input : ShrincsGolf.Input size .verify) (m : Nat) : Prop
    extends Cursor t input 143 m where
  records : ∀ i : Fin 143, Output t input.2.2 i.val
  frame : Frame s t
  bound : m ≤ 18
  zero : t.getReg .x26 = 0 ↔ dividend input.2.2 143 = 0

theorem fromUnpack (pc : s.pc = 5856) (live : readInputs .verify s = input)
    (tab : Descriptors.Tables s) :
    ∃ t m j c, Steps image s j c t ∧ Done s t input m ∧ j ≤ 52910 ∧ c ≤ 83510 := by
  obtain ⟨u, copy, base, kept⟩ := start pc live tab
  obtain ⟨t,m,j,c,allSteps,out,records,frame,bound,count,price,zero⟩ := run base
  have same : Frame s t := fun p lo hi => (frame p lo hi).trans (kept p lo hi)
  exact ⟨t,m,_,_,copy.trans allSteps,⟨out,records,same,bound,zero⟩,by omega,by omega⟩

theorem segment (pc : s.pc = 5856) (live : readInputs .verify s = input)
    (tab : Descriptors.Tables s) :
    Segment image (fun t => ∃ m, Done s t input m) s 0 83510 := by
  obtain ⟨t,m,j,c,trace,out,_,price⟩ := fromUnpack pc live tab
  exact .weaken (.steps trace (.next ⟨m,out⟩)) le_rfl (by omega)

/-- The word written by the digest selector survives the high-strip
copy, all 143 divisions and all fixed-output stores. -/
theorem Done.path (d : Done s t input m) {u : MachineState} (entry : RingDigits.AtUnpack u s a) :
    let k := Descriptors.profileIndex a
    t.pc = 6192 ∧ Descriptors.Tables t ∧ readBuffer t 80 2752 = input.2.2 ∧
    Active t m (input.2.2.toNat / 256^2549 / Wire.highStart (Wire.layout k) 144) ∧
    t.getReg .x12 = slot descriptors 143 ∧ t.getMem 4392 = BitVec.ofNat 64 k.val := by
  obtain ⟨pc,tab,buf,active,ptr⟩ := d.toCursor.exit (Descriptors.profileIndex a)
  exact ⟨pc,tab,buf,active,ptr,(d.frame 4392 (by decide) (by decide)).trans entry.profile⟩

/-- Total counters from the original loader, including the single
message HASH. The execution can be resumed with any remaining fuel. -/
theorem fromInput (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let z := initialState (submission kg sg image) .verify input
    ∃ u s t m j c, RingDigits.AtUnpack u s a ∧ Done s t input m ∧
      RankFront.Loaded t ∧ (∀ p : Word, base ≤ p.toNat → t.getMem p = z.getMem p) ∧
      j ≤ 53312 ∧ c ≤ 84200 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+j) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge c 1 := by
  obtain ⟨u, s, _, frame, entry, live, bank, beginRun⟩ := RingDigits.fromInput kg sg input h g
  let z := initialState (submission kg sg image) .verify input
  have data (p : Word) (high : base ≤ p.toNat) : s.getMem p = z.getMem p := by
    unfold base at high
    exact (entry.keep p (by unfold Outside; omega)).trans
      (frame.mem p (by omega) (by intro e; subst p; revert high; decide)
        (by intro e; subst p; revert high; decide))
  obtain ⟨t,m,j,c,steps,out,count,price⟩ :=
    fromUnpack entry.address live (Descriptors.of_loader data)
  let k := Locate.count (Locate.indexOf (Locate.answer h input))
  have bound : k ≤ 52 := by
    unfold k Locate.count Locate.chooseSteps
    split_ifs <;> decide
  refine ⟨u,s,t,m,j+(350+k),638+k+c,entry,out,bank.keep ?_,?_,by omega,by omega,?_⟩
  · intro p lo _
    unfold RankFront.start at lo
    exact out.frame p (by omega) (by omega)
  · intro p hi
    have high := hi
    unfold base at high
    exact (out.frame p (by omega) (by omega)).trans (data p hi)
  · intro fuel
    have eq := beginRun (fuel+j)
    rw [steps.execute, evalWithAnswerFn_map, charge_charge] at eq
    rw [← Nat.add_assoc fuel j (350+k)]
    exact eq

end Alias29.U2752.Verifier.FixedLoop
