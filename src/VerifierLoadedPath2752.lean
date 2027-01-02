import VerifierLoadedDraw

/-! From verifier entry through the ordered HT0 draw inputs. At a
failed digest or wire test the machine returns a timed failure instead.
All results use the same fixed function at every HASH. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open PathBudget (repeats)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def maxSteps (k : Fin 4) := 78577 + (62 * repeats k 0 + 27)
def maxOrdinary (k : Fin 4) := 114532 + PathBudget.ordinary k 0
def blocks (k : Fin 4) := 546 + repeats k 0

theorem prices : ∀ k : Fin 4,
    PathBudget.ordinary k 0 = 73 * repeats k 0 + 36 ∧
    maxSteps k ≤ 78914 ∧ maxOrdinary k ≤ 114933 ∧ blocks k ≤ 551 ∧
    (maxSteps k, maxOrdinary k, blocks k, maxOrdinary k + ORACLE_QUERY_RISCV_CYCLES * blocks k) =
      [(78790,114787,549,186157), (78852,114860,550,186360),
       (78852,114860,550,186360), (78914,114933,551,186563)].getD k.val (0,0,0,0) := by
  decide +kernel

/-- Successful parsing guarantees the first HT0 draw entry. No
additional condition on the owner siblings or the HASH replies is
required. Run.execute resumes with any remaining fuel. -/
theorem from_loader (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let k := profileIndex a
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 k, Wire.unpack k input.2.2 = some w →
      ∃ t i c, AtDraw z t input a w h ∧ i ≤ maxSteps k ∧ c ≤ maxOrdinary k ∧
        Unary.Run h z t i c (blocks k) := by
  intro a k z w parsed
  obtain ⟨s,i,c,root,hi,hc,front⟩ := to_root kg sg input h g w parsed
  obtain ⟨t,draw,tail⟩ := owner root
  have count := jumps_le (repeats k 0 + 1) (direction a)
  refine ⟨t,i + instructions (repeats k 0) (direction a),
    c + ordinary (repeats k 0) (direction a),draw,?_,?_,front.trans tail⟩
  · unfold instructions maxSteps
    omega
  · rw [ordinary,maxOrdinary,(prices k).1]
    omega

/-- At either early HALT, the failure status is already in x10.
The failed digest test stops at 4380 and a failed parse at 6492. -/
theorem halt (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none) :
    let z := initialState (submission kg sg image) .verify input
    ∃ (t : MachineState) (i j : ℕ), (t.pc = 4380 ∨ t.pc = 6492) ∧ t.getReg .x10 = 1 ∧
      i ≤ 61024 ∧ j ≤ 96019 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) z) = ⟨.failure,t,j,1⟩ := by
  by_cases g : good (Locate.answer h input)
  · obtain ⟨t,i,j,pc,status,hi,hj,run⟩ := Unpack.reject kg sg input h g (bad g)
    exact ⟨t,i,j,.inr pc,status,hi,hj,run⟩
  · obtain ⟨t,_,pc,status,run⟩ := Locate.halt kg sg input h g
    exact ⟨t,72,219,.inl pc,status,by decide,by decide,run⟩

def Ready (z : MachineState) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (t : MachineState) : Prop :=
  ∃ (g : good (Locate.answer h input)) (w : Wire.Sig2752 (profileIndex ⟨Locate.answer h input,g⟩)),
    Wire.unpack _ input.2.2 = some w ∧ AtDraw z t input ⟨Locate.answer h input,g⟩ w h

/-- One composable fixed-HASH budget, including both failing arms.
Only a successful parse can invoke a continuation at PC 8188. -/
theorem all_inputs (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash) :
    let z := initialState (submission kg sg image) .verify input
    FixedSegment image h (Ready z input h) z 551 114933 := by
  intro z
  by_cases bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none
  · obtain ⟨t,i,j,_,_,_,hj,run⟩ := halt kg sg input h bad
    have out := run 0
    rw [Nat.zero_add] at out
    have done := FixedSegment.of_finished (image := image) (h := h) (s := z) i
      (by rw [out]; change Exit.failure ≠ Exit.unfinished; decide)
    rw [out] at done
    exact (done.bind (final := Ready z input h) (b' := 0) (o' := 0)
      (fun _ no => no.elim)).weaken (by change 1 ≤ 551; decide)
        (by change j-130*1+0 ≤ 114933; omega)
  · obtain ⟨g,parsed⟩ := not_forall.mp bad
    obtain ⟨w,ok⟩ := Option.ne_none_iff_exists'.mp parsed
    obtain ⟨t,i,c,draw,_,hc,run⟩ := from_loader kg sg input h g w ok
    have bound := prices (profileIndex ⟨Locate.answer h input,g⟩)
    refine (run.segment.bind (b' := 0) (o' := 0) ?_).weaken bound.2.2.2.1
      (hc.trans bound.2.2.1)
    rintro _ rfl
    exact .next ⟨g,w,ok,draw⟩

end Alias29.U2752.Verifier.LoadedPath
