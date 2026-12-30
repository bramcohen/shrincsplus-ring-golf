import SignLogA5ReachTurn2752

/-! Exhaustive physical cases under minimal budgets. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height Lazy)
open Stores.Owner.Heap (endAt limitAt Waiting Drawn)
open Attached.Route (height)
open Cache (Slot)
open Reserve (rank heapBlocks suffix)
open Alias29.U2752.LogCap.OwnerPass (slots pad LocalSeek)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {h : Height} {x : Paid} {a s : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {j n : ℕ}

def minimal (x : Paid) (h : Height) (a s : MachineState) (c : ℕ → ℕ) (m : ℕ) :=
  Turn x h a s (heapBlocks h s c) (ordinary (heapBlocks h s c) m s)

theorem waiting (w : Seeking x A c L s s j) (held : Held a a s s) (fr : frame x s)
    (hi : j < h.count) (room : j = 1 ∨ endAt s j < limitAt s j)
    (l : Waiting s c j n) (r : Waiting s c j n) : minimal x h a s c (rank A c L s j) := by
  obtain ⟨u,run,mem,fu,num,pads,next,balance,cost⟩ := w.physicalDown hi room l r fr
  have quiet := (cursorStable (s := s) (u := u) (fun z _ => congrFun mem z)).quiet
  let B := heapBlocks h u c
  let M := rank A c L u (Lazy.source j n)
  have afterU : checkpoints x h a B (ordinary B M u) u :=
    ⟨held.quiet quiet quiet,_,_,.seek next,le_rfl,le_rfl⟩
  refine ⟨u,0,Lazy.tests j+12,run,.inr ⟨fu,num,pads,B,ordinary B M u,?_,?_,
    .inl ⟨afterU,?_⟩⟩⟩ <;> simp only [ordinary,B,M] <;> omega

def OnResume (x : Paid) (h : Height) (a : MachineState) : Prop :=
  ∀ {s b m}, Suspended x h s b m → Held a a s s → frame x s →
    Turn x h a s b (ordinary b m s)

structure Remaining (x : Paid) (h : Height) (a : MachineState) : Prop where
  resume : OnResume x h a
  tip : ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {s j},
    Seeking x A c L s s j → Held a a s s → frame x s → h.count ≤ j →
    endAt s j < limitAt s j → minimal x h a s c (rank A c L s j)
  paused : ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {s j n k},
    Seeking x A c L s s j → Held a a s s → frame x s → 1 < j → j < h.count →
    endAt s j < limitAt s j → Drawn c j n → k ≤ Lazy.count n → Paused A s j n k →
    minimal x h a s c (rank A c L s j)
  fresh : ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {s j n},
    NewRow x A c L s s j n → Held a a s s → frame x s →
    minimal x h a s c (rank A c L s j + suffix n 0)

theorem Remaining.localSeek (steps : Remaining x h a) (eq : h = height x.p) :
    LocalSeek x.h (frame x) (exitAt x) (checkpoints x h a) := by
  rintro B O s ⟨held,b,m,state,hb,ho⟩ fr _
  suffices Turn x h a s b (ordinary b m s) from this.raise hb ho
  cases state with
  | resume r => exact steps.resume r held fr
  | fresh row => exact steps.fresh row held fr
  | @seek A c L j node =>
    have lo := node.lo
    have size : 3 < h.count := by cases h <;> decide
    by_cases room : j = 1 ∨ endAt s j < limitAt s j
    · by_cases hi : j < h.count
      · cases node.rest j lo hi (by omega) with
        | idle l r => exact waiting node held fr hi room l r
        | paused deep draw seen l _ =>
          exact steps.paused node held fr deep hi (by omega) draw seen l
      · exact steps.tip node held fr (by omega) (by omega)
    · obtain ⟨v,run,out⟩ := node.physicalFull eq (by omega) (by omega) fr
      have := Reserve.floor A c L s j
      exact ⟨v,0,8,run,.inl ⟨out,Nat.zero_le _,by unfold ordinary; omega⟩⟩

#print axioms waiting
#print axioms Remaining.localSeek
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
