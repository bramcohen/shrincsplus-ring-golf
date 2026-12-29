import Uniform2752ReaderJointMean
import ReaderDestinationMatch2752

/-! Supply PreservesInstalled for a single shared reader tape.
Inactive placements may keep the installed sample pointwise. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open Alias29.U2752.Coupled ShrincsGolfCandidate.CodeW
open _root_.Uniform2752.Machine.Completion (PreservesInstalled)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {q : ℕ} {A B I J : Type} (h : 4 ≤ q)

structure ExchangePlan (B : Type) (C : Tape q → Type) where
  P : Type
  [fin : Fintype P]
  N : P → Finset ShrincsGolf.Query
  S : ∀ p, Tape 4 → Adaptive (A := BitVec 256) (N p) (q-4)
  bg : P → ShrincsGolf.Query → BitVec 256
  read : P → Tape 4 → (ShrincsGolf.Query → BitVec 256) → B
  index : ∀ d, C d ≃ Assignments N

attribute [instance] ExchangePlan.fin

def Matched {C : Tape q → Type} (x y : ∀ d, C d → B) : Prop :=
  (∀ d c, y d c = x d c) ∨ ∃ p : ExchangePlan B C,
    (∀ d c, x d c = initialSample h p.N p.bg p.read d (p.index d c)) ∧
    (∀ d c, y d c = finalSample h p.N p.S p.bg p.read d (p.index d c))

theorem preserves_installed [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (C : (I × Tape q) × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ e j, C (e,j) → A) (install : J → A → B)
    (y : ∀ e j, C (e,j) → B)
    (localMatch : ∀ i j, Matched h (C := fun d => C ((i,d),j))
      (fun d c => install j (x (i,d) j c)) (fun d c => y (i,d) j c)) :
    PreservesInstalled C x install y := by
  intro j f _
  rw [umean_prod, umean_prod]
  refine umean_congr fun i => ?_
  rcases localMatch i j with same | ⟨p, before, after⟩
  · exact umean_congr fun d => umean_congr fun c => congrArg f (same d c)
  · exact matched_mean h p.N p.S p.bg p.read (fun d => C ((i,d),j)) p.index
      (fun d c => install j (x (i,d) j c)) (fun d c => y (i,d) j c) before after f

end
end Uniform2754.Compiler.Tape.ReaderService.Panel
