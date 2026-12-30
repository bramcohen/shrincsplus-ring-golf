import Uniform2752InteriorHistoryFirst
import Uniform2752InteriorHistoryFiber
import Uniform2752InteriorHistoryProgram

/-! The scaled schedule comparison for a single selected case. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur Bands.Boundary
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open _root_.Alias29.Digest (Ticket)

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {f : Kernel}

def Blocks (F : Family k q) (c : Case) (g : Program State) : Prop :=
  ∀ u : Program.Trace State 11,
    ∃ (Ω : Type) (_ : Fintype Ω) (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i))
      (code : Desc k q → Bucket q → Ticket → Ω) (block : Ω → ∀ i, B i)
      (w : ∀ i, B i → ℚ),
      (∀ i t, 0 ≤ w i t) ∧
      (∀ i, ∑ t, w i t ≤ rowWeight u g i) ∧
      (∀ z, ∑ j with block j = z, portion F c u code j ≤
        (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i))

variable {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}

theorem Blocks.full {n : ℕ} (h : Blocks F c (program n q G w))
    (pos : ∀ a b, 0 ≤ G a b) : FullPayment F c (program n q G w) := by
  intro u
  obtain ⟨Ω,fo,B,fb,code,block,t,ht,localBound,grouped⟩ := h u
  refine fiber_payment F c u _ code block t ht localBound ?_ grouped
  apply mul_nonneg
  · simp only [program,initial]
    split <;> positivity
  · simp only [program,terminal]
    split
    · exact mul_nonneg (pos _ _) (by positivity)
    · exact le_rfl

def handoff : ℚ := 257 / 256

theorem schedule_bound {p : Inputs} {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ}
    (i : Fin 11) (n : ℕ) (h : Ends n q p G) (hq : q ≤ 28) (pos : ∀ a b, 0 ≤ G a b)
    (fit : EntryFit p.den p.blocks phys) (mix : MixFit p.front p.blocks H)
    (w0 : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (blocks : Blocks F c (program n q G w))
    (first : ∀ s, PhysicalDate phys H p (scaled (program n q G w) i handoff) addr i.val s)
    (other : ∀ b, b < 11 → b ≠ i.val → ∀ s, PhysicalDate phys H p (program n q G w) addr b s)
    (recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial)
    (ev : p.roundedValue = some (f k q c (previous k q c))) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ handoff * kernelCost f k q c := by
  have hr : 0 < handoff := by norm_num [handoff]
  refine scaled_bound i handoff (program n q G w) hr rfl (blocks.full pos) h.blocks
    (program_checked (w := (scaled (program n q G w) i handoff).w) h hq (pos 0 0) fit mix ?_ ?_)
    recur ev
  · intro b s x hb
    change 0 ≤ w b s x / (if b = i.val then handoff else 1)
    exact div_nonneg (w0 b s x hb) (by split <;> first | exact hr.le | exact zero_le_one)
  · intro b hb s
    by_cases e : b = i.val
    · subst b
      exact first s
    · exact scaled_other e (other b hb e s)

#print axioms Blocks.full
#print axioms schedule_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
