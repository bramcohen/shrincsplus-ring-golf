import Uniform2754HighSourceOrbitFirstRoleCell
import Uniform2754HighSourceOrbitFirstRolePlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
def framed (k : Fin 3) (r : Ticket) (j : ℕ) (i : Fin 63) (y : ℤ)
    (xs : Demand n) (x : Ticket) (b : Bucket n) :=
  firstFrame k x j = firstFrame k r j ∧ incident n j i k x y xs b

theorem windowBill {q : ℚ} (hq : 1≤q) (w : WindowPlan j i)
    (P : Ticket → Bucket n → Prop)
    (shapeOk : ∀ x b,P x b → framed k r j i y xs x b) :
    q^(need n (j+12) w.depth w.width)*avg (fun x => probability (P x)) ≤
    ∑ s∈(slotsHere w.width w.depth).powerset, factor q w.width w.depth s *
      avg (fun x => probability (fun b => P x b ∧
        licensed (adjusted j i k r y w) (Event.tapes k b) (j+12) w.width s)) := by
  simp_rw [←Return.avgMultiple,←averageSum]
  apply avgMono
  intro x
  apply billExpand hq k (P x)
  intro b e
  obtain ⟨frame,v,_⟩ := shapeOk x b e
  unfold adjusted
  rw [←frame]
  exact central w.left w.inside w.right w.time w.space v

theorem terminalBill {q : ℚ} (hq : 1≤q) (w : WindowPlan j i) (cut : j+12≤36)
    (P : Ticket → Bucket n → Prop)
    (shapeOk : ∀ x b,P x b → framed k r j i y xs x b)
    {I : Finset Spot → Type} (U : ∀ s,Finset (I s))
    (C : ∀ s,I s → Cell n k (j+12))
    (cov : ∀ s⊆slotsHere w.width w.depth, ∀ x b,P x b →
      licensed (adjusted j i k r y w) (Event.tapes k b) (j+12) w.width s →
      ∃ d∈U s,(C s d).row (adjusted j i k r y w) w.width x b) :
    q^(need n (j+12) w.depth w.width)*avg (fun x => probability (P x)) ≤
    ∑ s∈(slotsHere w.width w.depth).powerset, factor q w.width w.depth s *
      ∑ d∈U s,(C s d).cost (adjusted j i k r y w) w.width := by
  refine (windowBill hq w P shapeOk).trans (sum_le_sum fun s u => ?_)
  apply mul_le_mul_of_nonneg_left _ (factorNN hq _ _ _)
  exact Cell.union cut (U s) (C s) _ (fun x b h => cov s (mem_powerset.mp u) x b h.1 h.2)
#print axioms terminalBill
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
