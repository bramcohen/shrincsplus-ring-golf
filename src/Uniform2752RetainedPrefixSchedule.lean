import Uniform2752RetainedPrefixRelease
import Uniform2752RetainedPrefixTrace
import Uniform2752RetainedPrefixRun
import Uniform2752RetainedPrefixPositive

/-! Reduce the physical count to a static matching sum. Only
prefixes of original records require local estimates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X] {n q u : ℕ}
    (hw : u ≤ 2049) (o : Fin u) (B : Finset (Fin q)) (tape : I → Fin q → Tape45 u)
    (a : Fin n → Request I (Fin q) X) (D : Finset I)
    (date site : X → ℕ)

def quoted (v : Request I (Fin q) X) (s : Ledger I (Fin q) X) (l : Fin q) :=
  v.localFee s l + (s.1.val l).elim 0 v.extra

theorem schedule_matching (width : 2 ≤ u)
    (stamp : X → ℕ) (time : ∀ t, stamp (a t).key = t.val)
    (same : ∀ i ∈ D, ∀ l, (tape i l).1 = o ↔ l ∈ B)
    (recover : ∀ i ∈ D, ∀ j ∈ D, tape i = tape j →
      (∀ t, (a t).pick i = (a t).pick j) → i = j)
    (step : ∀ t : Fin n, ∀ i ∈ D, let l := (a t).pick i
      let s := seen a D t.val i
      let d := release date site (initial o B) s l
      (∑ j, (a t).localFee s j) ≤ (a t).base ∧
      ∀ E F : Finset (Tape45 u), F ⊆ E →
        (∀ y ∈ F, ∃ j ∈ D, (a t).pick j = l ∧ tape j l = y) →
        ∀ M, tapeBound hw o B l d E M →
          tapeBound hw o B l (.released (date (a t).key) (site (a t).key)) F
            (M * quoted (a t) s l)) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤
      share u q B.card * matchTotal (fun t => (a t).record.contact) univ := by
  let _ : Fintype (Donor.History (Fin q) X) := by
    unfold Donor.History
    infer_instance
  refine record_matching hw width o B tape (fun t => (a t).record)
    (Donor.History.blank,D) univ D same ?_ (request_reachable a stamp D time)
  refine trace_of_steps hw o B tape _ (fun t => (a t).pick) (fun t => date (a t).key)
    (fun t => site (a t).key) (seen a D)
    (fun t i => release date site (initial o B) (seen a D t i)) _ _ _
    (fun i _ => ⟨rfl,release_start a D date site _ i⟩)
    (fun t i _ => ⟨seen_step a D t i,release_step a D date site _ stamp time t i⟩) ?_ recover
  intro t i hi
  obtain ⟨h,pay⟩ := step t i hi
  dsimp only
  rw [Request.charge _ _ _ h]
  refine ⟨?_,pay⟩
  let prev := fun k => release date site (initial o B) (seen a D k i)
  have next (r : Fin n) : prev (r.val+1) =
      Function.update (prev r.val) ((a r).pick i)
        (.released (date (a r).key) (site (a r).key)) :=
    release_step a D date site _ stamp time r i
  refine charge_ne hw o B width (tape i) (same i hi) (fun r => (a r).pick i)
    prev (fun r => quoted (a r) (seen a D r.val i) ((a r).pick i))
    (release_start a D date site _ i) ?_ ?_ t
  · intro r l ne
    rw [next,Function.update_of_ne ne]
  intro r
  dsimp only
  rw [next,Function.update_self]
  refine (step r i hi).2 _ _ (Subset.refl _) ?_
  intro y hy
  exact ⟨i,hi,rfl,(mem_singleton.mp hy).symm⟩

#print axioms schedule_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
