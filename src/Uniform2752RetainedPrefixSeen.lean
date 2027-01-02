import Uniform2752RetainedPrefixLedger

/-! Compute the ledger at any prefix of the fixed order. A stored
source is the latest earlier request for this label, and the second
component is exactly the class of unrejected rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {I L X : Type} [Fintype L] [DecidableEq L] [DecidableEq X] {n : ℕ}
    (a : Fin n → Request I L X) (D : Finset I)

def seen : ℕ → I → Ledger I L X
  | 0, _ => (Donor.History.blank,D)
  | t+1, i =>
    if ht : t < n then
      let v := a ⟨t,ht⟩
      v.record.next (seen t i) (v.pick i)
    else seen t i

theorem seen_step (t : Fin n) (i : I) :
    seen a D (t.val+1) i = (a t).record.next (seen a D t.val i) ((a t).pick i) := by
  rw [seen,dif_pos t.isLt]

theorem seen_mem (t : ℕ) (i j : I) :
    j ∈ (seen a D t i).2 ↔ j ∈ D ∧ ∀ r : Fin n, r.val < t → (a r).pick j = (a r).pick i := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    rw [seen]
    split
    next h =>
      simp only [Request.record,mem_filter,ih]
      refine ⟨fun e => ⟨e.1.1,fun r hr => ?_⟩,fun e =>
        ⟨⟨e.1,fun r hr => e.2 r (by omega)⟩,e.2 ⟨t,h⟩ (by simp)⟩⟩
      by_cases lt : r.val < t
      · exact e.1.2 r lt
      rw [show r = ⟨t,h⟩ from Fin.ext (by simp; omega)]
      exact e.2
    next h =>
      rw [ih]
      exact and_congr_right fun _ => forall_congr' fun r =>
        imp_congr_left (by omega)

theorem seen_self (t : ℕ) (i : I) (hi : i ∈ D) : i ∈ (seen a D t i).2 :=
  (seen_mem a D t i i).mpr ⟨hi,fun _ _ => rfl⟩

theorem seen_source (t : ℕ) (i : I) (l : L) (x : X)
    (src : (seen a D t i).1.val l = some x) :
    ∃ r : Fin n, r.val < t ∧ (a r).key = x ∧ (a r).pick i = l ∧
      ∀ z : Fin n, r < z → z.val < t → (a z).pick i ≠ l := by
  induction t with
  | zero => simp [seen,Donor.History.blank] at src
  | succ t ih =>
    rw [seen] at src
    by_cases h : t < n
    · let z : Fin n := ⟨t,h⟩
      rw [dif_pos h] at src
      change ((seen a D t i).1.update ((a z).pick i) (a z).key).val l = some x at src
      by_cases eq : (a z).pick i = l
      · rw [eq] at src
        have same : (a z).key = x := by simpa [Donor.History.update] using src
        exact ⟨z,by simp [z],same,eq,fun y hy ht => by simp [z,Fin.lt_def] at hy; omega⟩
      simp only [Donor.History.update,if_neg (Ne.symm eq)] at src
      split at src
      · contradiction
      obtain ⟨r,hr,hk,hl,late⟩ := ih src
      refine ⟨r,by omega,hk,hl,fun y hy ht => ?_⟩
      by_cases e : y = z
      · exact e.symm ▸ eq
      exact late y hy (by have hne : y.val ≠ t := fun h => e (Fin.ext h); omega)
    rw [dif_neg h] at src
    obtain ⟨r,hr,hk,hl,late⟩ := ih src
    exact ⟨r,by omega,hk,hl,fun y hy _ => late y hy (by omega)⟩

#print axioms seen_mem
#print axioms seen_source
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
