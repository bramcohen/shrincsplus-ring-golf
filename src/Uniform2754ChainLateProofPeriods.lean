import Uniform2754ChainLateProofRunCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def period (r : Fin n → ℕ) (l u : ℕ) :=
  univ.filter fun i => l < r i ∧ r i ≤ u

def runProfile (j : ℕ) (r : Fin n → ℕ) (s : Finset (Fin n)) :=
  let b := j-j%4
  let w := (period r b (j+1)).card
  let X := period r (b-4) b
  let Y := period r (b-8) (b-4)
  let Z := period r (b-12) (b-8)
  packed n (w+X.card+Y.card+if j%4<2 then Z.card else 0)
    ((if w>0 then 1 else 0)+(s ∩ X).card+(s ∩ Y).card)
    (if j%4=0 then (s ∩ Z).card else 0)

variable {v : Population k n j x} {b : Bucket n}
theorem periodWindow (g : generated v b) (l u : ℕ) (hu : u ≤ j) :
    window v l u = period v.r l u := by
  obtain ⟨_,a,f,s,_,_,rfl⟩ := g
  ext i
  change i ∈ (univ.filter fun w => (s w).status = 2).filter
    (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ u) ↔
      i ∈ univ.filter (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ u)
  simp only [mem_filter,mem_univ,true_and]
  cases s i <;> simp [Exit.status,Exit.stopAt] <;> omega

theorem currentPeriod (g : generated v b) (l : ℕ) (hl : l ≤ j) :
    v.C ∪ window v l (j+1) = period v.r l (j+1) := by
  obtain ⟨_,a,f,s,_,_,rfl⟩ := g
  ext i
  rw [mem_union]
  change (i ∈ univ.filter (fun w => (s w).status = 1) ∨
    i ∈ (univ.filter fun w => (s w).status = 2).filter
      (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ j+1)) ↔
    i ∈ univ.filter (fun w => l < (s w).stopAt ∧ (s w).stopAt ≤ j+1)
  simp only [mem_filter,mem_univ,true_and]
  cases s i <;> simp [Exit.status,Exit.stopAt] <;> omega

theorem keptPeriod (g : generated v b) (l u : ℕ) (hu : u ≤ j) :
    (exactSnapshot v).keep ∩ oddGap v l u =
      (exactSnapshot v).keep ∩ period v.r l u := by
  rw [← periodWindow g l u hu]
  ext i
  simp only [mem_inter,oddGap,mem_filter]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · intro h
    have e : i ∈ extras v := (premiumSelection v).choose_spec.1 h.1
    exact ⟨h.1,h.2,(mem_filter.mp e).2⟩

theorem labelByPeriod (g : generated v b) :
    (exactSnapshot v).profile = runProfile j v.r (exactSnapshot v).keep := by
  unfold Snapshot.profile runProfile
  dsimp only
  rw [← currentPeriod g _ (Nat.sub_le j (j%4)),
    ← keptPeriod g (j-j%4-4) (j-j%4) (by omega),
    ← keptPeriod g (j-j%4-8) (j-j%4-4) (by omega),
    ← keptPeriod g (j-j%4-12) (j-j%4-8) (by omega),
    ← periodWindow g (j-j%4-4) (j-j%4) (by omega),
    ← periodWindow g (j-j%4-8) (j-j%4-4) (by omega),
    ← periodWindow g (j-j%4-12) (j-j%4-8) (by omega)]
  rfl

#print axioms labelByPeriod
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
