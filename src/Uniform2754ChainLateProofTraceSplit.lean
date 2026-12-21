import Uniform2754ChainLateProofTracePending

/-! Split a restart into the pending lanes and at most one fresh direct lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def pending (a : Schedule n j) (t : ℕ) := univ.filter (pendingAt a t)

def fresh (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  restart k x y a t \ pending a t

theorem pending_mem {t : ℕ} {i : Fin n} :
    i ∈ pending a t ↔ pendingAt a t i := by
  simp only [pending,mem_filter,mem_univ,true_and]

theorem pending_eq (d : Fin j) {p : Bool → Fin n} (hp : a d = .inr p) :
    pending a (d.val+1) = {p false,p true} := by
  ext i
  rw [pending_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨e,he,q,hq,b,rfl⟩
    have eq : e = d := Fin.ext (Nat.succ.inj he)
    subst e
    have same := Sum.inr.inj (hq.symm.trans hp)
    subst q
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨d,rfl,p,hp,false,rfl⟩
    · exact ⟨d,rfl,p,hp,true,rfl⟩

theorem pending_subset (plan : admissibleStops k x y a r) (t : ℕ) :
    pending a t ⊆ restart k x y a t :=
  fun i hi => (restartCases plan t i).mpr (.inr (pending_mem.mp hi))

theorem pending_count (plan : admissibleStops k x y a r) (t : ℕ) :
    (pending a t).card = if 1 < (restart k x y a t).card then 2 else 0 := by
  split
  next big =>
    obtain ⟨d,rfl,p,hp⟩ := (pending_iff plan t).mp big
    rw [pending_eq d hp,card_insert_of_notMem,card_singleton]
    simpa only [mem_singleton] using (pairRestart plan d hp).1
  next small =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨d,e,p,hp,_⟩ := pending_mem.mp hi
    exact small ((pending_iff plan t).mpr ⟨d,e,p,hp⟩)

theorem fresh_direct (plan : admissibleStops k x y a r) {t : ℕ} {i : Fin n}
    (hi : i ∈ fresh k x y a t) : directAt a t i := by
  obtain ⟨hit,out⟩ := mem_sdiff.mp hi
  exact ((restartCases plan t i).mp hit).resolve_right (fun h => out (pending_mem.mpr h)) |>.1

theorem fresh_count (plan : admissibleStops k x y a r) (t : ℕ) :
    (fresh k x y a t).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi l hl
  exact directUnique (fresh_direct plan hi) (fresh_direct plan hl)

theorem restart_count (plan : admissibleStops k x y a r) (t : ℕ) :
    (restart k x y a t).card = (pending a t).card + (fresh k x y a t).card := by
  rw [fresh,card_sdiff_of_subset (pending_subset plan t),
    Nat.add_sub_of_le (card_le_card (pending_subset plan t))]

#print axioms pending_count
#print axioms fresh_count
#print axioms restart_count
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
