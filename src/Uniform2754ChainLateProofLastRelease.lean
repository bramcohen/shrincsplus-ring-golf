import Uniform2754ChainLateProofRestartSite
import Uniform2754ChainLateProofTraceCenter

/-! Each logged use has a required site at the preceding date. A lane
released in the final eight dates cannot make another such visit. -/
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
variable {i : Fin n} {t : ℕ}

theorem loggedDistance (plan : admissibleStops k x y a r) {u : ℕ} (log : Logged a i u) :
    distant ((Event.path k x).site (u-1)) ((Event.path k (y i)).site (u-1)) 1023 := by
  cases log with
  | single d b e =>
    have obs := plan.1 d
    rw [e,positiveAt] at obs
    rw [Nat.add_sub_cancel]
    rcases directFixed obs.1 with eq | eq
    · rw [eq]
      have zero (s : Site) : forward s s = 0 := by unfold forward; omega
      exact ⟨by decide,.inl (zero _),.inl (zero _)⟩
    · rw [eq]
      have h := alternateFar ((Event.path k x).site d.val) (!((Event.path k x).dir d.val))
      unfold distant at h ⊢
      omega
  | double d p b e own =>
    subst i
    have obs := plan.1 d
    rw [e,positiveAt] at obs
    change distant ((Event.path k x).site (d.val+1))
      ((Event.path k (y (p b))).site (d.val+1)) 1023
    rw [pairFixed (obs b).1 (obs b).2]
    have h := pairFar (Event.path k x) d.val b
    unfold distant at h ⊢
    split at h <;> omega

theorem lastRelease (plan : admissibleStops k x y a r)
    (seen : reached k x (y i) a i t) (ht : t ≤ j+1) (late : j < t+8)
    (away : ¬together k x (y i) t) {m : ℕ} (pos : 0 < m) (bound : m ≤ 4)
    (offset : offsetAt (Event.path k x) (Event.path k (y i)) t m) :
    r i = t := by
  have le := (lastReached (plan.2.2 i)).2 t ht seen
  by_contra ne
  have more : t < anchor a i := by
    by_contra! early
    exact away ((plan.2.2 i).2.2.1 t early (by omega))
  obtain ⟨hit,_,top⟩ := anchorSpec a i
  rcases hit with h | log
  · omega
  have dist := loggedDistance plan log
  have reach := ageRequired (by omega : t ≤ anchor a i - 1) pos offset dist
  have minAge := (agePrice (.inr (.inr rfl) : rangeCase 1023) pos bound reach).1.1
  omega

#print axioms loggedDistance
#print axioms lastRelease
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
