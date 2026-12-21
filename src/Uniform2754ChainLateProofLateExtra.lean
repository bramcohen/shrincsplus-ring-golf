import Uniform2754ChainLateProofLastRelease
import Uniform2754ChainLateProofFaceFee

/-! Every extra in the last eight dates is a terminal extra. -/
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

theorem reachedFace (plan : admissibleStops k x y a r) (hit : reached k x (y i) a i t)
    (pos : 0 < t) (off : ¬together k x (y i) t) :
    ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ face k x (y i) j t d := by
  have direct (l : ℕ) (u : Bool) (e : directObservation (Event.path k x) (Event.path k (y i)) l u) :
      ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ face k x (y i) j (l+1) d := by
    have h := directSite _ _ l j u e
    obtain ⟨lo,hi,_⟩ := directCheck (!((Event.path k x).dir j))
      ((Event.path k x).dir l) ((Event.path k (y i)).dir l) u
    exact ⟨_,(by decide : (-4:ℤ) ≤ -2).trans lo,hi.trans (by decide),h⟩
  cases t with
  | zero => omega
  | succ l =>
    rw [reached] at hit
    rcases hit with ⟨_,same⟩ | log
    · apply direct l true
      change (Event.path k (y i)).site (l+1) = Sibling (Event.path k x) l
      unfold together at same off
      rw [Path.follows,Path.follows,same] at off
      rw [Path.follows,same,Sibling]
      cases h : (Event.path k x).dir l <;> cases g : (Event.path k (y i)).dir l <;>
        simp [h,g] at off ⊢
    · generalize l+1 = m at log
      cases log with
      | single d u e =>
        have obs := plan.1 d
        rw [e,positiveAt] at obs
        exact direct d.val u obs.1
      | double d p b e own =>
        subst i
        have obs := plan.1 d
        rw [e,positiveAt] at obs
        obtain ⟨lo,hi,_⟩ := gapCheck (!((Event.path k x).dir j))
          ((Event.path k x).dir d.val) b ((Event.path k x).dir (d.val+1))
          ((Event.path k (y (p b))).dir (d.val+1))
        exact ⟨_,lo,hi,pairSite _ _ _ _ _ (obs b).1 (obs b).2⟩

theorem extraStops (plan : admissibleStops k x y a r) (hit : reached k x (y i) a i t)
    (hi : t ≤ j+1) (late : j < t+8) (extra : 1 < rawFactor k x (y i) j t) :
    r i = t := by
  have no : ¬(t = 0 ∨ together k x (y i) t) := by
    intro e
    rw [rawFactor,if_pos e] at extra
    exact lt_irrefl _ extra
  obtain ⟨pos,off⟩ := not_or.mp no
  obtain ⟨d,l,u,h⟩ := reachedFace plan hit (Nat.pos_of_ne_zero pos) off
  have ne : d ≠ 0 := fun e => off ((faceCenter l u h).mpr e)
  exact lastRelease plan hit hi late off (Int.natAbs_pos.mpr ne) (by omega) (faceOffset l u h)

#print axioms extraStops
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
