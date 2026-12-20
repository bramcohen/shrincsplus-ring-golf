import Uniform2754IncompleteSampleDates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}

namespace Plan
variable (P : Plan k i x b) {y : Bucket n}

/-- A central lane is followed through the next turn. On a missed date that
turn stays central and its digit loses the direct comparison. -/
theorem staysOnMiss (hy : history P.box y) {a : Fin n} {t : ℕ} (ht : t ≤ i)
    (miss : missed k x b t)
    (live : observed (centered k x y a) (logged P.action a) t ∧ centered k x y a t) :
    centered k x y a (t+1) ∧ Event.digits (y a) t < Event.digits x t := by
  have h := (P.replayDates hy a t (by omega)).mp live.1
  have center := (P.centersAgree hy a (P.keeps ⟨by omega,h⟩)).mp live.2
  have le := P.keeps (a:=a) (s:=t+1) ⟨by omega,Or.inl ⟨h,center⟩⟩
  obtain ⟨site,digits⟩ := P.kept hy (by omega : 0 < P.stop a)
  unfold centered at center ⊢
  have dir : (Event.path k (b a)).dir t = (Event.path k x).dir t := by
    by_contra ne
    apply miss
    left
    refine ⟨a,?_⟩
    change (Event.path k (b a)).site (t+1) = Sibling (Event.path k x) t
    unfold Sibling
    rw [Path.follows,center]
    have flip : (Event.path k (b a)).dir t = !(Event.path k x).dir t := by
      cases e : (Event.path k (b a)).dir t <;> cases f : (Event.path k x).dir t <;>
        simp_all
    rw [flip]
  constructor
  · rw [site _ le,Path.follows,Path.follows,center,dir]
  rw [digits t ht]
  refine lt_of_not_ge fun ge => miss (Or.inr ⟨a,?_,ge⟩)
  change Sibling (Event.path k (b a)) t = _
  unfold Sibling
  rw [center,dir]

#print axioms staysOnMiss
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
