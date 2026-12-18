import Uniform2754ChainRepairCredit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paired
namespace Credit
variable {D : Finset Seed} {r : Run} {c : Credit}
def done (s : ℕ) (r : Run) (M : ℚ) :=
  if (r.atSlot 3).live then center (directMass r M)
  else gone (s+r.finalBit) (directMass r M)

theorem afterRun (v : r.valid) (l : r≠.dark) (stop : s+4≤36)
    (m : ∀ x∈D,Models (play x) w s r) {M : ℚ}
    (e : Sparse play blank D (s+r.finalBit) (directMass r M)) :
    holds w (s+4) D (done s r M) := by
  have j := Run.span v l
  unfold done
  split
  · rename_i key
    have y : r.finalBit=4 := by
      cases r <;> simp [Run.valid,Run.finalBit,Run.atSlot,Reentry.Event.live] at key v l ⊢ <;>
        split_ifs at * <;> first | contradiction | omega
    refine ⟨by rwa [y] at e,?_⟩
    intro x p
    exact (sameCenter (play x) w s 4).mp (by rw [←carry,(m x p).2 3 (by decide)];exact key)
  exact ⟨by omega,leftBlock m l v stop (by assumption) e⟩

theorem fromFree (v : r.valid) (l : r≠.dark) (stop : s+4≤36)
    (m : ∀ x∈D,Models (play x) w s r) : holds w (s+4) D (done s r (2^46)) :=
  afterRun v l stop m (directSource m l v (by omega))

theorem fromCenter {M : ℚ} (h : holds w s D (center M)) (v : r.valid)
    (l : r≠.dark) (stop : s+4≤36) (m : ∀ x∈D,Models (play x) w s r)
    (z : (r.atSlot 0).central=true) :
    holds w (s+4) D (done s r M) := by
  have y : r.first=0 := by
    cases r <;> simp [Run.first,Run.atSlot,Reentry.Event.central] at z ⊢ <;>
    split_ifs at z <;> first | contradiction | omega
  apply afterRun v l stop m
  apply paidAt m l v (by omega)
  rw [y,Nat.add_zero];exact h.1

theorem asPin (h : holds w s D c) (l : 26 ≤ s) (stop : s+4≤36)
    (g : c.hot=false) (t : Wide.Ticket) (e : ∀ a∈D,t.keeps s (play a) w) :
    holds w (s+4) D (pin s t (c.fee true)) := by
  refine ⟨l,le_rfl,?_,e⟩
  cases c with
  | fresh => exact freeClub (by omega) t.small e
  | center => contradiction
  | gone i m =>
    exact h.2.nextMark (i:=s+t.d.val) (n:=t.n) (h.1.trans (Nat.le_add_right _ _))
      (by omega) t.small (Subset.refl _) e
  | pin d u m =>
    exact Single.cross (n:=u.n) ⟨h.2.2.1,h.2.2.2⟩ (k:=s+t.d.val) (q:=t.n) (by have := h.2.1;omega)
      (by omega) t.small (Subset.refl _) e
#print axioms asPin
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

