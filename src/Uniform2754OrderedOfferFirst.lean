import Uniform2754OrderedOfferTrace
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

variable {i : Fin n} {D : Finset Seed} {C : Account} {P : ℚ}
    {y : List (Record (Fin n))}

def enters (w : Contacts.Path) (D : Finset Seed) (s g : ℕ) (m : Masks)
    (X : Tracks n) (z : Lanes n) (i : Fin n) (bs : List ℕ) (us : Atlas (Fin n)) (C : Account) :=
  ready w s D C ∧ program s C (script g i m (X i) C bs us) ∧
    (∀ y ∈ D, reads (play y) w s (script g i m (X i) C bs us)) ∧
    ((process s C (script g i m (X i) C bs us)).hot=true ↔ z i=.centered)

theorem startRun (nn : 0 ≤ P) (valid : (X i s).valid) (act : X i s ≠ .dark)
    (endAt : ((X i s).atSlot 3).live = true ↔ backward g m X z bs us i=.centered)
    (entry : enters w D (s+4) g m X z i bs us (.ordinary (Credit.done s (X i s) P))) :
    pending w D g m X z i (s::bs) (y::us) P := by
  rw [pending]
  left
  refine ⟨_,D.card,le_rfl,entry.1,entry.2.1,entry.2.2.1,entry.2.2.2,?_⟩
  simp only [oneRate,if_neg act]
  exact runAfter nn valid act endAt

theorem startMark {u : Visit} {vs : List Visit} (nn : 0 ≤ P) (off : X i s=.dark)
    (row : readRow g s i (m s) y=u::vs) (time : u.block=s)
    (entry : enters w D (s+4) g m X z i bs us (.marked u P)) :
    pending w D g m X z i (s::bs) (y::us) P := by
  rw [pending]
  left
  refine ⟨_,D.card,le_rfl,entry.1,entry.2.1,entry.2.2.1,entry.2.2.2,?_⟩
  simp only [oneRate,off,if_true,row]
  exact markAfter nn time

theorem deferUse (off : X i s=.dark) (row : readRow g s i (m s) y=[])
    (tail : pending w D g m X z i bs us P) :
    pending w D g m X z i (s::bs) (y::us) P := by
  rw [pending]
  right
  simpa only [oneRate,off,row,if_true,mul_one] using tail
#print axioms startRun
#print axioms startMark
#print axioms deferUse
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
