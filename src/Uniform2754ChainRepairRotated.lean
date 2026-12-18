import Uniform2754ChainRepairCross
import Uniform2754ChainRepairShuffle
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
def same44 (a w : Contacts.Path) :=
  (∀ t,t≤44 → a.site t=w.site t) ∧ (∀ t,t<44 → a.dir t=w.dir t)

theorem sameSeed (x : Seed) (b : Pair) : same44 (play (rotate x b)) (play x) :=
  ⟨fun _ h => swapSite _ _ _ h,fun _ h => swapBit _ _ h⟩

theorem sameGoal (t : Tape) (b : Pair) (h : B≤44) :
    same44 (goal B (swapEnds t b)) (goal B t) := by
  unfold goal
  rw [swapBack _ _ _ h]
  exact ⟨fun _ h => swapSite _ _ _ h,fun _ h => swapBit _ _ h⟩

variable {x y : Contacts.Path}
theorem same44.frame (h : same44 x y) (l : s<44) :
    Reentry.Partial.frame x s=Reentry.Partial.frame y s := by
  rw [Reentry.Partial.frame,Reentry.Partial.frame,Sibling,Sibling,h.1 _ l.le,h.2 _ l]

theorem same44.keeps (l : s≤32) (t : Wide.Ticket) (u : same44 x y) (v : same44 a w) :
    t.keeps s x a ↔ t.keeps s y w := by
  have lt := t.small
  unfold Wide.Ticket.keeps inGroup
  rw [v.frame (by omega : s+t.d.val<44),u.1 (s+t.d.val+1+t.j) (by omega)]

theorem same44.events (l : s<44) (u : same44 x y) (v : same44 a w) :
    Reentry.event x a s=Reentry.event y w s := by
  rw [Reentry.event,Reentry.event,u.1 _ l.le,u.2 _ l,v.1 _ l.le,v.2 _ l]

theorem same44.models {r : Run} (l : s≤40) (u : same44 x y) (v : same44 a w) :
    Models x a s r ↔ Models y w s r := by
  unfold Models slot
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun e => ?_
  rw [same44.events (by omega) u v]

theorem same44.test {A : Finset (Fin n)} {Y : Wide.Repair.Offer (Fin n)}
    {r : Fin n → Run} {i : Fin n} {p q : Seed} (l : s≤32)
    (u : same44 (play p) (play q)) (v : same44 a w) :
    gate a s A Y r i p ↔ gate w s A Y r i q := by
  unfold gate
  simp only [same44.models (by omega : s≤40) u v,same44.keeps l _ u v]

theorem stableGate {S : Fin n → Finset Seed} (h : ∀ i,stable (S i))
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (r : Fin n → Run) (l : s≤32)
    (i : Fin n) : stable (sieve S (gate w s A Y r) i) := by
  intro x m b
  obtain ⟨d,e⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨h i _ d b,(same44.test l (sameSeed x b)
    (show same44 w w from ⟨fun _ _ => rfl,fun _ _ => rfl⟩)).mpr e⟩
#print axioms stableGate
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

