import Uniform2754CompleteRenew
import Uniform2754CompleteEnlarge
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

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {s t : ℕ} {a b w v : Contacts.Path} {z : Site}

def Translated (s : ℕ) (z : Site) (a b : Contacts.Path) :=
  ∀ t, s ≤ t → copies a b z s t

theorem translate (start : b.site s = AnyCut.normal z s s (a.site s))
    (dir : ∀ t, s ≤ t → b.dir t = a.dir t) : Translated s z a b := by
  intro t ht
  refine ⟨?_,dir t ht⟩
  induction t,ht using Nat.le_induction with
  | base => exact start
  | succ t l ih => rw [Contacts.Path.follows,Contacts.Path.follows a,ih,dir t l,normalStep _ l]

theorem Translated.reads (h : Translated s z a b) (w' : Translated s z w v)
    {c : Account} {xs : List Act} (ht : s ≤ t) (p : program t c xs)
    (q : Account.reads a w t xs) : Account.reads b v t xs := by
  induction xs generalizing t c with
  | nil => exact q
  | cons x xs ih =>
    rw [program] at p
    rw [Account.reads] at q ⊢
    refine ⟨?_,ih (by omega : s ≤ t+4) p.2.2 q.2⟩
    have m := q.1
    cases x with
    | idle => exact m
    | direct r _ =>
      refine ⟨m.1,?_⟩
      intro i
      unfold Reentry.slot
      have l : s ≤ t+i := by omega
      rw [copies.event l (h _ l) (w' _ l)]
      exact m.2 i
    | ticket u _ =>
      have e : u.block = t := p.2.1.2.1
      have l : s ≤ u.block+u.slot.val := by omega
      have move (i j : ℕ) :=
        copies.group (a:=a) (a':=b) (j:=i) (n:=j) l (w' _ l)
          (h (u.block+u.slot.val+1+i) (by omega)).1
      change u.holds a w at m
      change u.holds b v
      exact Or.imp (move _ _) (And.imp_right (move _ _)) m

#print axioms Translated.reads
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
