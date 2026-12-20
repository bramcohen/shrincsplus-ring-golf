import Uniform2754OrdinaryHistoryWindow
import Uniform2754HighSourceOrderedEventPairs

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

theorem opposite {x y : Fin 2049} {b c : Bool} (hne : x ≠ y)
    (he : step x b = step y c) : b = !c := by
  have h : b ≠ c := by
    intro e
    subst c
    exact hne (EventObl.step_inj b he)
  cases b <;> cases c <;> first | rfl | exact False.elim (h rfl)

theorem read_inj (f : FrameOf) (x y : Contacts.Path) (a n : ℕ) (arrive : Bool)
    (hc : encode n (turned f x a n) = encode n (turned f y a n))
    (he : arrive = true → x.dir (a+n) = y.dir (a+n)) :
    read x a (n+arrive.toNat) = read y a (n+arrive.toNat) := by
  have ht := faithful n hc
  funext i
  change x.dir (a+i.val) = y.dir (a+i.val)
  by_cases hl : i.val < n
  · have hh := congrArg f.turnBit (congrFun ht ⟨i.val,hl⟩)
    simpa only [turned,unturn] using hh
  have hu := i.isLt
  have ha : arrive = true := by
    cases arrive
    · simp only [Bool.toNat_false,Nat.add_zero] at hu
      exact False.elim (hl hu)
    rfl
  have hi : i.val = n := by subst arrive; simp at hu; omega
  rw [hi]
  exact he ha

#print axioms read_inj
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
