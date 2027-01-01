import HeavySiteCollect2752
import HeavyPaidPrice2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
abbrev Turn := BandSites.Slot

def enumerate (S : Finset ℕ) : List Turn :=
  (List.finRange 44).filter (fun t => decide (t.val ∈ S))

theorem listed (S : Finset ℕ) (t : Turn) : t ∈ enumerate S ↔ t.val ∈ S := by
  simp [enumerate]

theorem strict (S : Finset ℕ) : (enumerate S).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  decide +kernel

variable (j : Turn) (a : Setting) (M : Fin 11 → Words.Mask)

def left := enumerate (Paid.before j.val a M)
def right := enumerate (Paid.afterSet j.val a M)
def line := left j a M ++ right j a M
def whole := left j a M ++ j :: right j a M

theorem on_left {t : Turn} (h : t ∈ left j a M) : t < j :=
  (mem_filter.mp ((listed _ t).mp h)).2

theorem on_right {t : Turn} (h : t ∈ right j a M) : j < t :=
  (mem_filter.mp ((listed _ t).mp h)).2

theorem line_order : (line j a M).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨strict _,strict _,fun _ h _ g =>
    lt_trans (on_left j a M h) (on_right j a M g)⟩

theorem whole_order : (whole j a M).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨strict _,List.pairwise_cons.mpr
    ⟨fun _ h => on_right j a M h,strict _⟩,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl|g
  · exact on_left j a M hx
  exact lt_trans (on_left j a M hx) (on_right j a M g)

theorem reversed : (whole j a M).reverse.Pairwise (· > ·) := by
  have aux (l : List Turn) (h : l.Pairwise (· < ·)) : l.reverse.Pairwise (· > ·) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨before,sorted⟩ := List.pairwise_cons.mp h
      rw [List.reverse_cons]
      refine List.pairwise_append.mpr ⟨ih sorted,by simp,?_⟩
      intro u hu v hv
      rw [List.mem_singleton] at hv
      subst v
      exact before u (List.mem_reverse.mp hu)
  exact aux _ (whole_order j a M)

theorem on_line (t : Turn) : t ∈ line j a M ↔ t.val ∈ Paid.dates j.val a M := by
  rw [line,left,right,List.mem_append,listed,listed,Paid.before,Paid.afterSet,mem_filter,mem_filter]
  constructor
  · exact fun h => h.elim And.left And.left
  intro h
  exact ((Paid.valid j.val a M h).2.lt_or_gt).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)

theorem skips : j ∉ line j a M :=
  fun h => (Paid.valid j.val a M ((on_line j a M j).mp h)).2 rfl

theorem unique : (line j a M).Nodup := by
  exact (line_order j a M).imp (fun h => ne_of_lt h)
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.listed
#print axioms MarkerTerms.Menus.strict
#print axioms MarkerTerms.Menus.on_left
#print axioms MarkerTerms.Menus.on_right
#print axioms MarkerTerms.Menus.line_order
#print axioms MarkerTerms.Menus.whole_order
#print axioms MarkerTerms.Menus.reversed
#print axioms MarkerTerms.Menus.on_line
#print axioms MarkerTerms.Menus.skips
#print axioms MarkerTerms.Menus.unique
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
