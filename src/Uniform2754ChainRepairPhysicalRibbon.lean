import Uniform2754ChainRepairPhysicalChartCount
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

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}
variable {x : Chart n} {U : Finset (Bin n)}

def Chart.real (g q f s : ℕ) (M : Policies) (z : Lanes n) (x : Chart n) :=
  ∃ b : Bin n,b.available g q f s M z ∧ chart g s b=x

def Chart.new (z : Lanes n) (x : Chart n) := find z .a ∩ participants x.run

theorem fresh_size (h : x.real g q f s M z) : x.new z ∈ (find z .a).powersetCard x.w.fresh := by
  obtain ⟨b,hb,rfl⟩ := h
  have eq : (find z .a).card=(census z).a := findCard z .a
  have t := card_sdiff_add_card_inter (find z .a) (participants b.Y.run)
  change (reserveA z b.Y.run).card + ((chart g s b).new z).card=(find z .a).card at t
  refine mem_powersetCard.mpr ⟨inter_subset_left,?_⟩
  rw [eq,←free_count hb] at t
  exact Nat.add_left_cancel t

theorem participants_eq (h : x.real g q f s M z) :
    participants x.run=find z .centered ∪ x.new z := by
  obtain ⟨b,⟨u,rfl,_,rfl⟩,rfl⟩ := h
  ext i
  change i∈participants u.run ↔ i∈find (u.source g s) .centered ∪
    (find (u.source g s) .a ∩ participants u.run)
  simp only [mem_union,mem_inter,find,participants,mem_filter,mem_univ,true_and]
  have law (r : Run) (vs : List Visit) (y : Lane) (t : Bool) :
      r≠.dark ↔ (view r vs).advances t y=.centered ∨
        (view r vs).advances t y=.a ∧ r≠.dark := by
    by_cases d : r=.dark
    · subst r
      cases vs with
      | nil => cases y <;> cases t <;> simp [view,Operation.advances]
      | cons v xs => by_cases e : v.now <;> simp [view,e,Operation.advances]
    unfold view
    simp only [d,if_false]
    split_ifs <;> simp [Operation.advances,d]
  exact law (u.run i) (u.visits g s i) (u.next i) (decide (s=32))

def ribbon (R : Fin n → Run) (A : Finset (Fin n)) := (A.sort (·≤·)).map R

theorem ribbon_inj {R S : Fin n → Run} {A : Finset (Fin n)}
    (e : ribbon R A = ribbon S A) {i} (m : i∈A) : R i=S i := by
  have k : i∈A.sort (·≤·) := by simpa
  unfold ribbon at e
  generalize A.sort (·≤·)=l at k e
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,List.cons.injEq] at e
    rcases List.mem_cons.mp k with rfl|h
    · exact e.1
    exact ih h e.2
#print axioms participants_eq
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

