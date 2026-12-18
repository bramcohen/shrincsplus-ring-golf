import Uniform2754ChainRepairPhysicalContract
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
variable {I : Type} [Fintype I] [DecidableEq I]
def find (p : I → Lane) (y : Lane) := univ.filter fun i => p i=y
def used (o : I → Operation) (p : I → Lane) (y : Lane) :=
  univ.filter fun i => o i≠.idle ∧ p i=y
def waiting (o : I → Operation) (p : I → Lane) (y : Lane) :=
  univ.filter fun i => o i=.idle ∧ p i=y
def links (o : I → Operation) (p : I → Lane) :=
  used o p .b ∪ used o p .c ∪ used o p .d
def markers (o : I → Operation) (p : I → Lane) :=
  (links o p).filter fun i => (o i).tags=true
def normal (o : I → Operation) (p : I → Lane) :=
  (links o p).filter fun i => (o i).tags=false
def exits (o : I → Operation) :=
  univ.filter fun i => o i≠.idle ∧ (o i).tags=false ∧ (o i).finishes=false
def idleSlots (o : I → Operation) (a : I → Lane) (y : Lane) :=
  univ.filter fun i => o i=.idle ∧ a i=y
def usable (o : I → Operation) (a : I → Lane) (last : Bool) (p : I → Lane) :=
  (∀ i,(o i).agrees (p i)) ∧ shift o p last=a

theorem findCard (p : I → Lane) (y : Lane) :
    (find p y).card = ∑ i,takeBit (p i=y) := by
  rw [find,card_filter];rfl

theorem usedCard (o : I → Operation) (p : I → Lane) (y : Lane) :
    (used o p y).card=taken o p y := by
  rw [used,card_filter];rfl

theorem splitCard (o : I → Operation) (p : I → Lane) (y : Lane) :
    (waiting o p y).card + taken o p y=(find p y).card := by
  rw [←usedCard,waiting,used,find,card_filter,card_filter,card_filter,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : o i=.idle <;> simp [h]

theorem linksCard (o : I → Operation) (p : I → Lane) :
    (links o p).card=taken o p .b + taken o p .c + taken o p .d := by
  rw [links,card_union_of_disjoint,card_union_of_disjoint,usedCard,usedCard,usedCard]
  · exact disjoint_left.mpr fun i h k => by
      have b := (mem_filter.mp h).2.2
      have c := (mem_filter.mp k).2.2
      rw [b] at c; contradiction
  exact disjoint_left.mpr fun i h k => by
    have d := (mem_filter.mp k).2.2
    rcases mem_union.mp h with h|h <;> have q := (mem_filter.mp h).2.2 <;> rw [q] at d <;> contradiction

theorem classifyLink (o : I → Operation) (p : I → Lane) (i : I) :
    (i∈links o p ↔ o i≠.idle ∧ (p i=.b ∨ p i=.c ∨ p i=.d)) := by
  simp only [links,used,mem_union,mem_filter,mem_univ,true_and]
  tauto

theorem unionLinks (o : I → Operation) (p : I → Lane) :
    markers o p ∪ normal o p=links o p :=
  by ext i;simp [markers,normal];cases (o i).tags <;> simp

theorem markerCard (o : I → Operation) (p : I → Lane) :
    (markers o p).card=∑ i,(o i).linked (p i) := by
  have eq : markers o p=univ.filter fun i =>
      (o i).tags=true ∧ (p i=.b ∨ p i=.c ∨ p i=.d) := by
    ext i
    simp only [markers,mem_filter,classifyLink,mem_univ,true_and]
    exact ⟨fun m => ⟨m.2,m.1.2⟩,fun m => ⟨⟨by intro e;rw [e] at m;exact Bool.false_ne_true m.1,m.2⟩,m.1⟩⟩
  rw [eq,card_filter];rfl

theorem normalCard (o : I → Operation) (p : I → Lane) :
    (normal o p).card=taken o p .b+(taken o p .c+taken o p .d)-∑ i,(o i).linked (p i) := by
  have e := linksCard o p
  have h : Disjoint (markers o p) (normal o p) := by
    exact disjoint_left.mpr fun i a b => Bool.false_ne_true
      (((mem_filter.mp b).2).symm.trans (mem_filter.mp a).2)
  rw [←unionLinks,card_union_of_disjoint h,markerCard] at e
  omega

#print axioms normalCard
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

