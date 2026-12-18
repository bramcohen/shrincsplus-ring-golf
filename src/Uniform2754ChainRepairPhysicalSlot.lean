import Uniform2754ChainRepairPhysicalStrategy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
def selected (p : Policy) (r q s : ℕ) (d : Fin 4) (a : H → Contacts.Path) (w : Contacts.Path)
    (A : Finset H) (g : ℕ) :=
  ∃ ys b h l D, Trail q s d p a w 1 r g A ys b h l D ∧ terminal s d a w b h l D

def repaired (p : Policy) (r q s : ℕ) (d : Fin 4) (a : H → Contacts.Path) (w : Contacts.Path)
    (A : Finset H) (g : ℕ) :=
  selected p r q s d a w A g ∨
  (0<g ∧ ∃ i,i∉A ∧ inGroup (a i) w (s+d.val) 8 0 (width 0))

theorem slot [Fintype H] {R : Ranks H} (p : Policy) (r : ℕ)
    (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset H) (paid : ∀ i ∈ A,exposed (a i) w s d) :
    repaired p r q s d a w A (quota s q z d A.card) := by
  obtain ⟨V,t,dis,h,pay⟩ := supply hs hq v e free A paid
  by_cases y : quota s q z d A.card=0
  · rw [y]
    exact Or.inl ⟨[],1,0,0,A,.done (by simp [feasible]) (by simp [stop]),
      single [] (by simp [legalPacket]) (by simp [ticketCost])⟩
  by_cases c : ∃ i∈V,(t i).j=0
  · obtain ⟨i,hi,key⟩ := c
    obtain ⟨u,m⟩ := pay i hi
    have b : depthKey (t i)=0 := by unfold depthKey band;rw [key];split <;> omega
    have n := keep u m
    rw [b] at n
    exact Or.inr ⟨Nat.pos_of_ne_zero y,i,disjoint_right.mp dis hi,n.resolve_right (by simp)⟩
  push Not at c
  apply Or.inl
  refine strategy p r (t:=t) (V:=V) ⟨dis,h,?_⟩ ((card_le_univ V).trans hq)
  intro i hi
  obtain ⟨u,m⟩ := pay i hi
  refine ⟨u,m,c i hi,fun _ => ?_⟩
  rcases (legalBand u).1 with e|e
  · unfold depthKey;have := c i hi;omega
  exact e.1

#print axioms slot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
