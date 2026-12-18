import Uniform2754ChainRepairPhysicalPacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
abbrev Policy := ℕ → ℕ → ℕ → Option ℕ
def stop (p : Policy) (j r g : ℕ) : Option ℕ :=
  if g=0 then some 0 else if r=0 then some ((p j r g).getD 0) else p j r g

def feasible (q s : ℕ) (d : Fin 4) (j g : ℕ) :=
  0 < g → j < cut s d ∧ g ≤ q * capacity s d j

theorem feasible_of_ready (e : ready s d a w A V t j g) (small : V.card ≤ q) :
    feasible q s d j g := by
  intro pos
  have ne : V.Nonempty := by
    by_contra! u
    have pay := e.2.1
    rw [u,sum_empty] at pay
    omega
  obtain ⟨i,hi⟩ := ne
  have b := e.2.2 i hi
  refine ⟨lt_of_le_of_lt (b.2.2.2 pos) (legalBand b.1).2.2.2, e.2.1.trans ?_⟩
  calc
    _ ≤ ∑ _∈V,capacity s d j := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨legal,_,_,bound⟩ := e.2.2 i hi
      rw [(legalBand legal).2.2.1]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_left (bound pos) 9)) _
    _ = V.card * capacity s d j := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ small

inductive Trail (q s : ℕ) (d : Fin 4) (p : Policy) (a : H → Contacts.Path)
    (w : Contacts.Path) :
    ℕ → ℕ → ℕ → Finset H → List (Finset H) →
    ℕ → ℕ → ℕ → Finset H → Prop
| done {j r g A l} (ok : feasible q s d j g) (last : stop p j r g = some l) :
    Trail q s d p a w j r g A [] j g l A
| take {j r g A U ys b e l D} (ok : feasible q s d j g) (h : stop p j r g = none)
    (dis : Disjoint A U) (size : U.card ≤ r)
    (early : U.card = 0 ∨ (U.card-1)*capacity s d j < g)
    (real : ∀ i∈U,kept s d j (a i) w)
    (tail : Trail q s d p a w (step j r U.card) (r-U.card) (g-U.card*capacity s d j)
      (A∪U) ys b e l D) :
    Trail q s d p a w j r g A (U::ys) b e l D

def terminal (s : ℕ) (d : Fin 4) (a : H → Contacts.Path) (w : Contacts.Path)
    (j g l : ℕ) (A : Finset H) :=
  Pays (legalPacket s d j a w l g A) (ticketCost s d g)

theorem strategy {V A : Finset H} {j g : ℕ} (p : Policy) (r : ℕ) (e : ready s d a w A V t j g) (small : V.card≤q) :
    ∃ ys b h l D, Trail q s d p a w j r g A ys b h l D ∧ terminal s d a w b h l D := by
  have ok := feasible_of_ready e small
  cases last : stop p j r g with
  | some l =>
    refine ⟨[],j,g,l,A,.done ok last,?_⟩
    by_cases z : g=0
    · exact single [] (by simp [legalPacket,z]) (by simp [ticketCost])
    exact packed j l g A V t e.1 e.2.1
      (fun i hi => ⟨(e.2.2 i hi).1,(e.2.2 i hi).2.1⟩)
      (fun i hi => (e.2.2 i hi).2.2.2 (Nat.pos_of_ne_zero z))
  | none =>
    have pos : 0 < g := Nat.pos_of_ne_zero (by intro z;simp [stop,z] at last)
    have pr : 0 < r := Nat.pos_of_ne_zero (by intro z;simp [stop,z,pos.ne'] at last)
    have live := (ok pos).1
    obtain ⟨U,sub,sz,early,next⟩ := advance e pos live r
    have sm : U⊆V := sub.trans (filter_subset _ _)
    obtain ⟨ys,b,h,l,D,path,endp⟩ := strategy p (r-U.card) next
      ((card_le_card sdiff_subset).trans small)
    refine ⟨U::ys,b,h,l,D,.take ok last (disjoint_of_subset_right sm e.1) sz early ?_ path,endp⟩
    intro i hi
    obtain ⟨x,y,z,_⟩ := e.2.2 i (sm hi)
    rw [←(mem_filter.mp (sub hi)).2]
    exact keep x y
termination_by cut s d - j + r
decreasing_by unfold step;split <;> omega

#print axioms strategy
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
