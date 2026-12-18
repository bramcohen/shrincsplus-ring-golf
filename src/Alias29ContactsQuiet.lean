import Alias29ContactsCode
import Alias29ContactsMix
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts Contacts.Masks
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

def measures (i : Key) := cell (first i) (second i) (third i)

theorem quietLane (u v : Bool) (m : Mask) (d : Site) (h g : Bool) (r : Rank) :
    (∑ j : Rank, if avoids (realize d (h,g,j)) (realize 0 (u,v,r)) m then 1 else 0) =
      measures r.1 (lane u v m d h g) := by
  have e := extCount (cuts ⟨d,h,g,word 0⟩ ⟨0,u,v,word 0⟩ m) (word r.1)
  refine Eq.trans ?_ e.symm
  apply sum_congr rfl
  intro j _
  simp only [avoidCut]
  rfl

def centerAt (i : Column) (m : Mask) (d : Site) :=
  sideCount (measures i.2.2.1) (four i.1 i.2.1 m d)
def offAt (i : Column) (m : Mask) :=
  sideCount (measures i.2.2.1) (sides i.1 i.2.1 m).2

theorem fourSum (q : Nat → Nat) (u v : Bool) (m : Mask) (d : Site) :
    (∑ h : Bool, ∑ g : Bool, q (lane u v m d h g)) = sideCount q (four u v m d) := by
  simp only [Fintype.sum_bool,sideCount,four,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  ac_rfl

theorem fourCount (i : Column) (m : Mask) (d : Site) :
    (∑ j, if avoids (realize d j) (realize 0 i) m then 1 else 0) = centerAt i m d := by
  rcases i with ⟨u,v,r⟩
  simp_rw [Fintype.sum_prod_type,quietLane]
  exact fourSum .. 

theorem siteTotal (i : Column) (m : Mask) (d : Site) :
    centerAt i m d + hitsAt realize (fun a => avoids a (realize 0 i) m) d = 1020 := by
  rewrite [←fourCount,hitsAt]
  simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_filter_add_card_filter_not (s:=univ)
    (fun j => avoids (realize d j) (realize 0 i) m)).trans cardColumn

theorem sumSides (q : Nat → Nat) (u v : Bool) (m : Mask) :
    sideCount q (sides u v m).2 = ∑ d ∈ shifts, sideCount q (four u v m d) := by
  unfold shifts
  rewrite [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [sides,List.flatMap_cons,List.flatMap_nil,List.append_nil,sideCount,List.map_append,List.sum_append]
  ac_rfl

theorem centerTotal (i : Column) (m : Mask) :
    centerAt i m 0 + (oneKey i m).1 = 1020 := siteTotal i m 0
theorem offTotal (i : Column) (m : Mask) : offAt i m + (oneKey i m).2 = 6120 := by
  have e := sum_congr (s₁:=shifts) rfl (fun d _ => siteTotal i m d)
  rw [sum_add_distrib,sum_const] at e
  have h : shifts.card = 6 := by decide
  rw [h] at e
  unfold offAt
  rewrite [sumSides]
  exact e

#print axioms centerTotal
#print axioms offTotal
end Short2755.Primary.RootGame.Alias29.FastPairs
