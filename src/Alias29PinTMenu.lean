import Alias29PinTRate
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def origins (y : Site) (u v : Bool) : Finset Site :=
  univ.filter fun x => ∃ d : Bool × Bool, step (step x d.1) d.2 = step (step y u) v
theorem singleStep {x y : Site} {b : Bool} (h : step x b = step y b) : x=y := by
  have p := childInjective (eqChild _ _ _ _ h)
  unfold Geometry.same at p
  exact Fin.ext (by omega)
theorem originBound (y : Site) (u v : Bool) : ((origins y u v).erase y).card ≤ 3 := by
  have m : y ∈ origins y u v := mem_filter.mpr ⟨mem_univ _,(u,v),rfl⟩
  rw [card_erase_of_mem m]
  have e (x) (h : x ∈ origins y u v) := (mem_filter.mp h).2
  choose! f hf using e
  have k : (origins y u v).card ≤ (univ : Finset (Bool × Bool)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro x hx z hz eq
    have p := hf x hx
    rw [eq] at p
    exact singleStep (singleStep (p.trans (hf z hz).symm))
  simp at k
  omega
theorem inOrigins {x y : Site} {a b : Column} (e : GuardT (realize x a) (realize y b)) :
    x ∈ origins y b.1 b.2.1 := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases e with ⟨h,_⟩|⟨h,_⟩
  · exact ⟨(a.1,a.2.1),h⟩
  exact ⟨(a.1,!a.2.1),h⟩
#print axioms originBound
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
