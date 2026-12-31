import Uniform2752LargeFirstGuardGroups

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks Witness
variable {L : Type} [Fintype L] [DecidableEq L] {h c : ℕ}

def atCenter (s : L → Site) (x : Site) := univ.filter fun l => s l = x

def positioned (s : L → Site) (x : Site) (g : Fin h → L) (d : Fin h → Shift) :=
  Function.Injective g ∧ (∀ j, g j ∉ atCenter s x) ∧ ∀ j, s (g j) = x + siteOf (d j)

def goodColumns (s : L → Site) (x : Site) (g : Fin h → L) (t : Column) (a : L → Column) :=
  Witness.covers (fun l => supplies (realize (s l) (a l)) (realize x t)) (atCenter s x) g

theorem both_inj {s : L → Site} {x : Site} {g : Fin h → L} {d : Fin h → Shift}
    (ok : positioned s x g d) (e : Fin c ≃ ↥(atCenter s x)) :
    Function.Injective (Sum.elim (fun i => (e i).val) g) := by
  rintro (i|j) (u|v) eq
  · exact congrArg Sum.inl (e.injective (Subtype.ext eq))
  · exact (ok.2.1 v ((show (e i).val = g v from eq) ▸ (e i).property)).elim
  · exact (ok.2.1 j ((show (e u).val = g j from eq.symm) ▸ (e u).property)).elim
  exact congrArg Sum.inr (ok.1 eq)

theorem guard_draw {s : L → Site} {x : Site} {g : Fin h → L} {d : Fin h → Shift}
    (ok : positioned s x g d) (e : Fin c ≃ ↥(atCenter s x))
    (t : Column) (a : L → Column) (hit : goodColumns s x g t a) :
    Guard (drawn x (fun i => a (e i).val) (fun j => (d j,a (g j)))) (realize x t) := by
  apply (splitGuard _ _).mpr
  intro i
  rcases hit.2.2.2 i with ⟨l,hl,yes⟩|⟨j,yes⟩
  · obtain ⟨u,hu⟩ := e.surjective ⟨l,hl⟩
    refine ⟨Sum.inl u,?_⟩
    rw [show s l = x from (mem_filter.mp hl).2] at yes
    simpa only [drawn,Sum.elim_inl,hu] using yes
  · refine ⟨Sum.inr j,?_⟩
    rw [ok.2.2 j] at yes
    exact yes

end UnionLaw
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks Witness
variable {L : Type} [Fintype L] [DecidableEq L] {h c : ℕ}

theorem position_bound {s : L → Site} {x : Site} {g : Fin h → L} {d : Fin h → Shift}
    (ok : positioned s x g d) (size : (atCenter s x).card = c) :
    avg (fun t => avg (fun a => if goodColumns s x g t a then (1 : ℚ) else 0)) ≤
      offsetCost x c d := by
  let e : Fin c ≃ ↥(atCenter s x) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans size)).symm
  apply Refresh.avg_order
  intro t
  let F := fun (u : Fin c → Column) (v : Fin h → Column) =>
    if Guard (drawn x u (fun j => (d j,v j))) (realize x t) then (1 : ℚ) else 0
  refine le_trans ?_ (Refresh.two_groups (fun i => (e i).val) g (both_inj ok e) F).le
  apply Refresh.avg_order
  intro a
  by_cases hit : goodColumns s x g t a
  · rw [if_pos hit]
    exact (if_pos (guard_draw ok e t a hit)).symm.le
  rw [if_neg hit]
  unfold F
  split <;> norm_num

end UnionLaw
namespace UnionLaw
open Contacts Contacts.Masks PhysicalRanks Witness
variable {L : Type} [Fintype L] [DecidableEq L] {h : ℕ}

theorem shift_at (x y : Site) (mem : ((y.val : ℤ)-x.val) % 2049 ∈ Witness.offsets) :
    ∃ d : Shift, y = x + siteOf d := by
  refine ⟨⟨_,mem⟩,?_⟩
  apply Fin.ext
  simp only [siteOf,Fin.val_add]
  omega

theorem has_position {s : L → Site} {x : Site} {g : Fin h → L}
    {t : Column} {a : L → Column} (hit : goodColumns s x g t a) :
    ∃ d : Fin h → Shift, positioned s x g d := by
  have locate (j : Fin h) : ∃ d : Shift, s (g j) = x + siteOf d := by
    apply shift_at
    obtain ⟨i,paid⟩ := hit.2.2.1 j
    exact Witness.offset (a := realize (s (g j)) (a (g j))) (b := realize x t)
      (fun e => hit.2.1 j (mem_filter.mpr ⟨mem_univ _,e⟩)) paid
  choose d eq using locate
  exact ⟨d,hit.1,hit.2.1,eq⟩

end UnionLaw
namespace UnionLaw
open Contacts PhysicalRanks
variable {L : Type} [Fintype L] [DecidableEq L] {h c : ℕ}

def shiftCost (s : L → Site) (x : Site) (g : Fin h → L) (c : ℕ) : ℚ :=
  ∑ d : Fin h → Shift, if positioned s x g d then offsetCost x c d else 0

theorem shiftCost_nonneg (s : L → Site) (x : Site) (g : Fin h → L) (c : ℕ) :
    0 ≤ shiftCost s x g c := by
  apply sum_nonneg
  intro d _
  split
  · exact offsetCost_nonneg _ _ _
  exact le_rfl

theorem shiftCost_bound (s : L → Site) (x : Site) (g : Fin h → L)
    (size : (atCenter s x).card = c) (y : ℚ) (hy : 0 ≤ y) :
    avg (fun t => avg (fun a => if goodColumns s x g t a then y else 0)) ≤
      shiftCost s x g c * y := by
  have base : avg (fun t => avg (fun a => if goodColumns s x g t a then (1 : ℚ) else 0)) ≤
      shiftCost s x g c := by
    by_cases yes : ∃ d : Fin h → Shift, positioned s x g d
    · obtain ⟨d,ok⟩ := yes
      refine (position_bound ok size).trans ?_
      unfold shiftCost
      have one := single_le_sum (f := fun e => if positioned s x g e then offsetCost x c e else 0)
        (s := univ) (fun e _ => by split; exact offsetCost_nonneg _ _ _; exact le_rfl)
        (mem_univ d)
      rwa [if_pos ok] at one
    have off : ∀ t a, ¬ goodColumns s x g t a := fun _ _ hit => yes (has_position hit)
    simp only [off,if_false,avg,sum_const_zero,zero_div]
    exact shiftCost_nonneg s x g c
  have mul := mul_le_mul_of_nonneg_right base hy
  simpa only [avg,div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul] using mul

end UnionLaw
#print axioms UnionLaw.guard_draw
#print axioms UnionLaw.position_bound
#print axioms UnionLaw.has_position
#print axioms UnionLaw.shiftCost_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
