import Uniform2754OutsideTripleWindowPins
import Uniform2754OutsideTripleTwoPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Tensor Repair Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {k : Fin 3} {n j : ℕ}

def contactAt (k : Fin 3) (r : Ticket) (b : Bool) (x : Ticket) :=
  Sibling (Event.path k r) 23 = step ((Event.path k x).site 23) b

set_option linter.constructorNameAsVariable false in
theorem bookedContact (hj : j ≤ 10) (r : Ticket) (v : Names n) (i : Fin n) (b : Bool) :
    mass (booked k j r v) (fun a => contactAt k r b (a i)) ≤
      1/2047 * ∑ a, booked k j r v a := by
  have nn : ∀ a,0 ≤ booked k j r v a := fun _ => indNN _
  unfold mass
  apply pivot_bound _ _ i
  intro a
  simp only [update_self]
  refine disjointCharge (contactAt k r b) (same k 12) (fun x => booked k j r v (update a i x))
    (1/2047) (fun _ => nn _) (by norm_num) ?_ ?_
  · intro x y z px py u w
    apply unique u w (by decide)
    unfold contactAt at px py
    have h := Geometry.childInjective (eqChild _ _ _ _ (px.symm.trans py))
    apply Fin.ext
    unfold Geometry.same at h
    change ((Event.path k x).site 23).val = ((Event.path k y).site 23).val
    omega
  intro x _
  rw [←sum_filter]
  have e : (∑ z ∈ univ.filter (same k 12 x), booked k j r v (update a i z)) =
      ∑ _z ∈ univ.filter (same k 12 x), booked k j r v (update a i x) := by
    apply sum_congr rfl
    intro z hz
    rw [mem_filter] at hz
    exact (bookedSame (j:=j) (k:=k) (t:=22) (by omega) (by decide) r v a i x z
      (keep (k:=k) (s:=12) (t:=22) (x:=x) (y:=z) hz.2 (by decide) (by decide) (by decide))).symm
  rw [e,sum_const,nsmul_eq_mul]
  have c : (2047:ℚ) ≤ (univ.filter (same k 12 x)).card := by
    exact_mod_cast count k (s:=12) (by decide) x
  exact le_trans (le_of_eq (by ring :
    booked k j r v (update a i x) = 1/2047*(2047*booked k j r v (update a i x))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (nn _)) (by norm_num))

theorem pinCover (hj : j ≤ 10) (r : Ticket) (v : Names n) (a : Bucket n)
    (h : pins j k a r v) :
    booked k j r v a = 1 ∧ (repair 23 k n a r ∨ ∃ i b,contactAt k r b (a i)) := by
  have reg : regularHit k n a r := h.1.1.1
  constructor
  · have u := ((admission k j r a v).mp h).2
    have g := (serves_iff k r a).mpr reg.2
    unfold booked Masks.ind
    rw [if_pos (And.intro u g)]
  by_cases f : repair 23 k n a r
  · exact Or.inl f
  obtain ⟨i,hi⟩ := TwoCut.contact 23 (by decide) reg (fun e => f e.1)
  rcases hi with l|l
  · exact Or.inr ⟨i,false,l⟩
  exact Or.inr ⟨i,true,l⟩

#print axioms bookedContact
#print axioms pinCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
