import Uniform2754OutsideTripleWindowPins
import Uniform2754OutsideTripleTwoPrice
import Uniform2754OutsideTripleTensorPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
noncomputable section
open Finset Contacts Batch Function Tensor Repair Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
noncomputable section
open Finset Contacts Batch Function Tensor Repair Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {k : Fin 3} {n j : ℕ}

theorem unionCost {X I : Type} [Fintype X] [Fintype I] (P A : X → Prop) (B : I → X → Prop)
    (W : X → ℚ) (nn : ∀ x,0 ≤ W x) (cover : ∀ x,P x → W x=1 ∧ (A x ∨ ∃ i,B i x)) :
    (∑ x,Masks.ind (P x)) ≤ (∑ x, if A x then W x else 0) +
      ∑ i,∑ x,if B i x then W x else 0 := by
  rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset X)),←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have b (i : I) (_ : i ∈ univ) : 0 ≤ if B i x then W x else 0 := ite_nonneg (nn _) le_rfl
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨u,a|⟨i,bi⟩⟩ := cover x h
    · exact le_trans (le_of_eq (by rw [if_pos a,u])) (le_add_of_nonneg_right (sum_nonneg b))
    refine le_trans ?_ (le_add_of_nonneg_left (ite_nonneg (nn _) le_rfl))
    exact le_trans (le_of_eq (by rw [if_pos bi,u])) (single_le_sum b (mem_univ i))
  exact add_nonneg (ite_nonneg (nn _) le_rfl) (sum_nonneg b)

theorem pinMean (hj : j ≤ 10) (hn : n ≤ 28) (r : Ticket) (v : Names n) :
    (avg fun a => Masks.ind (pins j k a r v)) ≤
      (678/1000000 + 2*n/2047) * avg (booked k j r v) := by
  let W := booked k j r v
  let B := fun (z : Fin n × Bool) (a : Bucket n) => contactAt k r z.2 (a z.1)
  have h := unionCost (fun a => pins j k a r v) (fun a => repair 23 k n a r) B W
    (fun _ => indNN _) (by
      intro a hit
      obtain ⟨paid,rep|⟨i,b,yes⟩⟩ := pinCover hj r v a hit
      · exact ⟨paid,Or.inl rep⟩
      exact ⟨paid,Or.inr ⟨(i,b),yes⟩⟩)
  unfold avg
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have c := sum_le_sum (s:=univ) (fun z : Fin n × Bool => fun _ =>
    bookedContact (k:=k) hj r v z.1 z.2)
  refine h.trans ((add_le_add (bookedRepair (k:=k) (j:=j) (t:=23) (by omega) (by decide) hn r v) c).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  ring
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
