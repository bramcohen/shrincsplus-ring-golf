import Alias29ContactsFrameJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Frame
open Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
  (f : Frame g) (s b v : ℕ)

abbrev Rest (f : Frame g) := {j : H // j ∉ f.active}
def ticket : f.Pick s × (f.Act → Fin (radix b)) ≃ Assignment b (f.atoms s v) where
  toFun x j := (Fin.cast (by simp [atoms]) (x.1 j), x.2 j)
  invFun y := (fun j => Fin.cast (by simp [atoms]) (y j).1, fun j => (y j).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (i : f.Pick s) (z : f.Act → Fin (radix b))

omit [DecidableEq H] in
theorem selected (j : f.Act) :
    (f.atoms s v j).get ((f.ticket s b v (i,z) j).1) = (f.emit s i j.val).atom v := by
  rw [activeAt]
  simp [ticket,atoms]
  rfl

theorem productMass :
    copies (f.emit s i) v = mult b (f.atoms s v) (f.ticket s b v (i,z)) *
      16^(Fintype.card f.Rest) := by
  rw [copies,←Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ f.active),mult]
  congr 1
  · refine prod_congr ?_ ?_
    · congr 1;exact Subsingleton.elim _ _
    intro j _
    rw [copiesAt,selected]
  · change (∏ j : f.Rest, ((f.emit s i j.val).atom v).copies) = _
    rw [←card_univ,←prod_const]
    exact prod_congr rfl fun j _ => by rw [emit,dif_neg j.property];rfl

theorem countNext :
    survivors (f.emit s i) = continuing b (f.atoms s v) (f.ticket s b v (i,z)) := by
  rw [survivors,←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ f.active),continuing]
  have e : (∑ j : f.Rest, ((f.emit s i j.val).atom 2).stay)=0 := by
    exact sum_eq_zero fun j _ => by rw [emit,dif_neg j.property];rfl
  rw [e,add_zero]
  refine sum_congr ?_ ?_
  · congr 1;exact Subsingleton.elim _ _
  intro j _
  rw [selected]
  cases f.emit s i j.val <;> rfl

theorem cardEq : Fintype.card H = Fintype.card f.Act + Fintype.card f.Rest := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun j => j ∈ f.active)).symm

variable (u : ℕ) (o : Overlay b g)

def selection := ∏ j : f.Act, Stage.price u b (o.bin j.val) (o.tagAt j.val) (f.late j.val)

theorem priceEq :
    (∏ j, overlayRate u o j (f.emit s i j)) = f.selection b u o := by
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ f.active)]
  have e : (∏ j : f.Rest, overlayRate u o j.val (f.emit s i j.val)) = 1 := by
    apply prod_eq_one
    intro j _
    simp only [overlayRate,emit,dif_neg j.property,if_true]
  rw [e,mul_one]
  unfold selection
  refine prod_congr ?_ ?_
  · congr 1;exact Subsingleton.elim _ _
  intro j _

  have t := f.traits s i j
  rw [overlayRate,if_neg t.1]
  by_cases a : (g j.val).live=false
  · rw [t.2 a]
  have x := (Stage.atZero (o.past j.val)).mpr (by cases e : (g j.val).live <;> simp_all)
  have n : j.val ∉ o.z := by intro e;have := o.older _ e;omega
  simp [Overlay.bin,n,x,Stage.price]

omit [DecidableEq H] in
theorem offSignal (j : H) (hj : j ∉ f.active) (a : Fin (radix b)) :
    offerAt b ((f.emit s i j).atom v) a = 0 := by
  funext x
  simp [emit,hj,Run.atom,offerAt,Paths.select,show 4 ≠ x.val by omega]

omit [DecidableEq H] in
theorem onSignal (j : f.Act) :
    offerAt b ((f.emit s i j.val).atom 2) (z j) =
      signal b (f.atoms s v) j (f.ticket s b v (i,z) j) := by
  rw [signal,selected]
  change _ = offerAt b _ (z j)
  cases f.emit s i j.val <;> rfl

open _root_.Alias29.Transform Contacts

def outcome (b : ℕ) (r : H → Run) (w : H → Fin (radix b)) :=
  admitted (4*b) (digitAt b) (Dep.maximum (fun j => offerAt b ((r j).atom 2)) w)

theorem populationEq (w : H → Fin (radix b)) :
    outcome b (f.emit s i) w =
      population b (f.atoms s v) (f.ticket s b v (i,fun j => w j.val)) := by
  rw [outcome,population]
  apply congrArg
  refine le_antisymm ?_ ?_
  · rw [Dep.max_le]
    intro j
    by_cases h : j ∈ f.active
    · have q := (Dep.max_le (signal b (f.atoms s v)) (f.ticket s b v (i,fun j => w j.val)) _).mp le_rfl
      have e := f.onSignal s b v i (fun j => w j.val) ⟨j,h⟩
      exact le_trans e.le (q ⟨j,h⟩)
    rw [offSignal _ _ _ _ _ _ h]
    exact fun _ => Nat.zero_le _
  · rw [Dep.max_le]
    intro j
    rw [←onSignal]
    exact (Dep.max_le (fun k => offerAt b ((f.emit s i k).atom 2)) w _).mp le_rfl j.val

#print axioms populationEq
#print axioms priceEq
#print axioms productMass
#print axioms countNext
end
end Short2755.Primary.RootGame.Alias29.Reentry.Frame
