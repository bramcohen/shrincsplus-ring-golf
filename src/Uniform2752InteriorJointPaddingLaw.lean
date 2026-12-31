import Uniform2752InteriorJointPhysicalRank

/-! JointPaddingLaw2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Contacts.GuardMask Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def unpackFour : Fin 16 ≃ (Fin 4 → Bool) where
  toFun w i := w.val.testBit i.val
  invFun b := ⟨bits (b 0) (b 1) (b 2) (b 3),bits_lt _ _ _ _⟩
  left_inv := by intro w; revert w; decide +kernel
  right_inv := by
    intro b
    funext i
    change (bits (b 0) (b 1) (b 2) (b 3)).testBit i.val = b i
    rw [testBit_bits]
    fin_cases i <;> rfl

theorem averageFour (D : Finset (Fin 4)) (b : ↥D → Bool) :
    avg (fun w : Fin 16 => if (fun i : ↥D => w.val.testBit i.val.val) = b then (1:ℚ) else 0) =
      1 / (2:ℚ)^D.card := by
  let g := fun z : ↥D → Bool => if z = b then (1:ℚ) else 0
  have h := avg_restrict (fun i : ↥D => i.val) Subtype.val_injective g
  refine (avg_transport unpackFour (fun z => g (fun i => z i.val))).trans (h.trans ?_)
  simp [avg,g,Fintype.card_fun]

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (t : ℕ)

def activeDays (u : BlockNames k a r t) : Finset (Fin 4) :=
  univ.filter fun i => blockLabel k a r t u ∈ centersAt k a r (t+i.val)

theorem paddingLaw (u : BlockNames k a r t) :
    avg (fun w : Fin 16 => if Padded k a r t u w then (1:ℚ) else 0) =
      1 / (2:ℚ)^(activeDays k a r t u).card := by
  let D := activeDays k a r t u
  let l := blockLabel k a r t u
  let b := fun i : ↥D => decide (Event.turn (a l) (t+i.val.val) ≠ Event.turn r (t+i.val.val))
  have bit (p : Prop) [Decidable p] (x : Bool) : x = decide (¬p) ↔ (x = false ↔ p) := by
    cases x <;> by_cases h : p <;> simp [h]
  have same (w : Fin 16) : Padded k a r t u w ↔ (fun i : ↥D => w.val.testBit i.val.val) = b := by
    constructor
    · intro hw
      funext i
      exact (bit (Event.turn (a l) (t+i.val.val) = Event.turn r (t+i.val.val)) _).mpr (hw i.val.val i.val.isLt (mem_filter.mp i.property).2)
    intro eq d hd mem
    let i : ↥D := ⟨⟨d,hd⟩,mem_filter.mpr ⟨mem_univ _,mem⟩⟩
    exact (bit (Event.turn (a l) (t+d) = Event.turn r (t+d)) _).mp (congrFun eq i)
  refine Eq.trans ?_ (averageFour D b)
  apply congrArg avg
  funext w
  simp only [same]

theorem paddingProduct :
    avg (fun w : BlockNames k a r t → Fin 16 =>
      ∏ u, if Padded k a r t u (w u) then (1:ℚ) else 0) =
    ∏ u, 1 / (2:ℚ)^(activeDays k a r t u).card := by
  refine (avg_factors (B := fun _ : BlockNames k a r t => Fin 16)
    (fun u w => if Padded k a r t u w then (1:ℚ) else 0)).trans ?_
  exact prod_congr rfl fun u _ => paddingLaw k a r t u

#print axioms averageFour
#print axioms paddingLaw
#print axioms paddingProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
