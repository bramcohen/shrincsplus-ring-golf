import SourceRowContent2752
import RetainSeventh2752

/-! SourceLean2752.md, Pool Walk terminal prices across widths. -/
namespace RetainPacked2752.Content
open RetainBatch2752
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem priceSeven (u q : Nat) (C : Cells) : lastPrice u q C = lastPrice 16 q C := by
  rfl

def incomingSeven (s : Config) :=
  scale (Products.multiplier s.u s.q 7) (seventh s.q (mass s 6))

def unionThree (w : Fin 3 → Nat) (xs : Fin 3 → Batch Output) :=
  radix stateIndex 27 (scale (w 0) (xs 0) ++ scale (w 1) (xs 1) ++ scale (w 2) (xs 2))

theorem unionThree_eq (w : Fin 3 → Nat) (xs : Fin 3 → Batch Output) (F : Price) :
    value (priceAt F) (unionThree w xs) =
      w 0 * value (priceAt F) (xs 0) + w 1 * value (priceAt F) (xs 1) +
      w 2 * value (priceAt F) (xs 2) := by
  simp only [unionThree,radix_eq,append_eq,scale_eq]

variable (q : Nat) (ledger : List (List Nat)) (T : Tables)

def tailPrice := lastPrice 16 q (lanePrice q (Products.factored q ledger T))

def unionScore (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := tailPrice q ledger T
  value (priceAt (unseen (F true))) (unionThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (unionThree w (fun i => runContent (s i) 7))

theorem singleScore (s : Config) (h : s.q = q) :
    scoreContent s ledger T =
    value (priceAt (unseen (tailPrice q ledger T true))) (incomingSeven s) +
      value (priceAt (tailPrice q ledger T false)) (runContent s 7) := by
  subst q
  rw [incomingSeven,scale_eq,seventh_eq]
  simp only [scoreContent,tailPrice]
  rw [priceSeven s.u]

theorem unionScore_eq (w : Fin 3 → Nat) (s : Fin 3 → Config) (h : ∀ i, (s i).q = q) :
    unionScore q ledger T w s =
      w 0 * scoreContent (s 0) ledger T + w 1 * scoreContent (s 1) ledger T +
        w 2 * scoreContent (s 2) ledger T := by
  simp only [unionScore,unionThree_eq,singleScore q ledger T (s 0) (h 0),
    singleScore q ledger T (s 1) (h 1),singleScore q ledger T (s 2) (h 2),Nat.mul_add]
  omega

#print axioms priceSeven
#print axioms unionThree_eq
#print axioms singleScore
#print axioms unionScore_eq
end RetainPacked2752.Content
