import Uniform2754HighSourceOrbitFiber
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
attribute [local instance] trails

def orders : (L : List Rolling.Step) → Trail L → Type
  | [],_ => Unit
  | S::L,r => Equiv.Perm (Fin ((S.menu r.1.1.val).get r.1.2.1).fresh) × orders L r.2

def enumerateOrders : (L : List Rolling.Step) → (r : Trail L) → Fintype (orders L r)
  | [],_ => inferInstanceAs (Fintype Unit)
  | S::L,r =>
    letI := enumerateOrders L r.2
    inferInstanceAs (Fintype (Equiv.Perm (Fin ((S.menu r.1.1.val).get r.1.2.1).fresh) × orders L r.2))
attribute [local instance] enumerateOrders

theorem ordersCard (L : List Rolling.Step) (r : Trail L) :
    Fintype.card (orders L r) = orderCount L r := by
  induction L with
  | nil => change Fintype.card Unit=1; simp
  | cons S L ih =>
    change Fintype.card (Equiv.Perm (Fin ((S.menu r.1.1.val).get r.1.2.1).fresh) × orders L r.2) = _
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,ih]
    rfl

variable (L : List Rolling.Step) (H c a d : ℕ) {e : Weights}

theorem coverOrders [DecidableEq (Wire L H c a d e)] (hits : Wire L H c a d e → ℕ) (r : Trail L)
    (reorder : orders L r → Wire L H c a d e)
    (same : ∀ o,orderCount L (reorder o).2 = orderCount L r)
    (copies : ∀ w,(univ.filter (fun o => reorder o=w)).card ≤ hits w) :
    1 ≤ ∑ w : Wire L H c a d e,(hits w:ℚ)/orderCount L w.2 := by
  haveI : Nonempty (orders L r) := Fintype.card_pos_iff.mp ((ordersCard L r).symm ▸ orderPos L r)
  apply byFibers (fun w : Wire L H c a d e => orderCount L w.2) hits reorder
  · intro o
    rw [ordersCard,same]
  · exact fun w => orderPos L _
  exact copies
#print axioms coverOrders
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
