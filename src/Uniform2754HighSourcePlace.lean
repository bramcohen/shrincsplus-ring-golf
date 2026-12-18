import Uniform2754HighSourceUnchanged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable {n : ℕ} (l : Fin n)
abbrev PairDraw (n : ℕ) := Bucket n × Ticket
def place (e : Equiv.Perm (Ticket × Ticket)) (w : PairDraw n) : PairDraw n :=
  let u := e (w.1 l,w.2)
  (Function.update w.1 l u.1,u.2)

theorem undo (e : Equiv.Perm (Ticket × Ticket)) (w : PairDraw n) :
    place l e.symm (place l e w)=w := by
  rcases w with ⟨a,y⟩
  simp [place]

def transport (e : Equiv.Perm (Ticket × Ticket)) : Equiv.Perm (PairDraw n) :=
  ⟨place l e,place l e.symm,undo l e,undo l e.symm⟩

theorem bucketLift (A : Bucket n → Prop) :
    probability A = probability (fun z : PairDraw n => A z.1) := by
  unfold probability avg
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,Nat.cast_mul]
  have pos : (Fintype.card Ticket : ℚ) ≠ 0 := by positivity
  have pos' : (Fintype.card (Bucket n) : ℚ) ≠ 0 := by positivity
  field_simp

theorem placeCost (t : Fin 46) (cut : ℕ) (out : Bool) (A : Bucket n → Prop)
    (B : PairDraw n → Prop) (law : ∀ a y z, A a → bridge t cut out (a l) y z →
      B (Function.update a l y,z)) :
    probability A ≤ probability B := by
  let s := transport l (couple t cut out)
  have eq : probability B = probability (fun z => B (s z)) := by
    unfold probability avg
    rw [←Equiv.sum_comp s]
  rw [bucketLift,eq]
  exact probMono (fun z h => law z.1 _ _ h (swapLaw t cut out (z.1 l) z.2))
#print axioms placeCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
