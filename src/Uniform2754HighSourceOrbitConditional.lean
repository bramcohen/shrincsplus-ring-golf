import Uniform2754HighSourceOrbitPosted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

variable {n : ℕ}

def reroll (a b : Bucket n) : Bucket n := fun j => refillTail 7 2 (a j) (b j)

theorem firstEight (x z : Ticket) : known 8 2 (refillTail 7 2 x z) x := by
  have w := preservedTail 7 2 x z
  refine ⟨w.1,?_,w.2.2⟩
  intro j lt
  by_cases h : j=(7:Fin 46)
  · subst j
    exact edge 7 2 x z
  exact w.2.1 j (by omega)

theorem initialDigits {x z : Ticket} (h : known 8 2 x z) (d : ℕ) (h0 : d<8) :
    Event.digits x d=Event.digits z d := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have e : (Paths.splitRanks x.2).1 ⟨d/4,u⟩=(Paths.splitRanks z.2).1 ⟨d/4,u⟩ :=
      h.2.2 ⟨d/4,u⟩ (show d/4<2 by omega)
    rw [e]
  rfl

def swapEight (n : ℕ) : Equiv.Perm (Bucket n × Bucket n) :=
  Function.Involutive.toPerm (fun w => (reroll w.1 w.2,reroll w.2 w.1))
    (fun w => Prod.ext (funext fun j => returnTail 7 2 (w.1 j) (w.2 j))
      (funext fun j => returnTail 7 2 (w.2 j) (w.1 j)))

variable (k : Fin 3) (i : ℕ) (hi : i<44) (y : Ticket)
theorem fixedEither (a b : Bucket n) (j : ℕ) (h : j<8) :
    eitherHere k y (reroll a b) j=eitherHere k y a j := by
  have l : ∀ u,known 8 2 (reroll a b u) (a u) := fun u => firstEight _ _
  have eq : ∀ u,(Event.path k (reroll a b u)).site (j+1)=(Event.path k (a u)).site (j+1) :=
    fun u => knownSite k (l u) _ (by omega)
  have ss : ∀ u,Sibling (Event.path k (reroll a b u)) j=Sibling (Event.path k (a u)) j :=
    fun u => knownSibling k (l u) _ h
  have direct : directHere k y (reroll a b) j=directHere k y a j := by
    simp only [←sendEq]
    simp only [send,eq,ss,fun u => initialDigits (l u) j h]
  unfold eitherHere
  simp only [direct,Immediate,Event.tapes,eq]

theorem firstKept (early : i<8) (a b : Bucket (n-3)) :
    priorFirst (n:=n) k i y (reroll a b)=priorFirst (n:=n) k i y a := by
  have e (z : Bucket (n-3)) :
      priorFirst (n:=n) k i y z ↔ ¬eitherHere k y z i ∧ ∀ t < i,eitherHere k y z t := by
    unfold priorFirst First eitherHere directHere
    have : i<44 := by omega
    tauto
  apply propext
  rw [e,e,fixedEither k y a b i early]
  exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun ht =>
    (fixedEither k y a b t (by omega)).to_iff

theorem freshAverage (early : i<8) (F : Bucket (n-3) → ℚ) :
    avg (fun a => Masks.ind (priorFirst (n:=n) k i y a)*avg (fun b => F (reroll a b))) =
    avg (fun a => Masks.ind (priorFirst (n:=n) k i y a)*F a) := by
  have e := sameAvg (swapEight (n-3)) (fun z => Masks.ind (priorFirst (n:=n) k i y z.1)*F z.1)
  change avg (fun z : Bucket (n-3) × Bucket (n-3) =>
    Masks.ind (priorFirst (n:=n) k i y (reroll z.1 z.2))*F (reroll z.1 z.2)) = _ at e
  rw [avgProd,avgProd] at e
  simp only [firstKept k i y early,avgMultiple,avgConst] at e
  exact e

variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

include hi in
theorem freshBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r,priorFirst (n:=n) k i y r →
        avg (fun b => avg (fun z => F z a d s e g j (reroll r b))) ≤
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) r) :
    prefixBill k i y u (prefixAmount k i y P Q n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply residualBudget
  intro a d h s e m g j live
  dsimp only
  constructor
  · unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro r _
    apply mul_nonneg
    · unfold Masks.ind
      split <;> norm_num
    exact div_nonneg (sum_nonneg fun z _ => nn z a d s e g j r) (by positivity)
  rw [←freshAverage k i y early,mul_assoc (prefixAmount _ _ _ _ _ _ _ _)]
  have bnd := paidByCount k i hi y P Q early n c (a+u.extra)
    (fun r _ => avg (fun b => avg (fun z => F z a d s e g j (reroll r b))))
    (dated u a d * (C a d s e).w j) (fun r hr => by rw [avgConst];exact duty a d h s e m g j live r hr)
  simpa only [avgConst] using bnd
#print axioms freshBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
