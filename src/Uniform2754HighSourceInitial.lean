import Uniform2754HighSourceAxes
import Uniform2754HighSourcePersist

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}

theorem firstChild (x y : Ticket) (b c : Bool) :
    step ((Event.path k y).site 0) b = step ((Event.path k x).site 0) c ↔
    Event.owner k y = Event.owner k x ∧ b=c := by
  rw [Fin.ext_iff, Fin.ext_iff (a:=Event.owner k y)]
  change (2*(Event.owner k y).val+b.toNat)%2049 =
    (2*(Event.owner k x).val+c.toNat)%2049 ↔ _
  have h := (Event.limits k).2
  rw [Nat.mod_eq_of_lt (show 2*(Event.owner k y).val+b.toNat < 2049 by cases b <;> simp <;> omega),
      Nat.mod_eq_of_lt (show 2*(Event.owner k x).val+c.toNat < 2049 by cases c <;> simp <;> omega)]
  cases b <;> cases c <;> simp <;> omega

def directMiss (a : Bucket n) (x : Ticket) :=
  ¬Direct (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) 0

theorem noDirect (a : Bucket n) (x : Ticket) :
    directMiss k a x ↔ ∀ i, Event.owner k (a i) = Event.owner k x →
      Event.turn (a i) 0 = Event.turn x 0 ∧ Event.digits (a i) 0 < Event.digits x 0 := by
  change ¬((∃ i, step ((Event.path k (a i)).site 0) (Event.turn (a i) 0) =
    step ((Event.path k x).site 0) (!(Event.turn x 0))) ∨
    ∃ i, step ((Event.path k (a i)).site 0) (!(Event.turn (a i) 0)) =
    step ((Event.path k x).site 0) (!(Event.turn x 0)) ∧
    Event.digits x 0 ≤ Event.digits (a i) 0) ↔ _
  simp only [firstChild,not_or,not_exists]
  constructor
  · intro h i own
    have e : Event.turn (a i) 0 = Event.turn x 0 := by
      have u : Event.turn (a i) 0 ≠ !(Event.turn x 0) := fun a => h.1 i ⟨own,a⟩
      revert u
      cases Event.turn (a i) 0 <;> cases Event.turn x 0 <;> decide
    exact ⟨e,lt_of_not_ge (fun p => h.2 i ⟨⟨own,congrArg Bool.not e⟩,p⟩)⟩
  intro h
  constructor
  · rintro i ⟨own,b⟩
    rw [(h i own).1] at b
    cases e : Event.turn x 0 <;> simp [e] at b
  rintro i ⟨⟨own,_⟩,p⟩
  exact (not_lt_of_ge p) (h i own).2

def weight (S : Finset (Fin n)) (x : Ticket) (i : Fin n) (y : Ticket) : ℚ :=
  if i∈S ∧ Event.owner k y=Event.owner k x then 2 else 1

theorem factors (S : Finset (Fin n)) (a : Bucket n) (x : Ticket) :
    Masks.ind (directMiss k a x) * ∏ i, weight k S x i (a i) =
    ∏ i, slotCost k x (if i ∈ S then 2 else 1) (a i) := by
  by_cases h : directMiss k a x
  · simp only [Masks.ind,if_pos h,one_mul]
    apply prod_congr rfl
    intro i _
    by_cases own : Event.owner k (a i)=Event.owner k x
    · simp [weight,slotCost,own,(noDirect k a x).mp h i own]
    simp [weight,slotCost,own]
  simp only [Masks.ind,if_neg h,zero_mul]
  rw [noDirect] at h
  obtain ⟨i,t⟩ := not_forall.mp h
  have p := Classical.not_imp.mp t
  exact (prod_eq_zero (mem_univ i) (by simp [slotCost,p.1,p.2])).symm

theorem independent (f : Fin n → Ticket → ℚ) :
    avg (fun a : Bucket n => ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  simp only [avg,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
    Fintype.card_fin,Fintype.card_fun,Nat.cast_pow]
def fixedNum (n j d : ℕ) :=
  let v := (Event.width k-1)*510
  (priorCount topHist d+v)^(n-j)*(2*priorCount topHist d+v)^j

theorem fixedAverage (S : Finset (Fin n)) (x : Ticket) :
    avg (fun a : Bucket n => Masks.ind (directMiss k a x) * ∏ i, weight k S x i (a i)) =
      (fixedNum k n S.card (Event.digits x 0):ℚ) / ((Event.width k:ℚ)*510)^n := by
  simp only [factors]
  rw [independent (fun i => slotCost k x (if i∈S then 2 else 1))]
  simp only [oneSlot,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  apply congrArg (fun a : ℚ => a / ((Event.width k:ℚ)*510)^n)
  rw [←prod_sdiff (subset_univ S)]
  have h (i : Fin n) (hi : i ∈ univ \ S) : i ∉ S := (mem_sdiff.mp hi).2
  simp only [fixedNum]
  push_cast
  simp +contextual [h,prod_const,card_sdiff_of_subset (subset_univ S)]
  ring
#print axioms fixedAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
