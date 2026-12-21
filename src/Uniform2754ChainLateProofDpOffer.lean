import Uniform2754ChainLateProofDpFundChoices
import Uniform2754ChainLateProofDpRouteOutput
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n : ℕ}
open CensusDp

def orderedPair (c : Bool) (i q : Fin n) (b : Bool) := if b = c then i else q

theorem order_pair (c : Bool) (q : Bool → Fin n) :
    orderedPair c (q c) (q (!c)) = q := by
  funext b
  cases b <;> cases c <;> rfl

variable {D : Type} (T : Action n → D → Prop) (c : Bool)
    (t : ℕ) (h : Hist) (i m : ℕ) (C O : Finset (Fin n))

def singles (_a : ℕ) (l : Fin n) :=
  directTest (fun center hit => T (.single l center hit))

def doubles (_a _b : ℕ) (l q : Fin n) := T (.duo (orderedPair c l q))

def actionOffered (j : ℕ) :=
  CensusDp.available j t h i m (poolSet C O) (T .idle) (singles T) (doubles T c)

theorem offer_single (j : ℕ) (d : D) (l : Fin n) (center hit : Bool)
    (off : l ∉ O) (age : l ∈ C → 9 ≤ ageAt j t) (chosen : T (.single l center hit) d) :
    actionOffered T c t h i m C O j d := by
  have mem := addition_mem C O l off
  refine .inr ⟨_,addition_range C l,(card_pos.mpr ⟨l,mem⟩).ne',.inl ⟨?_,l,mem,?_⟩⟩
  · by_cases old : l ∈ C
    · simp [allowDirect,age old]
    · simp [allowDirect,addition,old]
  · cases center <;> cases hit <;> simp [singles,directTest,chosen]

theorem offer_duo (j : ℕ) (d : D) (q : Bool → Fin n)
    (all : i = h.live) (ne : q c ≠ q (!c))
    (off : ∀ b, q b ∉ O) (age : ∀ b, q b ∈ C → 8 ≤ ageAt j t)
    (chosen : T (.duo q) d) : actionOffered T c t h i m C O j d := by
  have first := addition_mem C O _ (off c)
  have second := addition_mem C O _ (off (!c))
  have ok (b : Bool) : addition C (q b) = 1 ∨ 8 ≤ ageAt j t := by
    by_cases old : q b ∈ C
    · exact .inr (age b old)
    · exact .inl (by simp [addition,old])
  refine .inr ⟨_,addition_range C _,(card_pos.mpr ⟨_,first⟩).ne',
    .inr ⟨?_,_,addition_range C (q (!c)),?_,q c,first,q (!c),mem_erase.mpr ⟨ne.symm,second⟩,?_⟩⟩
  · simp only [allowFirst,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨all,ok c⟩
  · simp only [allowSecond,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨ok _,addition_space C O _ _ ne (off _) (off _)⟩
  · simpa only [doubles,order_pair] using chosen

#print axioms offer_single
#print axioms offer_duo
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
