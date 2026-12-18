import Uniform2754BlockLiftFinite
import Uniform2754BlockCut

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical
set_option linter.unusedSectionVars false

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
variable {I J X R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [CommSemiring R]


abbrev Ranks := Fin 4 → ℕ
def atFirst (depart : X → ℕ) (i : Fin 4) (z : X) := decide (i.val ≤ depart z)
def silent (r : Run) (tag target : Ranks) (A : Finset (Fin 4)) :=
  ∀ i ∈ A, ¬ pays (r.atSlot i) (tag i) (target i)

variable (depart : X → ℕ) (tag : X → Ranks) (x : I → X)
    (arrive : J → Run) (aux : J → Ranks) (target : Ranks) (A : Finset (Fin 4))

def runs := Sum.elim (fun j => Run.initial (depart (x j))) arrive
def ranks := Sum.elim (fun j => tag (x j)) aux

theorem counts (h : ∀ j, activation (arrive j)) (i : Fin 4) :
    (old (runs depart x arrive) i).card = (following (atFirst depart i) x).card ∧
    (fresh (runs depart x arrive)).card = Fintype.card J := by
  have neg (j) : ¬original i (arrive j) := by
    have a := h j
    cases e : arrive j <;> rw [e] at a <;> simp_all [activation,original]
  simp only [old,fresh,following,card_eq_sum_ones,sum_filter,Fintype.sum_sum_type]
  have a0 (j : ℕ) : ¬activation (.initial j) := by simp [activation]
  have o0 (j : ℕ) : original i (.initial j) ↔ i.val ≤ j := Iff.rfl
  simp only [runs,Sum.elim_inl,Sum.elim_inr,o0,a0,neg,h,atFirst,decide_eq_true_eq,
    if_neg,if_true,if_false,sum_const_zero,add_zero,zero_add]
  simp

theorem exact_split :
    noHitExact (runs depart x arrive) (ranks tag x aux) target A ↔
      (∀ j, silent (.initial (depart (x j))) (tag (x j)) target A) ∧
      (∀ j, silent (arrive j) (aux j) target A) := by
  constructor
  · exact fun e => ⟨fun j i m hit => e i m ⟨.inl j,hit⟩, fun j i m hit => e i m ⟨.inr j,hit⟩⟩
  rintro ⟨l,r⟩ i m ⟨j,h⟩
  cases j with
  | inl j => exact l j i m h
  | inr j => exact r j i m h

theorem cut_split (h : ∀ j, activation (arrive j)) (ne : A.Nonempty) :
    noHitCut (runs depart x arrive) (ranks tag x aux) target A ↔
      ((∀ j, silent (.initial (depart (x j))) (tag (x j)) target A) ∧
       (∀ j, silent (arrive j) (aux j) target A)) ∧
      (following (atFirst depart (A.min' ne)) x).card + Fintype.card J < 8 := by
  rw [earliest _ _ _ _ ne,exact_split,(counts depart x arrive h _).1,(counts depart x arrive h (A.min' ne)).2]
#print axioms cut_split

end
end Alias29.U2754.BlockLift

