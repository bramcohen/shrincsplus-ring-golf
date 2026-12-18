import Uniform2754OutsideTripleHistoricalWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {n j t : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}
abbrev Columns (n : ℕ) := (Fin n → Vector11) × Vector11

def trade (j : ℕ) (v : Names n) (x : Columns n) : Columns n :=
  (fun i b => if i = v.2 2 ∧ b.val = moment j v/4 then x.2 b else x.1 i b,
   fun b => if b.val = moment j v/4 then x.1 (v.2 2) b else x.2 b)

theorem invol (j : ℕ) (v : Names n) : Function.Involutive (trade j v) := by
  intro x
  apply Prod.ext
  · funext i b
    by_cases e : i = v.2 2
    · subst i
      by_cases t : b.val = moment j v/4 <;> simp [trade,t]
    simp [trade,e]
  funext b
  by_cases t : b.val = moment j v/4 <;> simp [trade,t]

theorem tradeMean (j : ℕ) (v : Names n) (f : Columns n → ℚ) :
    (avg fun x => f (trade j v x)) = avg f := by
  exact (avgCongr (Equiv.mk (trade j v) (trade j v) (invol j v) (invol j v)) f).symm

theorem tradeMove (j : ℕ) (v : Names n) (x : Columns n) :
    Paths.ordinary ∘ (trade j v x).1 = move j v (Paths.ordinary ∘ x.1) x.2 := by
  funext i t
  simp only [Function.comp_apply,Paths.ordinary,move,trade]
  by_cases h : t/4 < 11
  · simp only [dif_pos h]
    split <;> rfl
  simp [h]

theorem newRank (j : ℕ) (v : Names n) (x : Columns n) :
    Paths.ordinary (trade j v x).2 (moment j v) =
    Paths.ordinary (x.1 (v.2 2)) (moment j v) := by
  simp [Paths.ordinary,trade]

theorem preservePrefix (h : pins j k a r v) (hi : t ≤ j) (x : Columns n) :
    Direct (Event.tapes k a) (Event.path k r) (Paths.ordinary ∘ (trade j v x).1) (Event.digits r) t ↔
    Direct (Event.tapes k a) (Event.path k r) (Paths.ordinary ∘ x.1) (Event.digits r) t := by
  rw [tradeMove]
  exact prefixDirect h hi _ _ _

theorem outwardSend (h : pins j k a r v)
    (out : Physical.bit j k r v.1 (fun i => a (v.2 i)) = false) (x : Columns n) :
    (step ((Event.tapes k a).pos (v.2 2) (moment j v))
       (!((Event.tapes k a).dir (v.2 2) (moment j v))) = Sibling (Event.path k r) (moment j v) ∧
      Event.digits r (moment j v) ≤ Paths.ordinary (x.1 (v.2 2)) (moment j v)) ↔
    (step (Physical.edge j k r v.1) ((firstFrame k r j).turnBit false) =
       Sibling (Event.path k r) (moment j v) ∧
      Event.digits r (moment j v) ≤ Paths.ordinary (trade j v x).2 (moment j v)) := by
  rw [newRank]
  exact movedSend h out (Paths.ordinary ∘ x.1) (Event.digits r)

#print axioms tradeMean
#print axioms preservePrefix
#print axioms outwardSend
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
