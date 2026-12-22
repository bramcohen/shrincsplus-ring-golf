import Uniform2754IncompleteD1ChoiceData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable (e : Frame.Exposure k t u) (z : TurnCase n)
variable (price : Price) (q : Tariff n j) (d : Fin n → ℕ) (V : Frame n j → Prop)

def leaves :=
  let r := rowFor k n j
  let s := u.state.reset r t
  let m := marksFor e z
  let i := z.kept.card
  let mode := z.mode e.waiting
  let next := i+(mode == 2).toNat
  let D := requirement e z q
  let w := turnScale e z
  let pool := candidates r t (busySet e) d
  (idleAllowed r t s mode = true → childCover t V (D .idle)
      (fun f => w * actionValue price r t f s m (idleAction r t s i mode))) ∧
  (t ≠ r.last → ∀ a, oldEnough r t a 9 = true → ∀ l ∈ pool a,
      ∀ visit far, childCover t V (D (.single l visit far))
        (fun f => w * directShare (t:=t) price r s m next a
          (point r.width t 2049 (d l == 0)) (point r.width t 1024 (d l == 0)) visit far f)) ∧
  (t ≠ r.last → i = s.center → ∀ a b, oldEnough r t a 8 = true →
      oldEnough r t b 8 = true → ∀ l ∈ pool a,
      ∀ o ∈ (pool b).erase l, childCover t V (D (.pair l o))
        (fun f => w * doubleCharge price m next a b r t s d l o f))

theorem leavesCover (nn : 0 ≤ u.factor)
    (inv : Inventory (rowFor k n j) t (u.state.reset (rowFor k n j) t) (busySet e) d)
    (last : t = j → z.kept.card = (u.state.reset (rowFor k n j) t).center)
    (hit : ∀ x y b, caseDemand e q z x y b → accepted e z q d x y b)
    (parts : leaves e z price q d V) :
    childCover t V (caseDemand e q z) (caseBudget e price z) := by
  obtain ⟨idle,one,two⟩ := parts
  have h := choiceCover (requirement e z q) price (marksFor e z) z.kept.card (z.mode e.waiting)
    inv (turnScaleNN e z nn) (turnMarks e z) (z.kept \ e.marked.toFinset).card
    (marksFor_eq e z) (turnCount e z) last idle one two
  exact h.weaken hit (fun f _ => (caseScale e z price f).symm.le)

#print axioms leavesCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
