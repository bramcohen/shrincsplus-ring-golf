import Uniform2754IncompleteD1DirectCover
import Uniform2754IncompleteD1BranchCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

inductive Choice (n : ℕ) where
  | idle
  | single (i : Fin n) (visit far : Bool)
  | pair (i o : Fin n)

variable {n j t : ℕ} {V : Frame n j → Prop} {w : ℚ} {r : Row} {s : State}
variable {B : Finset (Fin n)} {d : Fin n → ℕ}
variable (D : Choice n → Demand n j) (price : Price) (m : Marks) (i mode : ℕ)

def offers (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ)
    (a : Bool) : Demand n j := fun x y tr =>
  (oldEnough r t a 9 = true ∧ ∃ l ∈ candidates r t B d a,
    ∃ v f, D (.single l v f) x y tr) ∨
  ((i == s.center && oldEnough r t a 8) = true ∧ ∃ b, oldEnough r t b 8 = true ∧
    ∃ l ∈ candidates r t B d a, ∃ o ∈ (candidates r t B d b).erase l, D (.pair l o) x y tr)

def available (r : Row) (t : ℕ) (s : State) (B : Finset (Fin n)) (d : Fin n → ℕ) :
    Demand n j := fun x y tr =>
  (idleAllowed r t s mode = true ∧ D .idle x y tr) ∨
  (t ≠ r.last ∧ ∃ a, offers D i r t s B d a x y tr)

theorem choiceCover (inv : Inventory r t s B d) (nn : 0 ≤ w)
    (split : Marks) (count : ℕ)
    (marks : m = {split with retired := split.retired ++ s.marks.retired})
    (size : i = count + m.active.length)
    (last : t = r.last → i = s.center)
    (idle : idleAllowed r t s mode = true → childCover t V (D .idle)
      (fun f => w * actionValue price r t f s m (idleAction r t s i mode)))
    (one : t ≠ r.last → ∀ a, oldEnough r t a 9 = true → ∀ l ∈ candidates r t B d a,
      ∀ visit far, childCover t V (D (.single l visit far))
        (fun f => w * directShare (t:=t) price r s m (i+(mode == 2).toNat) a
          (point r.width t 2049 (d l == 0)) (point r.width t 1024 (d l == 0)) visit far f))
    (two : t ≠ r.last → i = s.center → ∀ a b, oldEnough r t a 8 = true →
      oldEnough r t b 8 = true → ∀ l ∈ candidates r t B d a,
      ∀ o ∈ (candidates r t B d b).erase l, childCover t V (D (.pair l o))
        (fun f => w * doubleCharge price m (i+(mode == 2).toNat) a b r t s d l o f)) :
    childCover t V (available D i mode r t s B d)
      (fun f => w * modeCost price r t f s split count mode) := by
  refine modeCover price split m count i mode marks size last idle
    (freshCover price m i mode (D:=offers D i r t s B d) ?_)
  intro ne a
  let next := i+(mode == 2).toNat
  have direct := directCover (V:=V) price m next a inv nn
    (fun l x y tr => ∃ v f, D (.single l v f) x y tr)
    (fun age l hl => singleCover price r s m next a _ _
      (fun v f => D (.single l v f)) (one ne a age l hl))
  exact activationCover price m i next a direct (fun eq age b =>
    doubleCover price m next a b inv nn (fun l o => D (.pair l o)) (two ne eq a b age))

#print axioms choiceCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
