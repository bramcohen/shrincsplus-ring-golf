import ReaderOwnerDistinct2752

/-! Number layers while keeping port projections transparent. See ReaderOwnerLayer2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open ShrincsGolfCandidate.Match (disc)
open scoped Classical
open Uniform2754.Calls (Width halves)
open Uniform2754.Calls.Wire (rootCount)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def Named.reframe {P : Type} {i j m n r : ℕ} (a : Named P i m r)
    (start : i = j) (size : m = n) : Named P j n r where
  run := a.run
  span := by rw [← start,← size]; exact a.span
  bound := a.bound

structure OwnerLayer (d k : ℕ) where
  shape : Shape
  kit : Kit Label shape labelDec
  name : ∀ j : ℕ, j < 2^d → Named kit.Port (siteBlock k j) (2^(k+2)) (16+k)

namespace OwnerLayer
variable {d k : ℕ} {Q : Type}

def leaves (L : Inputs) (w : Width) (H : ℕ) (small : H ≤ 6) : OwnerLayer H 0 where
  shape := tipShape (halves w) (rootCount w)
  kit := tip (halves w) (rootCount w)
  name j hj := by
    have bound : (2:ℕ)^H ≤ 64 := Nat.pow_le_pow_right (by decide) small
    exact (tipAt L j (by omega)).reframe (Nat.mul_comm 4 j) rfl

def step (X : OwnerLayer (d+1) k) (dk : d ≤ 5) (kk : k < 5)
    (b : ℕ) (bits : b ≤ 120) (old cap : ℕ) (le : old ≤ cap) : OwnerLayer d (k+1) where
  shape := .join b old cap X.shape
  kit := branch X.kit b bits old cap le
  name j hj := by
    have bound : (2:ℕ)^d ≤ 32 := Nat.pow_le_pow_right (by decide) dk
    have room : 2*j+1 < 2^(d+1) := by rw [Nat.pow_succ]; omega
    let l := (X.name (2*j) (by omega)).reframe (block_left k j) rfl
    let r := (X.name (2*j+1) room).reframe (block_right k j) rfl
    let call : (Label × Label) ↪ Atom :=
      ⟨fun a => .merge ⟨k,kk⟩ ⟨j,by omega⟩ a.1 a.2,
       by rintro ⟨x,y⟩ ⟨u,v⟩ eq; cases eq; rfl⟩
    have base : ∀ a, (call a).start = siteBlock (k+1) j := fun _ => rfl
    have rank : ∀ a, (call a).rank = 16+k+1 := by
      intro a
      change 17+k = 16+k+1
      omega
    exact ((l.glue r).addSite (by have := Nat.two_pow_pos (k+2); omega)
      call base rank).reframe rfl (block_sum k)

def ports (X : OwnerLayer 1 k) : (X.kit.Port ⊕ X.kit.Port) ↪ Atom :=
  let l := X.name 0 (by decide)
  let r := (X.name 1 (by decide)).reframe
    (show siteBlock k 1 = siteBlock k 0 + 2^(k+2) by simp [siteBlock]) rfl
  (l.glue r).run

def evaluate (X : OwnerLayer d k) (j : ℕ) (hj : j < 2^d) (e : Atom ↪ Q) (z : Q → Ans) :=
  (X.kit.build ((X.name j hj).run.trans e)).tree.evalPhys z

theorem leaves_eval (L : Inputs) (w : Width) (H : ℕ) (small : H ≤ 6)
    (j : ℕ) (hj : j < 2^H) (lt : j < 64) (e : Atom ↪ Q) (z : Q → Ans) (xs : List Label) :
    (leaves L w H small).evaluate j hj e z = some xs ↔ TipAtOk L w ⟨j,lt⟩ e z xs := Iff.rfl

def joinResult (agree : Label → Label → Bool) (old cap : ℕ)
    (read : Label × Label → Label) (l r : Option (List Label)) : Option (List Label) :=
  match l,r with
  | some xs,some ys =>
    let pairs := (disc agree xs ys (stopStep xs ys)).take cap
    let zs := pairs.map read
    if zs.Nodup ∧ old ≤ zs.length then some zs else none
  | _,_ => none

theorem step_eval (X : OwnerLayer (d+1) k) (dk : d ≤ 5) (kk : k < 5)
    (b : ℕ) (bits : b ≤ 120) (old cap : ℕ) (le : old ≤ cap)
    (j : ℕ) (hj : j < 2^d) (lt : j < 32) (e : Atom ↪ Q) (z : Q → Ans) :
    (X.step dk kk b bits old cap le).evaluate j hj e z =
      joinResult (compareLow b) old cap
        (fun a => labelDec (z (e (.merge ⟨k,kk⟩ ⟨j,lt⟩ a.1 a.2))))
        (X.evaluate (2*j) (by rw [Nat.pow_succ]; omega) e z)
        (X.evaluate (2*j+1) (by rw [Nat.pow_succ]; omega) e z) := by
  rfl

theorem children {agree : Label → Label → Bool} {old cap : ℕ}
    {read : Label × Label → Label} {l r : Option (List Label)} {xs : List Label}
    (ok : joinResult agree old cap read l r = some xs) :
    ∃ a b, l = some a ∧ r = some b := by
  cases l <;> cases r <;> simp_all [joinResult]

#print axioms step_eval
#print axioms children
#print axioms leaves
#print axioms step
#print axioms ports
#print axioms leaves_eval
end OwnerLayer
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
