import Uniform2754ChainLateProofDpDirectPacket
import Alias29ContactsPairKernelVectorEq

namespace Uniform2754.DirectKernel
open Alias29.PairLite

/-- The outgoing count s and the next first age x' determine k+d=s+x'.
The fine packet is indexed by this total and the two surviving ages.
The pool packet needs just the saturated total count. -/
structure Page where
  fine : ℕ → ℕ → ℕ → ℕ → ℕ → Packet
  pool : ℕ → Packet

abbrev Kept := Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
abbrev Other := Bool → ℕ → ℕ → ℕ

def fineAt (F : Kept) (j x y tx ty : ℕ) (o : Bool) (t s : ℕ) :=
  F o s (j-s) x y t tx ty

def poolAt (F : Other) (j : ℕ) (o : Bool) (_t s : ℕ) := F o s (j-s)

/-- Each group carries a single obligation for all nonmissing cells.
No condition is placed on an absent cell. -/
structure Matches (b n : ℕ) (p : Page) (F : Kept) (G : Other) : Prop where
  fine : ∀ j x y tx ty, j ≤ n → x ≤ n → y ≤ n → tx ≤ 2 → ty ≤ 2 →
    (p.fine j x y tx ty).covers b (6*(j+1)) (flat (fineAt F j x y tx ty))
  pool : ∀ j, j ≤ n → (p.pool j).covers b (6*(j+1)) (flat (poolAt G j))

def Page.detail (p : Page) (n j x y tx ty : ℕ) :=
  let r := min y (n-x-j)
  p.fine j x r tx (if r=0 then 0 else ty)

def Page.other (p : Page) (n j r : ℕ) := p.pool (min n (r+j))

theorem Matches.detail {b n : ℕ} {p : Page} {F : Kept} {G : Other}
    (ok : Matches b n p F G) {j x y tx ty : ℕ} (hj : j ≤ n) (hx : x ≤ n)
    (ht : tx ≤ 2) (hu : ty ≤ 2) :
    (p.detail n j x y tx ty).covers b ((j+1)*6)
      (flat fun o a s => F o s (j-s) x (min y (n-x-j)) a tx
        (if min y (n-x-j) = 0 then 0 else ty)) := by
  rw [Nat.mul_comm (j+1)]
  exact ok.fine _ _ _ _ _ hj hx (by omega) ht (by split <;> omega)

theorem Matches.other {b n : ℕ} {p : Page} {F : Kept} {G : Other}
    (ok : Matches b n p F G) {j : ℕ} (hj : j ≤ n) (r : ℕ) :
    (p.other n j r).covers b ((j+1)*6)
      (flat fun o _ s => G o s (min (n-s) (r+(j-s)))) := by
  intro a ha h
  have room : a < 6*(min n (r+j)+1) := by omega
  have t := ok.pool _ (min_le_left n (r+j)) a room h
  have eq : min n (r+j) - a/6 = min (n-a/6) (r+(j-a/6)) := by omega
  simp only [flat, poolAt, eq] at t
  exact t

#print axioms Matches.detail
#print axioms Matches.other
end Uniform2754.DirectKernel
