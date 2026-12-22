import Uniform2754ChainLateProofDpDirectColumns
import Uniform2754ChainPrefixProofIndexRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
open Contacts Paths _root_.Alias29.Radix
set_option maxRecDepth 12000
noncomputable section

/-- A row reference is a hint. Both the stored key and the returned value
are checked at the hinted position. -/
def hinted {α : Type} [DecidableEq α] (t : Index.Page) (decode : ℕ → α)
    (a : α) (j : ℕ) : Cell :=
  if j < t.len ∧ decode (t.key j) = a then some (t.atRow j) else none

theorem hintedOK {α : Type} [DecidableEq α] {t : Index.Page} {decode : ℕ → α}
    {f : α → Cell} {g : α → ℕ} (h : ∀ a, Sound (f a) (g a)) (v : Index.Valid t decode f)
    (a : α) (j : ℕ) : Sound (hinted t decode a j) (g a) := by
  unfold hinted
  split
  · rename_i e
    exact fun x hx => h a x ((congrArg f e.2).symm.trans ((v _ e.1).trans hx))
  exact fun _ e => nomatch e

structure Ref where
  packet : _root_.Uniform2754.DirectKernel.Packet
  targets : ℕ

def Ref.agrees (r : Ref) (v a n : ℕ) (f : ℕ → ℕ → Cell) : Prop :=
  ∀ j < n, r.packet.mask.testBit j = true →
    f j (_root_.Uniform2754.DirectKernel.slice a j r.targets) = some (_root_.Uniform2754.DirectKernel.slice v j r.packet.data)

theorem Ref.covers {r : Ref} {v a n : ℕ} {f : ℕ → ℕ → Cell} {g : ℕ → ℕ}
    (check : r.agrees v a n f) (h : ∀ j t, Sound (f j t) (g j)) :
    r.packet.covers v n g := by
  intro j hj bit
  exact (h j _ _ (check j hj bit)).symm

def fineHint (b : Index.Block) (j x y tx ty z : ℕ) : ℕ → Cell :=
  let k := z/6
  let w : Window := ⟨k,j-k,x,y,z%6/2,tx,ty⟩
  hinted b.fine Index.point (decide (z%2=1),Badges.boost w)

def poolHint (b : Index.Block) (j z : ℕ) : ℕ → Cell :=
  hinted b.pool Index.pair (decide (z%2=1),z/6,j-z/6)

structure Hints where
  fine : ℕ → ℕ → ℕ → ℕ → ℕ → Ref
  pool : ℕ → Ref

def Hints.page (h : Hints) : _root_.Uniform2754.DirectKernel.Page where
  fine j x y tx ty := (h.fine j x y tx ty).packet
  pool j := (h.pool j).packet

structure Verified (b : Index.Block) (h : Hints) (v a n : ℕ) : Prop where
  fine : ∀ j x y tx ty, j ≤ n → x ≤ n → y ≤ n → tx ≤ 2 → ty ≤ 2 →
    (h.fine j x y tx ty).agrees v a (6*(j+1)) (fineHint b j x y tx ty)
  pool : ∀ j, j ≤ n → (h.pool j).agrees v a (6*(j+1)) (poolHint b j)

theorem verifiedOK {b : Index.Block} {h : Hints} {v a n : ℕ}
    {P : PartialPage} {Q : Schedule} {G : Reserve}
    (left : ∀ i w, Sound (P.kept i w) (Q i w)) (right : ∀ i k r, Sound (P.other i k r) (G i k r))
    (ok : Index.Accepted b P) (c : Verified b h v a n) :
    _root_.Uniform2754.DirectKernel.Matches v n h.page (fun o k x y z tx ty tz => Q o (Badges.boost ⟨k,x,y,z,tx,ty,tz⟩)) G := by
  constructor
  · intro j x y tx ty hj hx hy ht hu
    apply Ref.covers (c.fine j x y tx ty hj hx hy ht hu)
    intro z t
    exact hintedOK (g := fun p : Index.Key => Q p.1 p.2)
      (fun p => left p.1 p.2) ok.1 _ t
  intro j hj
  apply Ref.covers (c.pool j hj)
  intro z t
  exact hintedOK (g := fun p : Index.Other => G p.1 p.2.1 p.2.2)
    (fun p => right p.1 p.2.1 p.2.2) ok.2 _ t

#print axioms verifiedOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
