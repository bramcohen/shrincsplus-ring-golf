import Alias29IntegerAdjusted
namespace Alias29.Integer
set_option maxRecDepth 12000
set_option exponentiation.threshold 1300000
inductive Tree
  | leaf (k v : Nat)
  | split (pivot : Nat) (a b : Tree)
def Tree.read (f : Nat → Nat) : Tree → Nat → Nat
  | .leaf k v,j => if k=j then v else f j
  | .split pivot a b,j => if j<pivot then read f a j else read f b j
def Tree.test (f : Nat → Nat) : Tree → Bool
  | .leaf k v => f k == v
  | .split _ a b => test f a && test f b
def Tree.left : Tree → Tree
  | .split _ a _ => a
  | t => t
def Tree.right : Tree → Tree
  | .split _ _ b => b
  | t => t
theorem Tree.join (f : Nat → Nat) (t : Tree)
    (hl : t.left.test f = true) (hr : t.right.test f = true) : t.test f = true := by
  cases t with
  | leaf => exact hl
  | split => rw [Tree.test,Bool.and_eq_true]; exact ⟨hl,hr⟩
theorem Tree.join4 (f : Nat → Nat) (t : Tree)
    (h0 : t.left.left.test f = true) (h1 : t.left.right.test f = true)
    (h2 : t.right.left.test f = true) (h3 : t.right.right.test f = true) : t.test f = true :=
  Tree.join f t (Tree.join f t.left h0 h1) (Tree.join f t.right h2 h3)
theorem Tree.join8p (f : Nat → Nat) (t : Tree)
    (h0 : t.left.left.left.test f = true) (h1 : t.left.left.right.test f = true)
    (h2 : t.left.right.left.test f = true) (h3 : t.left.right.right.test f = true)
    (h4 : t.right.left.left.test f = true) (h5 : t.right.left.right.test f = true)
    (h6 : t.right.right.left.test f = true) (h7 : t.right.right.right.test f = true) : t.test f = true :=
  Tree.join4 f t (Tree.join f t.left.left h0 h1) (Tree.join f t.left.right h2 h3)
    (Tree.join f t.right.left h4 h5) (Tree.join f t.right.right h6 h7)
theorem Tree.join8 (f : Nat → Nat) (t : Tree)
    (h0 : t.left.left.left.test f = true := by decide +kernel)
    (h1 : t.left.left.right.test f = true := by decide +kernel)
    (h2 : t.left.right.left.test f = true := by decide +kernel)
    (h3 : t.left.right.right.test f = true := by decide +kernel)
    (h4 : t.right.left.left.test f = true := by decide +kernel)
    (h5 : t.right.left.right.test f = true := by decide +kernel)
    (h6 : t.right.right.left.test f = true := by decide +kernel)
    (h7 : t.right.right.right.test f = true := by decide +kernel) : t.test f = true :=
  Tree.join8p f t h0 h1 h2 h3 h4 h5 h6 h7
theorem Tree.join16 (f : Nat → Nat) (t : Tree)
    (hl : t.left.test f = true := by exact Tree.join8 _ _)
    (hr : t.right.test f = true := by exact Tree.join8 _ _) : t.test f = true :=
  Tree.join f t hl hr
theorem Tree.join64 (f : Nat → Nat) (t : Tree)
    (h0 : t.left.left.test f = true := by exact Tree.join16 _ _)
    (h1 : t.left.right.test f = true := by exact Tree.join16 _ _)
    (h2 : t.right.left.test f = true := by exact Tree.join16 _ _)
    (h3 : t.right.right.test f = true := by exact Tree.join16 _ _) : t.test f = true :=
  Tree.join4 f t h0 h1 h2 h3
theorem Tree.ok (f : Nat → Nat) (t : Tree) (h : t.test f = true) : t.read f = f := by
  funext j
  induction t with
  | leaf k v =>
    simp only [test,beq_iff_eq] at h
    rw [read]
    split
    · subst k;exact h.symm
    · rfl
  | split n a b ha hb =>
    simp only [test,Bool.and_eq_true] at h
    rw [read,ha h.1,hb h.2,ite_self]
theorem combine (f : Nat → Nat) (i : Nat) {a b : Tree}
    (ha : a.test f = true) (hb : b.test f = true) :
    (Tree.split i a b).test f = true := by rw [Tree.test,ha,hb];rfl
theorem cached (f g : Nat → Nat) (t : Tree) (h : t.test f = true) (e : f = g) :
    t.read f = g := (Tree.ok f t h).trans e

def uncached (u q d : Nat) (U F : Nat → Nat) :=
  fastAt (firstWidth u (10-d)) q (10-d) (memo U) (memo F)
theorem phaseNext (u q d : Nat) (U F : Nat → Nat)
    (h : U = uniform (firstWidth u (11-d)) q d) (p : F = phase (firstWidth u (11-d)) q d) :
    uncached u q d U F = phase u q (d+1) := by rw [h,p,phase];rfl
def runWith (u q r : Nat) (U F : Nat → Nat) :=
  summ (fun k => choose q k*(u-1)^(q-k)*
    (((if k≥11 then merge (U k) else memo F k) >>> (W*r)) % B)) (q+1)
theorem finishWith (u q r : Nat) (U F : Nat → Nat)
    (h : U = uniform u q 11) (p : F = phase u q 11) :
    finishAt u q r = runWith u q r U F := by rw [h,p];rfl
#print axioms finishWith
end Alias29.Integer
