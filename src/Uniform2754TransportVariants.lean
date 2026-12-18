import Uniform2754TransportRequested
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 550
variable {K S Ω : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

def change (f : Read Half → Label) : Setup K S := {u with fixed := f}

theorem across (base : ∀ x y, u.base x = u.base y)
    (f g : Read Half → Label)
    (cf : ∀ j, w.addr a j ∈ ((w.build a (change u f)).trace (original (w.build a (change u f)))).2)
    (cg : ∀ j, w.addr a j ∈ ((w.build a (change u g)).trace (original (w.build a (change u g)))).2)
    {x y : K × Coord → Label} (ne : x ≠ y) :
    (w.ownerSlice a (change u f) cf).conflict x (w.ownerSlice a (change u g) cg) y := by
  by_contra no
  apply ne
  funext j
  suffices h : ∀ n : ℕ, ∀ l : K × Coord, depth l < n → x l = y l from h _ j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl
    have eq := w.earlier a u base x y l (fun k hk => ih k (by omega))
    by_contra diff
    apply no
    refine ⟨w.addr a l,cf l,w.addr a l,cg l,eq,?_⟩
    change evalTag x (w.tag a f (w.addr a l)) ≠ evalTag y (w.tag a g (w.addr a l))
    rw [w.marked,w.marked]
    exact diff

def logAt (f : Read Half → Label) :=
  ((w.build a (change u f)).trace (original (w.build a (change u f)))).2

variable [Fintype Ω] (f : Ω → Read Half → Label)
  (covers : ∀ b j, w.addr a j ∈ w.logAt a u (f b) )
  (different : ∀ b c, b ≠ c → ∃ r ∈ w.logAt a u (f b),
    r ∈ w.logAt a u (f c) ∧ (∀ j, w.addr a j ≠ r) ∧ f b r ≠ f c r)

def family (covers : ∀ b j, w.addr a j ∈ w.logAt a u (f b)) (b : Ω) :=
  w.ownerSlice a (change u (f b)) (covers b)

include different in
theorem within (x : K × Coord → Label) (hx : x ∈ box (w.build a u).excluded) :
    Set.PairwiseDisjoint (↑(univ : Finset Ω)) (fun b => (w.family a u f covers b).cells x) := by
  intro b _ c _ ne
  obtain ⟨r,hr,hs,hn,he⟩ := different b c ne
  refine Slice.separate (w.family a u f covers b) (u:=w.family a u f covers c) (x:=x) (y:=x) hx hx ?_
  refine ⟨r,hr,r,hs,rfl,?_⟩
  change evalTag x (w.tag a (f b) r) ≠ evalTag x (w.tag a (f c) r)
  rw [w.unmarked a _ hn,w.unmarked a _ hn]
  exact he

include different in
theorem variants (base : ∀ x y, u.base x = u.base y)
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded)
    (hp : 0 < Slice.prob ((box (w.build a u).excluded).biUnion (Slice.group (w.family a u f covers)))) :
    Slice.prob (Slice.group (w.family a u f covers) x) /
      Slice.prob ((box (w.build a u).excluded).biUnion (Slice.group (w.family a u f covers))) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j) := by
  refine Slice.conditional (w.family a u f covers) (w.build a u).excluded (fun _ => rfl) (w.within a u f covers different) ?_ hx hp
  intro y hy z hz ne
  change Disjoint (Slice.group (w.family a u f covers) y) (Slice.group (w.family a u f covers) z)
  rw [Slice.group,Slice.group,disjoint_biUnion_left]
  intro b _
  rw [disjoint_biUnion_right]
  intro c _
  exact Slice.separate (w.family a u f covers b) (u:=w.family a u f covers c) (x:=y) (y:=z) hy hz (w.across a u base (f b) (f c) (covers b) (covers c) ne)

#print axioms variants
end
end Uniform2754.Menu.Transport.QueueSite.Layout
