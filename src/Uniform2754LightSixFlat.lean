import Uniform2754LightSixAmount

/-! UNTESTED. `sixAmount q` as one flat sum over an explicit cell list. `sumTo_eq_list` turns a `sumTo` into a list sum;
`flat l m` lists the pairs `(a, j)` with `j < m a`; `flat_step` merges one nested level into the flat list. `cells q` lists the
tuples `(((k, x), y), z)` with `k + x + y + z <= q`, and `sixAmount_flat` shows `sixAmount q` is the sum of the inner term
`sixInner` (the sums over `a`, `b`, `t`) over `cells q`. `cells_three_length` fixes the count 35 for `q = 3`, so a consumer can
evaluate or specialize a known support cell by cell. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

theorem sumTo_eq_list (f : Nat → Nat) (n : Nat) : sumTo f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

def flat {α : Type} (l : List α) (m : α → Nat) : List (α × Nat) :=
  l.flatMap fun a => (List.range (m a)).map fun j => (a, j)

theorem flat_step {α : Type} (l : List α) (m : α → Nat) (g : α → Nat → Nat) :
    (l.map fun a => sumTo (g a) (m a)).sum = ((flat l m).map fun c => g c.1 c.2).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h := ih
    simp only [flat] at h ⊢
    simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      sumTo_eq_list, h]

def sixInner (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (k x y z : Nat) : Nat :=
  sumTo (fun a => sumTo (fun b =>
    sumTo (fun t => sixTerm ord wild fee k x y z a b t) (if z == 0 then 1 else 2))
      (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)

def cells (q : Nat) : List (((Nat × Nat) × Nat) × Nat) :=
  flat (flat (flat (List.range (q+1)) (fun k => q+1-k)) (fun c => q+1-c.1-c.2))
    (fun c => q+1-c.1.1-c.1.2-c.2)

theorem sixAmount_flat (q : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    sixAmount q ord wild fee =
      ((cells q).map fun e => sixInner ord wild fee e.1.1.1 e.1.1.2 e.1.2 e.2).sum := by
  let lz : Nat → Nat → Nat → Nat := fun k x y =>
    sumTo (fun z => sixInner ord wild fee k x y z) (q+1-k-x-y)
  let ly : Nat → Nat → Nat := fun k x => sumTo (fun y => lz k x y) (q+1-k-x)
  let lx : Nat → Nat := fun k => sumTo (fun x => ly k x) (q+1-k)
  have h0 : sixAmount q ord wild fee = sumTo lx (q+1) := rfl
  have s1 : ((List.range (q+1)).map fun k => sumTo (fun x => ly k x) (q+1-k)).sum =
      ((flat (List.range (q+1)) (fun k => q+1-k)).map fun c => ly c.1 c.2).sum :=
    flat_step _ _ (fun k x => ly k x)
  have s2 : ((flat (List.range (q+1)) (fun k => q+1-k)).map
        fun c => sumTo (fun y => lz c.1 c.2 y) (q+1-c.1-c.2)).sum =
      ((flat (flat (List.range (q+1)) (fun k => q+1-k)) (fun c => q+1-c.1-c.2)).map
        fun c => lz c.1.1 c.1.2 c.2).sum :=
    flat_step _ _ (fun c y => lz c.1 c.2 y)
  have s3 : ((flat (flat (List.range (q+1)) (fun k => q+1-k)) (fun c => q+1-c.1-c.2)).map
        fun c => sumTo (fun z => sixInner ord wild fee c.1.1 c.1.2 c.2 z) (q+1-c.1.1-c.1.2-c.2)).sum =
      ((cells q).map fun e => sixInner ord wild fee e.1.1.1 e.1.1.2 e.1.2 e.2).sum :=
    flat_step _ _ (fun c z => sixInner ord wild fee c.1.1 c.1.2 c.2 z)
  rw [h0, sumTo_eq_list]
  exact s1.trans (s2.trans s3)

theorem cells_three_length : (cells 3).length = 35 := by decide

#print axioms sumTo_eq_list
#print axioms flat_step
#print axioms sixAmount_flat
end Uniform2754.LightSixAmount
