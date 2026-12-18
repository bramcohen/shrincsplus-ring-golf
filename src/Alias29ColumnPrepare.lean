import Alias29ColumnChosen
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
variable {l r s : Shp} {D : Type} [DecidableEq D]
def observe (p : Placement D (Address s)) (x : D → Ans) :=
  assign s (fun j => x (p.pick x j))

structure Schedule (s : Shp) (p : Placement D (Address s)) where
  left : Placement D Sites
  plan : (D → Ans) → Top.Plan Sites
  coverage : ∀ x z, Sources (plan x) z s (observe p (left.install x z))

namespace Slice
variable (p : Placement D (Branch l r)) (h : Spacious l)
def prepare (n : Nat) (wl : ∀ x, Warm l (low p x))
    (wr : ∀ x, Warm r (right p x).1) (fuel : (D → Ans) → Nat) :
    Schedule (join 19 n l r) p where
  left := left p h
  plan x := planFor h (wl x) (right p x) (wr x) (fuel x)
  coverage x z := by
    let y := (left p h).install x z
    have e := same p h x z
    change Sources _ z (join 19 n l r) ((low p y,read p y),right p y)
    rw [show low p y = low p x from low_eq p e,show right p y = right p x from right_eq p e]
    exact fullSource h (wl x) (right p x) (wr x) (fuel x) n z (read p y) (reads p h x z)

def fromList (s : Shp) (o : Orc Node Ans s) : Warm s o where
  inputs := (lst merkleNodeOf rsd s o).dedup
  nd := List.nodup_dedup _
  sub i hi := lst_sub _ _ _ _ i (List.mem_dedup.mp hi)

def canonical (s : Shp) (eq : tr 3 = s) (p : Placement D (Address s)) (fuel : (D → Ans) → Nat) :
    Schedule s p := by
  have shape : (match tr 3 with | tip _ => false | join b _ _ _ => b == 19) = true := by
    decide +kernel
  rw [eq] at shape
  cases s with
  | tip n => contradiction
  | join b n l r =>
    have e : b = 19 := beq_iff_eq.mp shape
    subst b
    exact prepare (l:=l) (r:=r) p (spacious3 _ _ _ _ eq) n (fun _ => fromList _ _) (fun _ => fromList _ _) fuel
#print axioms canonical
end Slice
end
end Alias29.Shortage
