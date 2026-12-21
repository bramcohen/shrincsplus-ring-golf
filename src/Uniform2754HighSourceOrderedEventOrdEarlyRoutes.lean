import Uniform2754HighSourceOrderedEventOrdEarlyTrace
import Uniform2754HighSourceOrderedEventOrdEarlyShort

/-! The finite witness index is a list of binary subtrees, one for
each independent start and each subsequent outgoing root leg. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

structure Arm where
  depth : ℕ
  departure : ℕ
  parent : Site
  child : Site

namespace Arm
variable (R : ℕ → Slice) (E : Field) (A : Finset Pin)

def factor (a : Arm) := 1 + live R E A a.depth a.departure a.parent a.child

def cons : Shape × List Shape ↪ List Shape where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨x,xs⟩ ⟨y,ys⟩ h; cases h; rfl

def routes : List Arm → Finset (List Shape)
  | [] => {[]}
  | a::l => ((trees a.depth) ×ˢ routes l).map cons

def outcome : List Arm → List Shape → Choice
  | a::l, z::zs =>
    both (visit R E A z a.departure a.parent a.child) (outcome l zs)
  | _, _ => idle

theorem routes_sum (l : List Arm) :
    (∑ zs ∈ routes l, (outcome R E A l zs).atom) = (l.map (factor R E A)).prod := by
  induction l with
  | nil => simp [routes,outcome,atom_idle]
  | cons a l ih =>
    rw [routes,sum_map,sum_product,List.map_cons,List.prod_cons]
    simp only [show ∀ z zs, cons (z,zs) = z::zs from fun _ _ => rfl, outcome, atom_both,
      ← mul_sum, ih, ← sum_mul, expansion, factor]

def row (t : ℕ) : List Arm :=
  (R t).toList.flatMap fun x =>
    (kids {x}).toList.map fun c => ⟨14-(t+1),t,x,c⟩

def arms (S : Slice) : List Arm :=
  (S.toList.map fun y => ⟨6,7,y,y⟩) ++
    (range 5).toList.flatMap fun j => row R (8+j)

theorem flat_prod {ι : Type} (l : List ι) (f : ι → List Arm) (g : Arm → PinFlow Pin) :
    ((l.flatMap f).map g).prod = (l.map fun i => ((f i).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem arms_score (S : Slice) :
    ((shortChoices R E A S).map (Choice.score A)).sum =
      ∑ zs ∈ routes (arms R S), Choice.score A (outcome R E A (arms R S) zs) := by
  have he (x : Choice) : (atom x).coeff A = Choice.score A x := by
    simp [atom,C_mul_coeff,monomial,Choice.score]
  rw [← render_coeff]
  simp_rw [← he]
  rw [← sum_coeff,routes_sum]
  apply congrArg (fun f : PinFlow Pin => f.coeff A)
  rw [shortChoices,render_join,render_product,render_product,arms,List.map_append,List.prod_append]
  simp only [flat_prod, row, List.map_map, render_product,
    render_launch, render_cons, atom_idle, render_choices]
  simp [factor, Function.comp_def]

end Arm

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)
  {E : Field} {A : Finset Pin}
local notation "Q" => fullRoots path bit
local notation "L" => Arm.arms Q (starts8 path bit)

include hp h0 in
theorem route_bound (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (ha : ∀ p ∈ A, 8 < p.1) (hz : ∀ p ∈ A, p.1 ≤ 13) :
    relaxed Q E 46 A ≤
      ∑ zs ∈ Arm.routes L, Choice.score A (Arm.outcome Q E A L zs) := by
  rw [← Arm.arms_score]
  exact short_score hp h0 he hup ha hz

#print axioms route_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
