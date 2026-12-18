import Alias29Dep
import Alias29GridPack
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
def offerAt (b : ℕ) (e : Atom) (z : Fin (radix b)) : Quad := fun i =>
  max (if e.visit = i.val then cap b + 1 else 0)
    (if select e i then vec b z i + 1 else 0)
theorem offerBound (b : ℕ) (e : Atom) (z : Fin (radix b)) :
    offerAt b e z ≤ (fun _ => cap b + 1) := by
  intro i
  apply _root_.max_le
  · split <;> first | exact le_rfl | exact Nat.zero_le _
  · split
    · exact Nat.succ_le_succ (bounded b z _)
    · exact Nat.zero_le _
theorem offerIff (b : ℕ) (e : Atom) (z : Fin (radix b)) (t : Quad) :
    offerAt b e z ≤ t ↔ visits b e t ∧ sends b e z t := by
  unfold visits sends
  rw [← forall_and]
  apply forall_congr'
  intro i
  simp only [offerAt,max_le_iff]
  split_ifs <;> simp_all
variable {H : Type} [Fintype H] [DecidableEq H] (b : ℕ) (l : H → List Atom)
abbrev TicketAt (j : H) := Fin (l j).length × Fin (radix b)
def signal (j : H) (z : TicketAt b l j) := offerAt b ((l j).get z.1) z.2
def chargeAt (v : ℕ) (j : H) (z : TicketAt b l j) : ℚ :=
  let e := (l j).get z.1
  (e.copies * v^e.stay : ℕ)
omit [Fintype H] [DecidableEq H] in
theorem channel (j : H) (t : Quad) (ht : ∀ i, t i ≤ cap b+1) (v : ℕ) :
    Dep.row (signal b l) (chargeAt b l v) t j = (evalList b v t (l j):ℚ) := by
  rw [Dep.row,Fintype.sum_prod_type,eval_as_sum b v t ht,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro z _
  simp only [signal,offerIff,chargeAt,Nat.cast_ite,Nat.cast_zero]

def population (s : ∀ j, TicketAt b l j) :=
  admitted (4*b) (digitAt b) (Dep.maximum (signal b l) s)
def billAt (v : ℕ) (f : ℕ → ℕ) :=
  ∑ s : ∀ j, TicketAt b l j, (f (population b l s):ℚ) * ∏ j, chargeAt b l v j (s j)

theorem synthetic (v : ℕ) (f : ℕ → ℕ) :
    billAt b l v f =
      (gridValue b f (fun t => ∏ j, evalList b v t (l j)):ℚ) := by
  let g (m : Quad) := (f (admitted (4*b) (digitAt b) m):ℚ)
  change (∑ s, g (Dep.maximum (signal b l) s) * ∏ j, chargeAt b l v j (s j)) = _
  rw [Dep.factor (signal b l) (chargeAt b l v) (fun _ => cap b+1) (fun j z => offerBound b ((l j).get z.1) z.2) g,
    gridValue,cube_eq]
  apply sum_congr rfl
  intro t ht
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_prod,diffEq]
  apply congrArg₂ (· * ·)
  · unfold _root_.Alias29.Transform.coeff
    apply sum_congr rfl
    intro a ha
    simp only [g,exactCount b a ((inside _ _).mp ha)]
  · exact prod_congr rfl fun j _ => channel b l j t ((inside _ _).mp ht) v
#print axioms synthetic
end
end Short2755.Primary.RootGame.Alias29.Paths
