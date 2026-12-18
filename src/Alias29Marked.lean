import Alias29ProfileCode
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29.Radix _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
/-- An aligned run includes its departure slot. A single off-site send can have
    hi < visit and never counts as aligned. Marks are 1,2,3, or 4 for unrestricted. -/
def markAllowed (d : ℕ) (e : Atom) : Bool :=
  decide (d ≥ 4 ∨ e.hi ≠ e.visit ∨ (e.lo = 3 ∧ e.hi = 4 ∧ e.stay = 0) ∨ d < e.lo ∨ e.hi < d)
def masked (d : ℕ) (l : List Atom) := l.filter (markAllowed d)
def markedList (b v d : ℕ) (t : Quad) (l : List Atom) := evalList b v t (masked d l)
variable {H : Type} [Fintype H] [DecidableEq H] (b : ℕ) (l : H → List Atom) (d : ℕ)
def gate (j : H) (z : TicketAt b l j) := markAllowed d ((l j).get z.1)
def keep (s : Assignment b l) := ∀ j, gate b l d j (s j) = true
def weight (s : Assignment b l) := if keep b l d s then population b l s * mult b l s else 0
def markedCharge (v : ℕ) (j : H) (z : TicketAt b l j) :=
  if gate b l d j z then chargeAt b l v j z else 0

omit [Fintype H] [DecidableEq H] in
theorem markedChannel (j : H) (t : Quad) (ht : ∀ i, t i ≤ cap b+1) (v : ℕ) :
    Dep.row (signal b l) (markedCharge b l d v) t j = (markedList b v d t (l j):ℚ) := by
  rw [Dep.row,Fintype.sum_prod_type,markedList,evalList,masked]
  let f := fun e => if markAllowed d e then rowAtom b v t e else 0
  have h (x : List Atom) : ((x.filter (markAllowed d)).map (rowAtom b v t)).sum = (x.map f).sum := by
    induction x with
    | nil => rfl
    | cons e x ih => cases he : markAllowed d e <;> simp [List.filter,he,f,ih]
  rw [h]
  have he : ((l j).map f).sum = ∑ i : Fin (l j).length, f ((l j).get i) := by
    rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
    change _ = ((List.finRange (l j).length).map (f ∘ (l j).get)).sum
    rw [← List.map_map,List.map_get_finRange]
  rw [he,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases hi : markAllowed d ((l j).get i) with
  | false => simp only [markedCharge,gate,hi,f,Bool.false_eq_true,if_false,ite_self,sum_const_zero,Nat.cast_zero]
  | true =>
    simp only [f,hi,if_true,expand b v _ t ht,Nat.cast_sum]
    apply sum_congr rfl
    intro z _
    simp only [signal,offerIff,markedCharge,gate,hi,if_true,chargeAt,Nat.cast_ite,Nat.cast_zero]

theorem markedPack (v : ℕ) :
    gridValue b id (fun t => ∏ j, markedList b v d t (l j)) =
      (pack v (weight b l d) (continuing b l) : ℤ) := by
  apply Int.cast_injective (α:=ℚ)
  let g (m : Quad) := (Contacts.admitted (4*b) (digitAt b) m:ℚ)
  symm
  trans ∑ s, g (Dep.maximum (signal b l) s) * ∏ j, markedCharge b l d v j (s j)
  · rw [Int.cast_natCast,pack,Nat.cast_sum]
    apply sum_congr rfl
    intro s _
    by_cases h : keep b l d s
    · have ok : ∀ j, gate b l d j (s j) = true := h
      simp only [weight,h,if_true,markedCharge,ok,chargeAt,← Nat.cast_prod,prod_mul_distrib,
        prod_pow_eq_pow_sum,continuing,Nat.cast_mul,mult,copiesAt,mul_assoc,g,population]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ j) (by simp [markedCharge,hj])]
      simp [weight,h]
  rw [Dep.factor (signal b l) (markedCharge b l d v) (fun _ => cap b+1)
    (fun j z => offerBound b ((l j).get z.1) z.2) g,gridValue,cube_eq]
  apply sum_congr rfl
  intro t ht
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_prod,diffEq]
  apply congrArg₂ (· * ·)
  · unfold _root_.Alias29.Transform.coeff
    apply sum_congr rfl
    intro a ha
    simp only [g,id_eq,exactCount b a ((inside _ _).mp ha)]
  · exact prod_congr rfl fun j _ => markedChannel b l d j t ((inside _ _).mp ht) v
#print axioms markedPack
end
end Short2755.Primary.RootGame.Alias29.Paths
