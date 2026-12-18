import Uniform2754OutsideTripleInteriorLift
import Uniform2754OutsideTripleInteriorSlot
import Uniform2754OutsideTripleInteriorTerminal
import Uniform2754OutsideTripleFutureDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Paths Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 20000

variable {k : Fin 3} {r : Ticket} {n j : ℕ} {a : Bucket n}

def taken (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  Masks.ind (serves k r (tag k ∘ a))
def marked (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n) :=
  if screened k j r a then taken k r a else 0

theorem paid (h : rest j k n a r) : marked k j r a = 1 := by
  unfold marked taken Masks.ind
  rw [if_pos (show screened k j r a from ⟨a,h,rfl⟩),
      if_pos ((serves_iff k r a).mpr h.1.1.2)]

theorem lateSite {s : ℕ} {x y : Ticket} (h : Window.same k s x y)
    {u : ℕ} (hu : s+22 ≤ u) (u44 : u ≤ 44) :
    (Event.path k x).site u = (Event.path k y).site u := by
  induction u, hu using Nat.le_induction with
  | base => exact h.2
  | succ u hu ih =>
    have b : (Event.path k x).dir u = (Event.path k y).dir u :=
      h.1.2.2 ⟨u,by omega⟩ (Or.inr hu)
    rw [Path.follows,Path.follows,ih (by omega),b]

theorem takenSame (a : Bucket n) (i : Fin n) (s : ℕ) (hs : s+22 ≤ 44)
    (x y : Ticket) (h : Window.same k s x y) :
    taken k r (update a i x) = taken k r (update a i y) := by
  have z : tag k x = tag k y := Prod.ext (lateSite h hs le_rfl)
    (congrArg (fun z => z.2.1) h.1.2.1)
  unfold taken
  have eq : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext b
    by_cases u : b=i
    · subst b; simp only [comp_apply,update_self,z]
    simp only [comp_apply,update_of_ne u]
  rw [eq]

theorem sameMarked {b : Bucket n} (h : taken k r a = taken k r b)
    (e : centers k j a = centers k j b) :
    marked k j r a = marked k j r b := by
  unfold marked screened
  rw [h,e]

theorem markedNN (a : Bucket n) : 0 ≤ marked k j r a :=
  ite_nonneg (indNN _) le_rfl

theorem late (hj : 21 ≤ j) (up : j ≤ 27) :
    (avg fun a => Masks.ind (rest j k n a r)) ≤ (4*n/2047) * avg (marked k j r : Bucket n → ℚ) := by
  apply slotMean (k:=k) (r:=r) (j:=j) (by omega) _ markedNN
    (fun _ h => ⟨paid h,h.1⟩)
  intro a i x y h
  apply sameMarked (takenSame a i 0 (by decide) x y h)
  funext l u
  unfold centers
  by_cases z : l=i
  · subst l
    rw [update_self,update_self]
    exact lateSite h (by omega) (by omega)
  rw [update_of_ne z,update_of_ne z]

theorem left (n : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    S.card = n-L.length := by
  suffices S.card + L.length = n by omega
  induction ok with
  | start => simp
  | @add S L i e _ hi _ ih =>
    have := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi,List.length_cons]
    omega

def slope (n d : ℕ) := ((n-d:ℕ):ℚ)/2047
theorem slopeNN (n d : ℕ) : 0 ≤ slope n d := by unfold slope; positivity

theorem guarded (hj : j ≤ 23) (hn : n ≤ 28) :
    avg (marked k j r : Bucket n → ℚ) ≤ chainFee n (slope n) 0 0 0 *
      avg (fun a => Masks.ind (guardEvent k n a r)) := by
  let W := (taken k r : Bucket n → ℚ)
  have rate : OneRate k j r (tag k) (1/2047) := by
    simpa only [Nat.sub_eq_zero_of_le hj,pow_zero] using terminal k (t:=j) (by omega) r
  let P : InteriorBudget k j r W (fun d _ => slope n d) :=
    { C := fun L => (1/2047)^L.length * ∑ a,W a
      base := fun ok => history rate (fun z => Masks.ind (serves k r z)) (fun _ => indNN _) ok
      row := by
        intro S L ok e he
        simp only [List.length_cons]
        rw [sum_const,nsmul_eq_mul,left n ok,pow_succ]
        unfold slope
        exact le_of_eq (by ring) }
  have lim := projectedBill P (chainTable hn (slopeNN n)) (by omega) hn (fun _ => indNN _)
  have eq : (∑ a,W a) = ∑ a : Bucket n,Masks.ind (guardEvent k n a r) := by
    apply sum_congr rfl
    intro a _
    unfold W taken
    rw [serves_iff]
  unfold avg
  rw [←mul_div_assoc,←eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [P,chainTable,List.length_nil,pow_zero,one_mul,mass,marked,W] using lim

#print axioms guarded
#print axioms late
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
