import Uniform2752LargeSweepTapeDrop
import Alias29ContactsDraw
import Alias29ContactsStrip

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

namespace Columns

def extend (x : Bits 44) (b : Bool) : Bits 45 :=
  fun i => if h : i.val < 44 then x ⟨i.val,h⟩ else b

def trim (x : Bits 45) : Bits 44 := fun i => x i.castSucc

theorem trim_extend (x : Bits 44) (b : Bool) : trim (extend x b) = x := by
  funext i
  simp [trim,extend,i.isLt]

theorem extend_trim (x : Bits 45) : extend (trim x) (x (Fin.last 44)) = x := by
  funext i
  unfold extend
  split
  · rfl
  · exact congrArg x (Fin.ext (by simp only [Fin.val_last]; omega))

variable {A B : Type}

/-- With a tested column the added bit is the last tape bit. With
an untested column the added bit replaces the first column bit. -/
def split (guarded : Bool) :
    ((A × Bits 44) × (Bool × B)) × Bool ≃ (A × Bits 45) × (Bool × B) where
  toFun x := ((x.1.1.1,extend x.1.1.2 (if guarded then x.2 else x.1.2.1)),
    (if guarded then x.1.2.1 else x.2),x.1.2.2)
  invFun y := (((y.1.1,trim y.1.2),
    (if guarded then y.2.1 else y.1.2 (Fin.last 44)),y.2.2),
    if guarded then y.1.2 (Fin.last 44) else y.2.1)
  left_inv := by
    rintro ⟨⟨⟨i,x⟩,b,w⟩,d⟩
    have last (z : Bool) : extend x z (Fin.last 44) = z := by simp [extend]
    cases guarded <;> simp only [Bool.false_eq_true,if_true,if_false,trim_extend,last]
  right_inv := by
    rintro ⟨⟨i,x⟩,b,w⟩
    cases guarded <;> simp only [Bool.false_eq_true,if_true,if_false,extend_trim]

def horizon (guarded : Bool) := if guarded then 44 else 45

theorem same_prefix (g : Bool) (x : (A × Bits 44) × (Bool × B)) (b : Bool)
    (i : Fin 45) (hi : i.val < horizon g) :
    (split g (x,b)).1.2 i = extend x.1.2 x.2.1 i := by
  cases g
  · rfl
  · change i.val < 44 at hi
    simp [split,extend,hi]

theorem column (x : (A × Bits 44) × (Bool × B)) (b : Bool) :
    (split true (x,b)).2 = x.2 := rfl

end Columns

namespace Columns

def layout {A B V W : Type} (g : Bool) :
    ((A × Bits 44) × V × (Bool × B) × W) × Bool ≃
      (A × Bits 45) × (Bool × B) × V × W where
  toFun x :=
    let y := split g ((x.1.1,x.1.2.2.1),x.2)
    (y.1,y.2,x.1.2.1,x.1.2.2.2)
  invFun y :=
    let x := (split g).symm (y.1,y.2.1)
    ((x.1.1,y.2.2.1,x.1.2,y.2.2.2),x.2)
  left_inv := by
    rintro ⟨⟨c,v,d,w⟩,b⟩
    simp only [Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨a,d,v,w⟩
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]

end Columns

namespace Columns
open Contacts PhysicalRanks Paths Donor
open _root_.Alias29.Digest (Ticket)

def unpack (k : Fin 3) (g : Bool) :
    Ticket × Bool ≃ Tape45 (Event.width k) × Column × Vector11 × Event.Other k :=
  ((draw k).prodCongr (Equiv.refl Bool)).trans (layout g)

theorem owner_eq (k : Fin 3) (g : Bool) (x : Ticket) (b : Bool) :
    (unpack k g (x,b)).1.1 = Event.owner k x := rfl

theorem rank_eq (k : Fin 3) (g : Bool) (x : Ticket) (b : Bool) :
    (unpack k g (x,b)).2.2.1 = (Paths.splitRanks x.2).1 := rfl

theorem dir_eq (k : Fin 3) (g : Bool) (x : Ticket) (b : Bool) (i : ℕ)
    (hi : i < horizon g) :
    (walk45 (width45 k) (unpack k g (x,b)).1).dir i = (Event.path k x).dir i := by
  have h45 : i < 45 := by cases g <;> simp [horizon] at hi <;> omega
  have d := walk45_dir (width45 k) (unpack k g (x,b)).1 ⟨i,h45⟩
  refine d.trans ?_
  let s := ((draw k x).1,(draw k x).2.2.1)
  refine (same_prefix g s b ⟨i,h45⟩ hi).trans ?_
  by_cases h : i < 44
  · rw [extend,dif_pos h]
    rfl
  · have eq : i = 44 := by omega
    subst i
    rfl

theorem site_eq (k : Fin 3) (g : Bool) (x : Ticket) (b : Bool) (i : ℕ)
    (hi : i ≤ horizon g) :
    (walk45 (width45 k) (unpack k g (x,b)).1).site i = (Event.path k x).site i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Path.follows,Path.follows,ih (by omega),dir_eq k g x b i hi]

theorem end_eq (k : Fin 3) (x : Ticket) (b : Bool) :
    realize ((walk45 (width45 k) (unpack k true (x,b)).1).site 44)
      (unpack k true (x,b)).2.1 = Event.terminal k x := by
  rw [site_eq k true x b 44 le_rfl,← sameEnd k x,drawSite k x 44 le_rfl]
  rfl

end Columns

namespace Columns

variable {I X Y : Type}

def parallel (e : I → X × Bool ≃ Y) : ((I → X) × (I → Bool)) ≃ (I → Y) where
  toFun w i := e i (w.1 i,w.2 i)
  invFun v := (fun i => ((e i).symm (v i)).1,fun i => ((e i).symm (v i)).2)
  left_inv w := by simp
  right_inv v := by funext i; simp

theorem pad_average [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (e : I → X × Bool ≃ Y) (F : (I → X) → ℚ) (G : (I → Y) → ℚ)
    (bound : ∀ (x : I → X) (b : I → Bool), F x ≤ G (fun i => e i (x i,b i))) :
    avg F ≤ avg G := by
  unfold avg
  rw [← Equiv.sum_comp (parallel e) G,← Fintype.card_congr (parallel e),
    Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card (I → X) : ℚ),← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [le_div_iff₀ (by positivity)]
  have h := sum_le_sum (s := univ) (fun b _ => bound x b)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  exact h

end Columns

namespace Columns

variable {I A B C : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype C]

def unzip : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun u i := (u.1 i,u.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_average (F : (I → A) → (I → B) → ℚ) :
    avg (fun x : I → A × B => F (fun i => (x i).1) (fun i => (x i).2)) =
      avg (fun a => avg (F a)) := by
  unfold avg
  rw [← Equiv.sum_comp (unzip (I := I) (A := A) (B := B)).symm,
    Fintype.sum_prod_type,Fintype.card_congr (unzip (I := I) (A := A) (B := B)),
    Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div,sum_div]
  rfl

theorem separate_average [Nonempty C] (F : (I → A) → (I → B) → ℚ) :
    avg (fun x : I → A × B × C => F (fun i => (x i).1) (fun i => (x i).2.1)) =
      avg (fun a => avg (F a)) := by
  rw [split_average (fun a (x : I → B × C) => F a (fun i => (x i).1))]
  apply congrArg avg
  funext a
  rw [split_average (fun b (_ : I → C) => F a b)]
  simp only [avgConst]

end Columns

namespace Columns
open PhysicalRanks Paths Donor
open _root_.Alias29.Digest (Ticket)

/-- The guarded set is fixed for this term. Any covered position
charge using its permitted prefixes and guarded terminal columns can
be summed with the position tapes independent of all columns. -/
theorem ticket_average {I : Type} [Fintype I] [DecidableEq I]
    (k : Fin 3) (guarded : I → Bool)
    (F : (I → Ticket) → ℚ)
    (G : (I → Tape45 (Event.width k)) → (I → Column) → ℚ)
    (bound : ∀ (x : I → Ticket) (b : I → Bool), F x ≤
      G (fun i => (unpack k (guarded i) (x i,b i)).1)
        (fun i => (unpack k (guarded i) (x i,b i)).2.1)) :
    avg F ≤ avg (fun a => avg (G a)) := by
  letI : Nonempty (Vector11 × Event.Other k) :=
    ⟨(fun z => ⟨0,(Paths.limits z.val).1⟩,(Event.rootBits k 0).2)⟩
  refine le_trans ?_ (le_of_eq (separate_average (C := Vector11 × Event.Other k) G))
  exact pad_average (fun i => unpack k (guarded i)) F
    (fun x => G (fun i => (x i).1) (fun i => (x i).2.1)) bound

end Columns

namespace Columns
open Contacts PhysicalRanks Paths Donor
open _root_.Alias29.Digest (Ticket)

theorem compare {I : Type} [Fintype I] [DecidableEq I]
    (k : Fin 3) (guarded : I → Bool) (F : (I → Ticket) → ℚ)
    (G : (I → Tape45 (Event.width k)) → (I → Column) → ℚ)
    (bound : ∀ (x : I → Ticket) (t : I → Tape45 (Event.width k)) (c : I → Column),
      (∀ l, (t l).1 = Event.owner k (x l)) →
      (∀ l i, i ≤ horizon (guarded l) →
        (walk45 (width45 k) (t l)).site i = (Event.path k (x l)).site i) →
      (∀ l i, i < horizon (guarded l) →
        (walk45 (width45 k) (t l)).dir i = (Event.path k (x l)).dir i) →
      (∀ l, guarded l = true →
        realize ((walk45 (width45 k) (t l)).site 44) (c l) = Event.terminal k (x l)) →
      F x ≤ G t c) :
    avg F ≤ avg (fun a => avg (G a)) := by
  refine ticket_average k guarded F G fun x b => ?_
  apply bound
  · exact fun l => owner_eq k (guarded l) (x l) (b l)
  · exact fun l => site_eq k (guarded l) (x l) (b l)
  · exact fun l => dir_eq k (guarded l) (x l) (b l)
  · intro l h
    rw [h]
    exact end_eq k (x l) (b l)

end Columns

#print axioms Columns.unpack
#print axioms Columns.site_eq
#print axioms Columns.end_eq
#print axioms Columns.ticket_average
#print axioms Columns.compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
