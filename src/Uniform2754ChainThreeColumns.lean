import Uniform2754ChainThreeProfilePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

namespace Project

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired

open Coins CarrierEvent CarrierEncode.OwnerCode

variable {d a : ℕ}

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

namespace WordCount
open Paths


/-- Signed columns factor a word test across labels before the sum over
possible traces. The list permits repeated terms. -/
abbrev Columns (n : ℕ) (X : Type) := List (ℚ × (Fin n → X → ℚ))

namespace Columns
variable {X : Type} {u v : Columns n X}

def value (u : Columns n X) (x : Fin n → X) : ℚ :=
  (u.map fun z => z.1 * ∏ l,z.2 l (x l)).sum

def point (F : Fin n → X → ℚ) : Columns n X := [(1,F)]

def one : Columns n X := point fun _ _ => 1

def neg (u : Columns n X) : Columns n X := u.map fun z => (-z.1,z.2)

def times (u v : Columns n X) : Columns n X :=
  u.flatMap fun a => v.map fun b => (a.1*b.1,fun l x => a.2 l x*b.2 l x)

theorem cons (x : Fin n → X) (c : ℚ) (f : Fin n → X → ℚ) :
    value ((c,f)::u) x = c * (∏ l,f l (x l)) + value u x := by
  simp [value]

theorem plus (x : Fin n → X) : value (u++v) x = value u x + value v x := by
  simp [value]

theorem constant (x : Fin n → X) : value one x = 1 := by simp [value,one,point]

theorem minus (x : Fin n → X) : value (neg u) x = -value u x := by
  induction u with
  | nil => simp [value,neg]
  | cons a u ih =>
    rcases a with ⟨c,f⟩
    rw [show neg ((c,f)::u) = (-c,f)::neg u by rfl,cons,cons,ih]
    ring

theorem mul (x : Fin n → X) : value (times u v) x = value u x * value v x := by
  induction u with
  | nil => simp [value,times]
  | cons a u ih =>
    rcases a with ⟨c,f⟩
    rw [show times ((c,f)::u) v =
      (v.map fun b => (c*b.1,fun l t => f l t*b.2 l t)) ++ times u v by rfl,
      plus,ih,cons,add_mul]
    congr 1
    clear ih
    induction v with
    | nil => simp [value]
    | cons a v ih =>
      rcases a with ⟨b,g⟩
      rw [List.map_cons,cons,cons,prod_mul_distrib,ih]
      ring

def dot (u : Columns n X) (R : Fin n → Finset X) (W : Fin n → X → ℚ) : ℚ :=
  (u.map fun z => z.1 * ∏ l, ∑ x∈R l,z.2 l x * W l x).sum

theorem contract (R : Fin n → Finset X) (W : Fin n → X → ℚ) :
    (∑ x∈Fintype.piFinset R,value u x * ∏ l,W l (x l)) = dot u R W := by
  induction u with
  | nil => simp [value,dot]
  | cons a u ih =>
    rcases a with ⟨c,f⟩
    simp only [cons,add_mul,sum_add_distrib,ih]
    rw [show dot ((c,f)::u) R W =
      c * (∏ l, ∑ x∈R l,f l x * W l x) + dot u R W by simp [dot]]
    congr 1
    simp only [mul_assoc,←prod_mul_distrib,←mul_sum]
    rw [prod_univ_sum]

end Columns

namespace Columns
variable {X : Type}

def test (p : Fin n → X → Prop) : Columns n X :=
  point fun l x => Masks.ind (p l x)

theorem testEq (p : Fin n → X → Prop) (x : Fin n → X) :
    value (test p) x = Masks.ind (∀ l,p l (x l)) := by
  simp only [value,test,point,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,one_mul]
  by_cases h : ∀ l,p l (x l)
  · exact (prod_eq_one (fun l _ => by simp [Masks.ind,h l])).trans (by simp [Masks.ind,h])
  obtain ⟨l,hl⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ l) (by simp [Masks.ind,hl])).trans (by simp [Masks.ind,h])

def either (u v : Columns n X) : Columns n X := (u++v) ++ neg (times u v)

theorem eitherEq (p q : Fin n → X → Prop) (x : Fin n → X) :
    value (either (test p) (test q)) x = Masks.ind ((∀ l,p l (x l)) ∨ (∀ l,q l (x l))) := by
  rw [either,plus,plus,minus,mul,testEq,testEq]
  by_cases a : ∀ l,p l (x l) <;> by_cases b : ∀ l,q l (x l) <;> norm_num [Masks.ind,a,b]

def priorFail (v : X → View) (r : X → ℕ) (w : ℕ) (c : Bool) :
    Fin (n+1) → X → Prop :=
  Fin.cons (fun _ => True) fun _ x =>
    ¬(v x).visit ∧ ¬(v x).covers c ∧ ((v x).send → r x < w)

def priorCols (v : X → View) (r : X → ℕ) (w : ℕ) : Columns (n+1) X :=
  either (test (priorFail v r w false)) (test (priorFail v r w true))

theorem priorIff (v : X → View) (r : X → ℕ) (w : ℕ) (c : Bool) (x : Fin (n+1) → X) :
    (∀ l,priorFail v r w c l (x l)) ↔
    (¬ ∃ i : Fin n,(v (x i.succ)).visit) ∧ (¬ ∃ i : Fin n,(v (x i.succ)).covers c) ∧
      ¬ ∃ l,(original (v ∘ x)).sends l ∧ w ≤ r (x l) := by
  simp only [Fin.forall_fin_succ,Fin.exists_fin_succ,priorFail,original,Fin.cons_zero,
    Fin.cons_succ,Function.comp_apply,not_exists]
  grind

theorem priorEq (v : X → View) (r : X → ℕ) (w : ℕ) (x : Fin (n+1) → X) :
    value (priorCols v r w) x = Masks.ind (¬ (original (v ∘ x)).success (r ∘ x) w) := by
  rw [priorCols,eitherEq,priorIff,priorIff]
  congr 1
  apply propext
  simp only [Slot.success,original,Bool.forall_bool,Function.comp_apply]
  have logic (a b c d : Prop) :
      ((¬a ∧ ¬b ∧ ¬d) ∨ (¬a ∧ ¬c ∧ ¬d)) ↔ ¬((a ∨ b ∧ c) ∨ d) := by tauto
  exact logic _ _ _ _

end Columns

namespace Columns
variable {X : Type}

def postCols (g : Fin 3 ↪ Fin n) (v : X → View) (r : X → ℕ) (w : ℕ) :
    Columns (n+1) X :=
  test (Fin.cons (fun x => ¬(v x).visit ∧ ((v x).send → r x < w)) fun l x =>
    l ∉ Set.range g → ¬(v x).visit ∧ ((v x).send → r x < w))

theorem postEq (g : Fin 3 ↪ Fin n) (v : X → View) (r : X → ℕ) (w : ℕ)
    (x : Fin (n+1) → X) :
    value (postCols g v r w) x = Masks.ind (¬ (restarted g (v ∘ x)).success (r ∘ x) w) := by
  rw [postCols,testEq]
  congr 1
  apply propext
  simp only [Slot.success,restarted,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.cons_zero,
    Fin.cons_succ,Function.comp_apply,not_exists,not_and,not_le,not_or]
  grind

def complement (u : Columns n X) := one ++ neg u

theorem complementEq {u : Columns n X} {x : Fin n → X} {p : Prop}
    (h : value u x = Masks.ind (¬p)) :
    value (complement u) x = Masks.ind p := by
  rw [complement,plus,constant,minus,h]
  by_cases e : p <;> norm_num [Masks.ind,e]

end Columns

namespace Columns
variable {i : Fin 11}

abbrev Item (j : Fin 44) (i : Fin 11) := Trace (alignedStart j) × Digit i

def single (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) (w : Digit i) (t : ℕ) :
    Columns (n+1) (Item j i) :=
  if ht : t < alignedStart j then
    let v := fun x : Item j i => x.1 ⟨t,ht⟩
    let r := fun x : Item j i => digitAt i.val x.2 t
    let a := priorCols (n:=n) v r (digitAt i.val w t)
    let b := postCols g v r (digitAt i.val w t)
    if t < j.val then complement a
    else if t = j.val then a
    else if e = 0 ∨ t < j.val+e then complement b
    else if t = j.val+e then b
    else one
  else one

theorem singleEq (g : Fin 3 ↪ Fin n) (e : ℕ) (w : Digit i) (t : ℕ)
    (x : Fin (n+1) → Item j i) :
    value (single j g e w t) x =
      Masks.ind (accepts (schedule j g e (Prod.fst ∘ x)) (i:=i) (Prod.snd ∘ x,w) t) := by
  simp only [single,accepts,schedule]
  split_ifs
  · exact complementEq (priorEq _ _ _ x)
  · exact priorEq _ _ _ x
  · exact complementEq (postEq _ _ _ _ x)
  · exact postEq _ _ _ _ x
  all_goals rw [constant];simp [Demand.admits,Masks.ind]

def word (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) (w : Digit i) :
    List ℕ → Columns (n+1) (Item j i)
  | [] => one
  | t::ts => times (single j g e w t) (word j g e w ts)

theorem wordEq (g : Fin 3 ↪ Fin n) (e : ℕ) (w : Digit i) (ts : List ℕ)
    (x : Fin (n+1) → Item j i) :
    value (word j g e w ts) x =
      Masks.ind ((Prod.snd ∘ x,w) ∈ kept i (schedule j g e (Prod.fst ∘ x)) ts []) := by
  simp only [memKept,fails,List.not_mem_nil,false_implies]
  induction ts with
  | nil => simp [word,constant,Masks.ind]
  | cons t ts ih =>
    rw [word,mul,ih,singleEq,List.forall_mem_cons]
    unfold Masks.ind
    split_ifs <;> first | norm_num1; done | tauto


theorem raw (i : Fin 11) (m : ℕ → Demand n) (ts : List ℕ) :
    (total i m ts [] : ℚ) =
    ∑ w : Digit i, ∑ x : Fin n → Digit i, Masks.ind ((x,w) ∈ kept i m ts []) := by
  rw [←count,sum_comm,←Fintype.sum_prod_type']
  simp [Masks.ind]

/-- Sum over the target digit outside the signed expansion. Inside each term
only single-label sums remain, even for simultaneous pair requirements. -/
theorem collapse (i : Fin 11) (g : Fin 3 ↪ Fin n) (e : ℕ) (ts : List ℕ)
    (R : Fin (n+1) → Finset (Trace (alignedStart j)))
    (W : Fin (n+1) → Trace (alignedStart j) → ℚ) :
    (∑ x∈Fintype.piFinset R,(total i (schedule j g e x) ts []:ℚ) * ∏ l,W l (x l)) =
      ∑ w : Digit i, dot (word j g e w ts)
        (fun l => R l ×ˢ univ) (fun l z => W l z.1) := by
  simp_rw [raw,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [←contract,←sum_product']
  refine sum_bij' (fun p _ l => (p.1 l,p.2 l))
    (fun x _ => (Prod.fst ∘ x,Prod.snd ∘ x)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact Fintype.mem_piFinset.mpr fun l =>
      mem_product.mpr ⟨Fintype.mem_piFinset.mp (mem_product.mp hp).1 l,mem_univ _⟩
  · intro x hx
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun l =>
      (mem_product.mp (Fintype.mem_piFinset.mp hx l)).1,mem_univ _⟩
  · intro p _
    rfl
  · intro x _
    rfl
  intro p _
  rw [wordEq]
  rfl

#print axioms collapse

#print axioms wordEq
#print axioms contract
end Columns

end WordCount
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
