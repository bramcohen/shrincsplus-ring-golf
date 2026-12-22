import Uniform2754ChainThreeColumns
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


namespace Columns
variable {X Y : Type} [Fintype Y]

def marginal (u : Columns n (X × Y)) : Columns n X :=
  u.map fun z => (z.1,fun l x => ∑ y : Y,z.2 l (x,y))

theorem marginalEq (u : Columns n (X × Y)) (x : Fin n → X) :
    value (marginal u) x = ∑ y : Fin n → Y,value u (fun l => (x l,y l)) := by
  induction u with
  | nil => simp [value,marginal]
  | cons z u ih =>
    obtain ⟨c,f⟩ := z
    rw [show marginal ((c,f)::u) =
      (c,fun l v => ∑ y : Y,f l (v,y)) :: marginal u by rfl]
    simp only [cons,ih,sum_add_distrib,←mul_sum]
    rw [Fintype.prod_sum]

omit [Fintype Y] in
def collect (A : Finset Y) (f : Y → Columns n X) : Columns n X := A.toList.flatMap f

omit [Fintype Y] in
theorem collectEq (A : Finset Y) (f : Y → Columns n X) (x : Fin n → X) :
    value (collect A f) x = ∑ a∈A,value (f a) x := by
  have aux (l : List Y) : value (l.flatMap f) x = (l.map fun a => value (f a) x).sum := by
    induction l with
    | nil => simp [value]
    | cons a l ih => rw [List.flatMap_cons,plus,ih,List.map_cons,List.sum_cons]
  rw [collect,aux]
  simp

def block (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) (i : Fin 11) :=
  collect univ fun w : Digit i => marginal (word j g e w (WordCount.times (alignedStart j) i))

abbrev History (j : Fin 44) := Trace (alignedStart j)

theorem blockEq (g : Fin 3 ↪ Fin n) (e : ℕ) (i : Fin 11) (x : Fin (n+1) → History j) :
    value (block j g e i) x =
      total i (schedule j g e x) (WordCount.times (alignedStart j) i) [] := by
  rw [block,collectEq,raw]
  apply sum_congr rfl
  intro w _
  rw [marginalEq]
  apply sum_congr rfl
  intro y _
  exact wordEq g e w _ (fun l => (x l,y l))

def allWords (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) :
    List (Fin 11) → Columns (n+1) (History j)
  | [] => one
  | i::is => times (block j g e i) (allWords j g e is)

theorem allEq (g : Fin 3 ↪ Fin n) (e : ℕ) (x : Fin (n+1) → History j) :
    value (allWords j g e univ.toList) x =
      ((∏ i : Fin 11,total i (schedule j g e x) (WordCount.times (alignedStart j) i) [] : ℕ):ℚ) := by
  have aux (l : List (Fin 11)) : value (allWords j g e l) x =
      ((l.map fun i => total i (schedule j g e x) (WordCount.times (alignedStart j) i) []).prod:ℕ) := by
    induction l with
    | nil => simp [allWords,constant]
    | cons i l ih => simp only [allWords,mul,blockEq,ih,List.map_cons,List.prod_cons,Nat.cast_mul]
  rw [aux]
  simp


open Opening Coins.Account.CarrierPaid
open Reentry.Uniform2754.HighSource.Rolling

def foldColumns (u : Columns n X) (R : Fin n → Finset X) (H : Fin n → Bool)
    (W : Fin n → X → Lane → ℚ) (f : Census → ℚ) : ℚ :=
  (u.map fun z => z.1 * Opening.fold n H
    (fun l lane => ∑ x∈R l,z.2 l x * W l x lane) f).sum

theorem foldColumnsEq (u : Columns n X) (R : Fin n → Finset X) (H : Fin n → Bool)
    (W : Fin n → X → Lane → ℚ) (f : Census → ℚ) :
    (∑ x∈Fintype.piFinset R,value u x * Opening.fold n H (fun l => W l (x l)) f) =
      foldColumns u R H W f := by
  simp_rw [Opening.foldEq,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [←sum_mul]
  have eval (a : Lanes n) :
      (∑ x∈Fintype.piFinset R, value u x * ∏ l,W l (x l) (a l)) =
      dot u R (fun l x => W l x (a l)) := contract (u:=u) R (fun l x => W l x (a l))
  simp_rw [eval]
  clear eval
  induction u with
  | nil => simp [dot,foldColumns]
  | cons z u ih =>
    simp only [dot,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [foldColumns,List.map_cons,List.sum_cons,Opening.foldEq,mul_sum,mul_assoc]

#print axioms foldColumnsEq

#print axioms allEq
end Columns

end WordCount
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
