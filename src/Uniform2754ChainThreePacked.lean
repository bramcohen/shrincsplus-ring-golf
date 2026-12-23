import Uniform2754ChainThreeExternal
import Uniform2754ChainThreeShort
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

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept


namespace Opening


open WordCount.Columns
open Coins.Account.Colors


theorem assignAt (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (a b : Fin (n+1) → Bool)
    (i : Fin (n+1)) (hi : a i = b i) :
    assign j s hj g k u p a i = assign j s hj g k u p b i := by
  cases i using Fin.cases <;> simp only [assign,Fin.cases_zero,Fin.cases_succ,hi]

def lamps (a : Lanes n) (i : Fin n) := decide (a i = .centered)

theorem onlyLamps (H : Fin n → Bool) (a : Lanes n) :
    a ∈ startSet H ↔ lamps a = H := by
  rw [startIff,funext_iff]
  apply forall_congr'
  intro i
  cases h : H i <;> simp [lamps]

local instance : Fintype Lane :=
  ⟨{.centered,.a,.b,.c,.d,.none}, fun l => by cases l <;> simp⟩

def freeFold : (n : ℕ) → (Fin n → Lane → ℚ) → (Census → ℚ) → ℚ
  | 0,_,f => f ⟨0,0,0,0,0⟩
  | n+1,r,f => freeFold n (fun i => r i.succ) (fun z => ∑ l,r 0 l * f (update l z))

theorem freeFoldEq (r : Fin n → Lane → ℚ) (f : Census → ℚ) :
    freeFold n r f = ∑ a : Lanes n, (∏ i,r i (a i)) * f (Coins.Account.census a) := by
  induction n generalizing f with
  | zero => simp [freeFold,Coins.Account.census]
  | succ n ih =>
    rw [freeFold,ih,← (Fin.consEquiv (fun _ : Fin (n+1) => Lane)).sum_comp,
      Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    have c : Coins.Account.census ((Fin.consEquiv (fun _ : Fin (n+1) => Lane)) (l,a)) =
        update l (Coins.Account.census a) := consCount l a
    simp only [Fin.consEquiv_apply,c,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    ring

theorem collectLamps (H : (Fin n → Bool) → Fin n → Bool)
    (r : (Fin n → Bool) → Fin n → Lane → ℚ) (f : Census → ℚ) :
    (∑ b : Fin n → Bool, if b = H b then fold n (H b) (r b) f else 0) =
      ∑ a : Lanes n, if lamps a = H (lamps a) then
        (∏ i,r (lamps a) i (a i)) * f (Coins.Account.census a) else 0 := by
  have one (b : Fin n → Bool) :
      (if b = H b then fold n (H b) (r b) f else 0) =
      ∑ a : Lanes n, if lamps a = b then
        (if b = H b then (∏ i,r b i (a i)) * f (Coins.Account.census a) else 0) else 0 := by
    by_cases e : b = H b
    · rw [if_pos e,foldEq,← sum_filter]
      simp only [if_pos e]
      have sets : startSet (H b) = univ.filter fun a => lamps a = b := by
        ext a
        rw [onlyLamps,mem_filter,← e]
        simp
      rw [sets]
    simp [e]
  simp_rw [one]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp

def merged (H : (Fin n → Bool) → Fin n → Bool)
    (r : (Fin n → Bool) → Fin n → Lane → ℚ) (i : Fin n) (l : Lane) :=
  let b := fun _ : Fin n => decide (l = .centered)
  if b i = H b i then r b i l else 0

theorem mergeEq (H : (Fin n → Bool) → Fin n → Bool)
    (r : (Fin n → Bool) → Fin n → Lane → ℚ) (f : Census → ℚ)
    (loc : ∀ b c i, b i = c i → H b i = H c i ∧ r b i = r c i) :
    (∑ b : Fin n → Bool, if b = H b then fold n (H b) (r b) f else 0) =
      freeFold n (merged H r) f := by
  rw [collectLamps,freeFoldEq]
  apply sum_congr rfl
  intro a _
  have eq (i : Fin n) : merged H r i (a i) =
      if lamps a i = H (lamps a) i then r (lamps a) i (a i) else 0 := by
    let b := fun _ : Fin n => decide (a i = .centered)
    obtain ⟨e,g⟩ := loc b (lamps a) i rfl
    unfold merged
    dsimp only
    rw [show H (fun _ => decide (a i = .centered)) i = _ from e,
      show r (fun _ => decide (a i = .centered)) i = _ from g]
    rfl
  split
  next h =>
    congr 1
    exact prod_congr rfl fun i _ => (eq i).trans (if_pos (congrFun h i)) |>.symm
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) ((eq i).trans (if_neg hi)),zero_mul]

#print axioms mergeEq

abbrev Term (n : ℕ) (j : Fin 44) :=
  ℚ × (Fin (n+1) → WordCount.Columns.History j → ℚ)

def prices (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3) (u : Fin 64)
    (p : Atom n) (r : HeadBits j) (t : Term n j) (b : Fin (n+1) → Bool) (i : Fin (n+1))
    (l : Lane) :=
  ∑ x ∈ localRows s hj g k u p r b i, t.2 i x * feeAt s hj g k u p r b i x l

theorem pricesLocal (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (u : Fin 64) (p : Atom n) (r : HeadBits j) (t : Term n j)
    (b c : Fin (n+1) → Bool) (i : Fin (n+1)) (hi : b i = c i) :
    litFor s hj g k u p b i = litFor s hj g k u p c i ∧
      prices s hj g k u p r t b i = prices s hj g k u p r t c i := by
  have h := assignAt s hj g k u p b c i hi
  constructor
  · simp only [litFor,h]
  funext l
  simp only [prices,localRows,feeAt,labelSeeds,h]
  rfl

def grouped (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3) (u : Fin 64)
    (p : Atom n) (r : HeadBits j) (F : Census → ℚ) (ts : List (Term n j)) :=
  (ts.map fun t => t.1 * freeFold (n+1)
    (merged (litFor s hj g k u p) (prices s hj g k u p r t)) F).sum

theorem groupedEq (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3) (u : Fin 64)
    (p : Atom n) (r : HeadBits j) (F : Census → ℚ) (ts : List (Term n j)) :
    (∑ b, if b = litFor s hj g k u p b then
        foldColumns ts (localRows s hj g k u p r b) (litFor s hj g k u p b)
          (feeAt s hj g k u p r b) F else 0) = grouped s hj g k u p r F ts := by
  induction ts with
  | nil => simp [foldColumns,grouped]
  | cons t ts ih =>
    have e := mergeEq _ _ F (pricesLocal s hj g k u p r t)
    simp only [foldColumns,grouped,List.map_cons,List.sum_cons] at ih ⊢
    rw [← ih,← e,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    split
    · rfl
    · simp

def packed (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) (r : HeadBits j) (F : Census → ℚ) :=
  scalar n k * (freeDigits n j * ∑ u,grouped s hj g k u p r F (shortWords j g p.1.val))

theorem packedEq (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) (r : HeadBits j) (F : Census → ℚ) :
    externalSum s hj g k p r F = packed s hj g k p r F := by
  rw [externalSum,choicesAt,sum_filter,Fintype.sum_prod_type,packed]
  simp_rw [← groupedEq,envelope,shortFold,mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun b _ => by split <;> simp

#print axioms packedEq

end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
