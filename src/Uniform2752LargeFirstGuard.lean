import Uniform2752LargeFirstWitness
import Alias29ContactsKeys
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace UnionLaw

abbrev Mask := Finset (Fin 4)

def extend (r h : Mask → ℕ) (D : Mask) :=
  ∑ A, ∑ B, if A ∪ B = D then r A * h B else 0

variable {X : Type} [Fintype X]

def hist (f : X → Mask) (D : Mask) := ∑ x, if f x = D then 1 else 0

theorem hist_sum (f : X → Mask) (p : Mask → ℕ) :
    ∑ D, hist f D * p D = ∑ x, p (f x) := by
  simp only [hist,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem extend_sum (r h p : Mask → ℕ) :
    ∑ D, extend r h D * p D = ∑ A, r A * ∑ B, h B * p (A ∪ B) := by
  simp only [extend,sum_mul,ite_mul,zero_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  simp

def gather {n : ℕ} (f : X → Mask) (v : Fin n → X) := univ.biUnion fun i => f (v i)

def start (D : Mask) : ℕ := if D = ∅ then 1 else 0

def iterate (h : Mask → ℕ) : ℕ → Mask → ℕ
  | 0 => start
  | n+1 => extend h (iterate h n)

theorem iter_sum (f : X → Mask) (n : ℕ) (p : Mask → ℕ) :
    ∑ D, iterate (hist f) n D * p D = ∑ v : Fin n → X, p (gather f v) := by
  induction n generalizing p with
  | zero => simp [iterate,start,gather,ite_mul]
  | succ n ih =>
    simp only [iterate]
    rw [extend_sum,hist_sum,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X))
      (fun v => p (gather f v)),Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [ih]
    refine sum_congr rfl fun v _ => congrArg p ?_
    ext i
    simp [gather,Fin.exists_fin_succ,Fin.consEquiv_apply]

def win (D : Mask) := if D = univ then (1 : ℕ) else 0

def count {Y : Type} [Fintype Y] (f : X → Mask) (g : Y → Mask) (c h : ℕ) :=
  extend (iterate (hist f) c) (iterate (hist g) h) univ

theorem exact_count {Y : Type} [Fintype Y] (f : X → Mask) (g : Y → Mask) (c h : ℕ) :
    count f g c h = ∑ u : Fin c → X, ∑ v : Fin h → Y,
      win (gather f u ∪ gather g v) := by
  let a := iterate (hist f) c
  let b := iterate (hist g) h
  have eq : count f g c h = ∑ D, extend a b D * win D := by
    simp [win,mul_ite,count,a,b]
  rw [eq,extend_sum]
  unfold a b
  rw [iter_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [iter_sum]

end UnionLaw

namespace UnionLaw

def guardTerm (cnt : ℕ → ℕ → ℕ) (c r h : ℕ) : ℚ :=
  (cnt c h : ℚ) / (1020^(1+c+h) * (h.factorial : ℚ)) * ((r : ℚ)/2048)^h

def guardPrice (cnt : ℕ → ℕ → ℕ) (c r : ℕ) : ℚ :=
  min 1 (∑ h : Fin 5, guardTerm cnt c r h.val)

theorem guardPrice0 (cnt : ℕ → ℕ → ℕ) (c r : ℕ) : 0 ≤ guardPrice cnt c r := by
  refine le_min zero_le_one (sum_nonneg fun h _ => ?_)
  unfold guardTerm
  positivity

theorem guardPrice_mono (cnt : ℕ → ℕ → ℕ) (c : ℕ) {r s : ℕ} (le : r ≤ s) :
    guardPrice cnt c r ≤ guardPrice cnt c s := by
  refine min_le_min le_rfl (sum_le_sum fun h _ => ?_)
  unfold guardTerm
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast le)
      (by positivity)) _) (by positivity)

end UnionLaw

namespace UnionLaw

open Contacts PhysicalRanks
abbrev Outside := ↥Witness.offsets × Column

def siteOf (o : ↥Witness.offsets) : Site := ⟨o.val.toNat % 2049,Nat.mod_lt _ (by decide)⟩

def supply (a b : End) : Mask := univ.filter (Contacts.Masks.supplies a b)

theorem translate (x y : Site) (u v : Column) :
    supply (realize (x+y) u) (realize x v) = supply (realize y u) (realize 0 v) := by
  ext i
  have eq := suppliesAdd x (realize y u) (realize 0 v) i
  have base : liftBy x (realize 0 v) = realize x v := by simp [liftBy,realize]
  rw [base,show liftBy x (realize y u) = realize (x+y) u by rfl] at eq
  simpa only [supply,mem_filter,mem_univ,true_and] using eq

def inner (t y : Column) := supply (realize 0 y) (realize 0 t)

def outer (t : Column) (y : Outside) := supply (realize (siteOf y.1) y.2) (realize 0 t)

def drawn {c h : ℕ} (x : Site) (u : Fin c → Column) (v : Fin h → Outside) :
    Fin c ⊕ Fin h → End :=
  Sum.elim (fun i => realize x (u i)) (fun j => realize (x + siteOf (v j).1) (v j).2)

theorem full {c h : ℕ} (x : Site) (u : Fin c → Column) (v : Fin h → Outside) (t : Column) :
    gather (inner t) u ∪ gather (outer t) v = univ ↔ Guard (drawn x u v) (realize x t) := by
  rw [Contacts.Masks.splitGuard,eq_univ_iff_forall]
  have home (a : Column) : supply (realize x a) (realize x t) = inner t a := by
    simpa [inner] using translate x 0 a t
  refine forall_congr' fun i => ?_
  simp only [gather,mem_union,mem_biUnion,mem_univ,true_and,Sum.exists,drawn,Sum.elim_inl,
    Sum.elim_inr]
  have mem (a b : End) : Contacts.Masks.supplies a b i ↔ i ∈ supply a b := by simp [supply]
  simp only [mem,home,translate,outer]

def guardCounts (c h : ℕ) := ∑ t, count (inner t) (outer t) c h

theorem columns (x : Site) (c h : ℕ) :
    guardCounts c h = ∑ t : Column, ∑ u : Fin c → Column, ∑ v : Fin h → Outside,
      if Guard (drawn x u v) (realize x t) then 1 else 0 := by
  unfold guardCounts
  simp only [exact_count,win,full x]

end UnionLaw

#print axioms UnionLaw.columns
#print axioms UnionLaw.guardPrice_mono
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
