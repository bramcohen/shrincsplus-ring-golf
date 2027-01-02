import Alias29ContactsPairPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000
section
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]
variable (q R Z D : ℕ) (A : ℕ → ℕ → ℚ)
def row (q R Z D : ℕ) (A : ℕ → ℕ → ℚ) :=
  ∑ n ∈ range ((q+1)^2), let e := n%(q+1); let l := n/(q+1)
    (unpack R Z n:ℚ) / (D:ℚ)^(e+l) * A e l

theorem rowEq (ρ : H → Bool → ℕ) (h : Fintype.card H ≤ q)
    (s : (∏ j, (1+ρ j false+ρ j true)) < R) :
    row q R (code ρ q R) D A = ∑ p, (ticks ρ p:ℚ) /
      (D:ℚ)^(load p false+load p true) * A (load p false) (load p true) := by
  have w : ∀ p ∈ (univ : Finset (Pick H)), address q p ∈ range ((q+1)^2) :=
    fun p _ => mem_range.mpr (addrMax q h p)
  rw [row,←sum_fiberwise_of_maps_to w]
  apply sum_congr rfl
  intro n hn; dsimp only
  rw [getCode ρ q R h s n (mem_range.mp hn),atDegree,Nat.cast_sum,sum_div,sum_mul]
  apply sum_congr rfl
  intro p hp
  have v := (loadMax p false).trans h
  have e : load p false < q+1 := by omega
  rw [←(mem_filter.mp hp).2,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt e,zero_add]

structure Capacity (g : H → Status) (u b q R Z D : ℕ) : Prop where
  positive : 0 < D
  size : Fintype.card H ≤ q
  rates : ∃ ρ : H → Bool → ℕ,
    (∀ j d, sideRate (g j) u b (some d) * D ≤ ρ j d) ∧
    (∏ j, (1+ρ j false+ρ j true)) < R ∧ code ρ q R = Z

theorem stepBound (g : H → Status) (u b : ℕ) (F : Local H) (i j : Bool)
    (c : Capacity g u b q R Z D)
    (h : ∀ p, weight g u b p ≠ 0 →
       avg (fun x => panel g u b x F i j p) ≤ A (load p false) (load p true))
    (pos : ∀ e l, 0 ≤ A e l) :
    avg (fun x => linear u b x defer F i j g) ≤ row q R Z D A := by
  obtain ⟨d,m,ρ,v,s,rfl⟩ := c
  rw [activeMean,rowEq q R D A ρ m s]
  apply sum_le_sum
  intro p _
  have y := priceTicks ρ D d g u b v p
  have z : 0 ≤ weight g u b p := prod_nonneg fun _ _ => rateNonneg ..
  by_cases w : weight g u b p=0
  · rw [w,zero_mul];exact mul_nonneg (z.trans y) (pos ..)
  exact (mul_le_mul_of_nonneg_left (h p w) z).trans (mul_le_mul_of_nonneg_right y (pos ..))
#print axioms stepBound
end

open Contacts Paths Finset
open scoped Classical
structure Window where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
deriving DecidableEq, Repr

variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {r : H → Choice}

def atAge (b : ℕ) (g : H → Status) (a : ℕ) := univ.filter fun j => ageAt b (g j) = a
def budget (t : ℕ) := if t=0 then 1 else if t=1 then 2 else 4
def coveredBy (b : ℕ) (g : H → Status) (a t : ℕ) :=
  ∀ j, ageAt b (g j)=a → badge (g j) ≤ budget t
def advanceWindow (w : Window) (q a i hit : ℕ) : Window :=
  let rem := min w.y (q-w.x-a)
  ⟨i,min 4 (a-i),w.x,rem,hit,w.tx,if rem=0 then 0 else w.ty⟩
def within (a t : ℕ) := a≤4 ∧ t≤2 ∧ (a=0 → t=0)
structure Fits (b : ℕ) (g : H → Status) (w : Window) : Prop where
  reach : Restrict b g
  k : (atAge b g 0).card = w.k
  x : min 4 (atAge b g 1).card = w.x
  y : min 4 (atAge b g 2).card = w.y
  z : min 4 (atAge b g 3).card ≤ w.z
  tx : coveredBy b g 1 w.tx
  ty : coveredBy b g 2 w.ty
  tz : coveredBy b g 3 w.tz
  capX : within w.x w.tx
  capY : within w.y w.ty
  capZ : within w.z w.tz
  size : w.k + w.x + w.y + w.z ≤ Fintype.card H

def engaged (r : H → Choice) := univ.filter fun j => (r j).shape ≠ .dark
def stays (r : H → Choice) := (univ.filter fun j =>
  (r j).shape ≠ .dark ∧ ((r j).shape.atSlot 3).live=true).card

theorem validBand {u : ℕ} (h : weight g u b (pickBand g r) ≠ 0)
    (j : H) (e : ageAt b (g j) = 1) : (r j).shape=.dark := by
  by_contra v
  apply h
  apply prod_eq_zero (mem_univ j)
  rw [pickBand,band]
  cases y : g j with
  | centered | pending => simp [y,ageAt] at e
  | released t i rad m =>
    rw [y] at e
    change min 4 (b-t)=1 at e
    simp [Status.live,v,sideRate,Status.rate,enter,show b-t≤1 by omega]

theorem disjointOne {u : ℕ} (h : weight g u b (pickBand g r) ≠ 0) :
    Disjoint (atAge b g 1) (engaged r) := by
  apply disjoint_left.mpr
  intro j a c
  exact (mem_filter.mp c).2 (validBand h j (mem_filter.mp a).2)

theorem moveCount (h : Restrict b g)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    (engaged r).card = (atAge b g 0).card + load (pickBand g r) false + load (pickBand g r) true := by
  simp only [engaged,load,atAge,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [(legalAge (h.1 j)).1,pickBand,band]
  by_cases e : (r j).shape=.dark
  · simp [e,l _ e]
  by_cases f : (g j).live=true <;> by_cases y : 2≤(r j).shape.first <;> simp [e,f,y]

#print axioms disjointOne
#print axioms moveCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
