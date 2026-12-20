import Uniform2754HighSourceOrderedEventOrdTransferCounts

/-! Project raw child requests onto their site totals. A mark outside
the prescribed set never disappears. At a prescribed mark there is
no hidden alternative. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

def demand (y : RequestRow) (c : Site) : ℕ :=
  (if c ∈ y.marks then 1 else 0) + y.hidden c

abbrev TestRow := RequestRow → ℕ
abbrev TestLoad := (Site → ℕ) → ℕ

def charge {α : Type} (s : List α) (f : α → ℕ) := (s.map f).sum

theorem charge_flat {α β : Type} (s : List α) (k : α → List β) (f : β → ℕ) :
    charge (s.flatMap k) f = charge s (fun a => charge (k a) f) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [charge,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢; rw [ih]

def bump (c : Site) (m : Site → ℕ) (y : Site) := (if y = c then 1 else 0) + m y

theorem demand_hide (y : RequestRow) (c : Site) :
    demand (hide y c) = bump c (demand y) := by
  funext z
  simp only [demand,hide,bump]
  exact Nat.add_left_comm _ _ _

theorem demand_mark (y : RequestRow) (c : Site) (h : c ∉ y.marks) :
    demand (showMark y c) = bump c (demand y) := by
  funext z
  by_cases hz : z = c
  · subst z
    simp [demand,showMark,bump,h]
  · simp [demand,showMark,bump,hz]

def Dominated (S : Slice) (g : TestRow) (f : TestLoad) : Prop :=
  ∀ y, g y ≤ if y.marks ⊆ S then f (demand y) else 0

variable (R : ℕ → Slice) (P : Finset Pin) (t : ℕ)

def allowed (x c : Site) : Prop :=
  c ∉ R (t+1) ∧ ((t+1,c) ∈ P → canonLeg (R t) P t x c)

def oneChild (x c : Site) (f : TestLoad) : TestLoad :=
  fun m => if allowed R P t x c then f (bump c m) else 0

theorem one_child {S : Slice} (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ S)
    (x c : Site) {g : TestRow} {f : TestLoad} (h : Dominated S g f) :
    Dominated S (fun y => charge (takeChild R P t x c y) g) (oneChild R P t x c f) := by
  intro y
  by_cases hr : c ∈ R (t+1)
  · simp [charge,takeChild,hr]
  have hm := h (showMark y c)
  simp only [showMark,insert_subset_iff] at hm
  by_cases hp : c ∈ S
  · by_cases hc : canonLeg (R t) P t x c
    · by_cases hy : c ∈ y.marks
      · simp [charge,takeChild,hr,hs,hp,hc,hy]
      · have h' := h (showMark y c)
        rw [demand_mark _ _ hy] at h'
        simpa [charge,takeChild,hr,hs,hp,hc,hy,oneChild,allowed,showMark,insert_subset_iff] using h'
    · simp [charge,takeChild,hr,hs,hp,hc]
  · have hz : g (showMark y c) = 0 := Nat.eq_zero_of_le_zero (by simpa [hp,showMark] using! hm)
    have h' := h (hide y c)
    rw [demand_hide] at h'
    by_cases hc : canonLeg (R t) P t x c <;> by_cases hy : c ∈ y.marks <;>
      simpa [charge,takeChild,hr,hs,hp,hc,hy,oneChild,allowed,hz,hide] using! h'

#print axioms one_child
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! Forget marks after restricting each marked child to its canonical
parent. This only increases the number of realisations of a target. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

variable (R : ℕ → Slice) (P : Finset Pin) (t : ℕ)

def oneFork (x : Site) (r : Bool) (f : TestLoad) : TestLoad :=
  let a := oneChild R P t x (step x false)
  let b := oneChild R P t x (step x true)
  fun m => (if r then 0 else f m) + a f m + b f m + b (a f) m

theorem one_fork {S : Slice} (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ S)
    (x : Site) (r : Bool) {g : TestRow} {f : TestLoad} (h : Dominated S g f) :
    Dominated S (fun y => charge (takeFork R P t x r y) g) (oneFork R P t x r f) := by
  have ha := one_child R P t hs x (step x false) h
  have hb := one_child R P t hs x (step x true) h
  have hab := one_child R P t hs x (step x true) ha
  intro y
  have app (a b : List RequestRow) : charge (a ++ b) g = charge a g + charge b g := by
    simp [charge]
  unfold takeFork oneFork
  dsimp only
  rw [app,app,app,charge_flat]
  specialize ha y
  specialize hb y
  specialize hab y
  specialize h y
  by_cases hy : y.marks ⊆ S <;> cases r <;>
    simp only [hy,if_true,if_false,Bool.false_eq_true] at * <;>
    simp only [charge,List.map_nil,List.map_singleton,List.sum_nil,List.sum_singleton] at * <;> omega

def bill : List (Site × Bool) → TestLoad → ℕ
  | [], f => f (fun _ => 0)
  | (x,r)::xs, f => bill xs (oneFork R P t x r f)

theorem enum_le_bill {S : Slice} (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ S)
    (s : List (Site × Bool)) {g : TestRow} {f : TestLoad} (h : Dominated S g f) :
    charge (enumerateRows R P t s) g ≤ bill R P t s f := by
  induction s generalizing g f with
  | nil =>
    have hz : demand (pureWord ∅) = fun _ => 0 := by funext c; simp [demand,pureWord]
    have h' := h (pureWord ∅)
    rw [hz] at h'
    simpa [bill,enumerateRows,charge,pureWord] using h'
  | cons p s ih =>
    obtain ⟨x,r⟩ := p
    rw [enumerateRows,charge_flat,bill]
    exact ih (one_fork R P t hs x r h)

local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

def atDemand (y : RequestRow) : TestLoad :=
  fun m => if m = demand y then 1 else 0

theorem routes_le_bill (x y : RequestRow)
    (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ y.marks) :
    copies (routes R P t x) y ≤ bill R P t (slots (R t) x) (atDemand y) := by
  let g : TestRow := fun z => if z = y then 1 else 0
  have h : Dominated y.marks g (atDemand y) := by
    intro z
    by_cases hz : z = y
    · subst z; simp [g,atDemand]
    · simp [g,hz]
  have hc (s : List RequestRow) : copies s y = charge s g := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      by_cases ha : a = y <;> simp [copies,charge,g,ha,add_comm] at ih ⊢ <;> omega
  rw [hc]
  exact enum_le_bill R P t hs _ h

#print axioms routes_le_bill
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
