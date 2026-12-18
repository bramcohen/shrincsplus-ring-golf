import Alias29Joint
namespace Short2755.Primary.RootGame.Alias29
open Finset Moment
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

abbrev Site := Fin 2049
abbrev Cursor := ℕ × Site
def step (x : Site) (b : Bool) : Site := ⟨(2*x.val+b.toNat)%2049, Nat.mod_lt _ (by decide)⟩
def advance (c : Cursor) (b : Bool) : Cursor := (c.1+1, step c.2 b)
theorem distinct (x : Site) : step x false ≠ step x true := by
  intro h
  have e := congrArg Fin.val h
  simp [step] at e
  omega

variable {H : Type} [Fintype H]
structure Tapes (H : Type) where
  pos : H → ℕ → Site
  dir : H → ℕ → Bool
  follows : ∀ h t, pos h (t+1) = step (pos h t) (dir h t)

namespace Tapes
variable (p : Tapes H)
def count (c : Cursor) := ∑ h, if p.pos h c.1 = c.2 then 1 else 0

def incoming (c : Cursor) (h : H) : ℕ :=
  if p.pos h c.1 = c.2 then 0
  else if p.pos h (c.1+1) = step c.2 false ∨ p.pos h (c.1+1) = step c.2 true then 1 else 0

theorem conservation (c : Cursor) :
    p.count (advance c false) + p.count (advance c true) = p.count c + ∑ h, p.incoming c h := by
  unfold count incoming advance
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have d := distinct c.2
  by_cases e : p.pos h c.1 = c.2
  · rw [p.follows,e]
    cases p.dir h c.1 <;> simp [d,Ne.symm d]
  · by_cases f : p.pos h (c.1+1) = step c.2 false
    · simp [e,f,d]
    · simp [e,f]

theorem increments (c : Cursor) :
    added p.count advance c = ∑ h, p.incoming c h := by
  rw [added, p.conservation, Nat.add_sub_cancel_left]

theorem allOwners : ∑ x : Site, p.count (0,x) = Fintype.card H := by
  unfold count
  rw [sum_comm]
  simp
end Tapes

variable {S : Type} (k : S → ℕ) (next : S → Bool → S)
def stop : (n : ℕ) → S → (Fin n → Bool) → S
  | 0,i,_ => i
  | n+1,i,w => stop n (next i (w 0)) (fun j => w j.succ)
def entries : (n : ℕ) → S → (Fin n → Bool) → ℕ
  | 0,_,_ => 0
  | n+1,i,w => added k next i + entries n (next i (w 0)) (fun j => w j.succ)
def active : (n : ℕ) → S → (Fin n → Bool) → Prop
  | 0,i,_ => k i ≠ 0
  | n+1,i,w => k i ≠ 0 ∧ active n (next i (w 0)) (fun j => w j.succ)

theorem exactCredit (n : ℕ) (i : S) (w : Fin n → Bool) (h : active k next n i w) :
    credit k next n i w = (k (stop next n i w) : ℚ) / 2^(entries k next n i w) := by
  induction n generalizing i with
  | zero => simp [credit,entries,stop]
  | succ n ih =>
    rw [active] at h
    rw [credit,if_neg h.1,ih _ _ h.2,entries,stop,pow_add]
    ring

theorem occupied (n : ℕ) (i : S) (w : Fin n → Bool) :
    credit k next n i w ≠ 0 ↔ active k next n i w := by
  induction n generalizing i with
  | zero => simp [credit,active]
  | succ n ih =>
    rw [credit,active]
    by_cases e : k i = 0
    · simp [e]
    simp [e,div_eq_mul_inv,ih]
#print axioms Tapes.increments
#print axioms exactCredit
end
end Short2755.Primary.RootGame.Alias29
