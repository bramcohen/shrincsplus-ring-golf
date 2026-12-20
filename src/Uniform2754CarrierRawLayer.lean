import Uniform2754CarrierRawPrefix
import Uniform2754CarrierRestore

/-! Certify the suffix tables once per slot. Every row gives both the
mass at one and the requested prefix at the working base. -/
namespace Uniform2754.CarrierRawMenu
open CarrierDerivative

abbrev Table := ℕ → ℕ × ℕ

def baseRow (B L : ℕ) : Table := fun _ => (1,1 % B^L)

def closed (n : ℕ) (f : Slot) : Slot := fun a => if a < n then f a else []

def cut (n : ℕ) (v : Table) : Table := fun a => if a < n then v a else (0,0)

def valid (B L : ℕ) (fs : List Slot) (v : Table) :=
  ∀ a, v a = (packed 1 fs a,low B L fs a)

theorem initial (B L : ℕ) : valid B L [] (baseRow B L) := by
  intro a
  rfl

def applySlot (B L : ℕ) (f : Slot) (v : Table) (a : ℕ) :=
  (((f a).map fun w => fee w * (v (a+marks w)).1).sum,
   ((f a).map fun w =>
     let k := code (marks w) (early w) (returned w)
     if k < L then fee w * B^k * (v (a+marks w)).2 else 0).sum % B^L)

theorem layer {B L : ℕ} {fs : List Slot} {v : Table} (hv : valid B L fs v)
    (n : ℕ) (f : Slot) (u : Table)
    (ok : every (fun a => decide (u a = applySlot B L f v a)) n = true) :
    valid B L (closed n f :: fs) (cut n u) := by
  intro a
  rw [cut,packed,low,closed]
  split
  · rename_i h
    rw [of_decide_eq_true (every_true _ ok a h)]
    unfold valid at hv
    simp only [applySlot,hv,one_pow,mul_one]
  · simp

theorem from_table {B : ℕ} {fs : List Slot} {v : Table}
    (a j e l : ℕ) (h : valid B (code j e l+1) fs v)
    (len : fs.length ≤ 4) (cap : (v a).1 < B) (hj : j < 29) (he : e < 29) :
    (v a).2 / B^code j e l = bucket (paths fs a) j e l := by
  rw [h] at cap ⊢
  exact low_bucket fs a B len cap j e l hj he

#print axioms from_table
#print axioms layer
end Uniform2754.CarrierRawMenu
