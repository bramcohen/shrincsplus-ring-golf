import Alias29PinSmallCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
def denom : ℕ := 1048576
def readWeight (Z h : ℕ) (r : ℤ) (i : ℕ) := (Z >>> (24*(h*r.toNat+i))) % 16777216
def endpoint (h : ℕ) (r : ℤ) (i : ℕ) := R h i (tile h r i).2
def mass (h Z : ℕ) (l r : ℤ) : ℕ → ℕ
 | 0 => 0
 | i+1 => mass h Z l r i + (if legal h l r i then readWeight Z h r i else 0)
def safe (h Z : ℕ) (l r : ℤ) (v : ℕ) : Prop :=
 if r=size h then denom ≤ v else mass h Z l r h ≤ 4*v
instance (h Z : ℕ) (l r : ℤ) (v : ℕ) : Decidable (safe h Z l r v) := by
 unfold safe;split <;>infer_instance
def check (h Z : ℕ) :=
 safe h Z (-1) 0 280000 ∧ ∀ n : Fin (2^h), ∀ i : Fin h,
  safe h Z n.val (endpoint h n.val i.val) (readWeight Z h n.val i.val)
instance (h Z : ℕ) : Decidable (check h Z) := by unfold check;infer_instance
variable {h Z : ℕ} (ok : check h Z)
include ok in
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
