import Uniform2752InteriorBandGross
import Uniform2752InteriorBandCapacity

/-! Recover age and position from a weight class and its interval
number. The two boundary markers take the extreme numbers. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open Finset Uniform2752InteriorBandTariff Columns.Fanout
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

def index (p : Key) : ℕ :=
  if p.2.val = 2^p.1.val then W (width (kind p))-1 else p.2.val

def decode (i : Fin 8) (j : ℕ) : ℕ × ℕ :=
  if j = 0 then (7-i.val,0)
  else if j+1 = W (width i) then (7-i.val,2^(7-i.val))
  else (8-i.val,j)

theorem coordinates : ∀ a : Fin 8, ∀ j : Fin 129, j.val ≤ 2^a.val →
    let i := kind (a,j)
    let z := index (a,j)
    z < W (width i) ∧ decode i z = (a.val,j.val) ∧
    start i z = (2*j.val - 1) * 2^(7-a.val) ∧
    start i z + width i = min 256 ((2*j.val + 1) * 2^(7-a.val)) := by
  decide +kernel

def valid (p : Key) := p.2.val ≤ 2^p.1.val

theorem unique {p q : Key} (hp : valid p) (hq : valid q) (e : kind p = kind q)
    (f : index p = index q) : p = q := by
  have a := (coordinates p.1 p.2 hp).2.1
  have b := (coordinates q.1 q.2 hq).2.1
  change decode (kind p) (index p) = _ at a
  rw [e,f] at a
  exact Prod.ext (Fin.ext (Prod.mk.inj (a.symm.trans b)).1)
    (Fin.ext (Prod.mk.inj (a.symm.trans b)).2)

theorem size {p : Key} (hp : valid p) : start (kind p) (index p) + width (kind p) ≤ 256 :=
  (coordinates p.1 p.2 hp).2.2.2.le.trans (min_le_left _ _)

#print axioms unique
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
