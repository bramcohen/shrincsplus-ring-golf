import Uniform2754CallsUpper
import RootFitsLayout

/-! ReaderPlacementDesign2752 §1. Keep both profile bits and compare
the site in naturals so a quarter limit of 256 stays representable. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Uniform2754.Calls.Wire
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def packed (p : P) : Place :=
  ⟨p.1.val + 512 * (p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)), by omega⟩

theorem position_inj : Function.Injective (fun p => widen (packed p)) := by
  intro p q h
  have e := congrArg Fin.val h
  simp only [packed, widen] at e
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

def owners (p : P) : ℕ :=
  2 ^ (4 + (if 960 ≤ p.2.1.val then 1 else 0) + (if 312 ≤ p.2.2.2.val then 1 else 0))

theorem owner_cases (p : P) : owners p = 16 ∨ owners p = 32 ∨ owners p = 64 := by
  unfold owners
  split <;> split <;> norm_num

def fits (p : P) (r : Ring) : Prop :=
  r.p = widen (packed p) ∧ r.site.val < (if r.row.val = 0 then 2 else 4) * owners p

theorem fits_unique {p q : P} {r : Ring} (a : fits p r) (b : fits q r) : p = q :=
  position_inj (a.1.symm.trans b.1)

def valid (active : P → Prop) (r : Ring) := ∃ p, fits p r ∧ active p

def isUnary (active : P → Prop) (r : Ring) :=
  valid active r ∧ r.degree.val < 7 ∧ r.nonce = 0 ∧ r.y = 0

def isHalf (active : P → Prop) (r : Ring) :=
  valid active r ∧ r.row.val = 0 ∧ r.degree.val = 7 ∧ r.nonce = 0

def isQuarter (r : Ring) := (∃ p, fits p r) ∧ r.row.val = 1 ∧ r.degree.val = 7

variable {active : P → Prop} {r : Ring}

theorem unary_record (h : isUnary active r) :
    ∃ p e, active p ∧ fits p r ∧ r = unary (widen (packed p)) r.row r.site e r.x := by
  rcases h with ⟨⟨p,hp,ha⟩,he,hn,hy⟩
  refine ⟨p,⟨r.degree.val,he⟩,ha,hp,?_⟩
  unfold unary
  rw [← hp.1, ← hn, ← hy]

theorem unary_ok {p : P} (ha : active p) (j : Fin 2) (i : Fin 256)
    (hi : i.val < (if j.val = 0 then 2 else 4) * owners p) (e : Fin 7) (x : Label) :
    isUnary active (unary (widen (packed p)) j i e x) :=
  ⟨⟨p,⟨rfl,hi⟩,ha⟩,e.isLt,rfl,rfl⟩

theorem half_record (h : isHalf active r) :
    ∃ p i, active p ∧ fits p r ∧ r = half (widen (packed p)) i r.x r.y := by
  rcases h with ⟨⟨p,hp,ha⟩,hr,hd,hn⟩
  have hi := hp.2
  rw [if_pos hr] at hi
  have hi' : r.site.val < 128 := by rcases owner_cases p with h | h | h <;> omega
  refine ⟨p,⟨r.site.val,hi'⟩,ha,hp,?_⟩
  have er : r.row = 0 := Fin.ext hr
  have ed : r.degree = 7 := Fin.ext hd
  unfold half
  rw [← hp.1, ← er, ← ed, ← hn]

theorem quarter_ok (p : P) (i : Fin 256) (hi : i.val < 4 * owners p)
    (n : Fin 5) (x y : Label) : isQuarter (Uniform2754.Calls.Wire.quarter (widen (packed p)) i n x y) :=
  ⟨⟨p,⟨rfl,hi⟩⟩,rfl,rfl⟩

theorem quarter_excludes (h : isQuarter r) : ¬ (isUnary active r ∨ isHalf active r) := by
  rintro (hu | hh)
  · exact hu.2.1.ne h.2.2
  · exact Nat.zero_ne_one (hh.2.1.symm.trans h.2.1)

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
