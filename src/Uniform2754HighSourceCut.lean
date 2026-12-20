import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def markerId (j l e : ℕ) := 6400*j+80*l+e
theorem markerAdd (j l e j' l' e' : ℕ) :
    markerId j l e + markerId j' l' e' = markerId (j+j') (l+l') (e+e') := by
  unfold markerId
  omega

theorem markerKeep {j l e Q : ℕ} (tier : Q ≤ 77) (hl : l≤j) (he : e≤j) :
    markerId j l e < (Q+2)*6400 ↔ j ≤ Q+1 := by
  unfold markerId
  omega

theorem markerRead {j l e Q : ℕ} (tier : Q ≤ 77) (hj : j≤Q+1) (hl : l≤j) (he : e≤j) :
    markerId j l e / 6400 = j ∧ markerId j l e / 80 % 80 = l ∧ markerId j l e % 80 = e := by
  unfold markerId
  omega

theorem carrySafe {j l e j' l' e' Q : ℕ} (tier : Q ≤ 77)
    (hl : l≤j) (he : e≤j) (hl' : l'≤j') (he' : e'≤j') :
    markerId j l e + markerId j' l' e' < (Q+2)*6400 ↔ j+j' ≤ Q+1 := by
  rw [markerAdd]
  exact markerKeep tier (by omega) (by omega)

def recursionKey (g v lim : ℕ) := (g*513+v)*80+lim

theorem policyKey {g v m g' v' m' : ℕ} (hv : v ≤ 512) (hv' : v' ≤ 512)
    (hm : m ≤ 77) (hm' : m' ≤ 77) (eq : recursionKey g v m = recursionKey g' v' m') :
    g=g' ∧ v=v' ∧ m=m' := by
  unfold recursionKey at eq
  omega

theorem capacityCut {v m w x : ℕ} (small : m*w < v) (n : ℕ) (hn : n≤m) (hw : x≤w) :
    n*x < v := lt_of_le_of_lt (Nat.mul_le_mul hn hw) small

theorem witnessesSuffice {v m w n : ℕ} (hw : 0<w) (hn : n≤m) (fills : v≤n*w) :
    ∃ a ≤ min m ((v+w-1)/w), v ≤ a*w := by
  let a := (v+w-1)/w
  have lo : v ≤ a*w := by
    have h := Nat.mod_lt (v+w-1) hw
    have e := Nat.mod_add_div (v+w-1) w
    rw [Nat.mul_comm w] at e
    unfold a
    omega
  have le : a ≤ n := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [Nat.succ_mul]
    omega
  exact ⟨a,le_min (le.trans hn) le_rfl,lo⟩

/-- One retained marker and old-role transfer. In particular, early and
    linked markers count toward the selected total, including linked owners. -/
structure Cell where
  a : ℕ
  i : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  h : ℕ
  l : ℕ
  r : ℕ
  e : ℕ
  deriving DecidableEq

def groupHi (H h : ℕ) := if h≤5 then 5 else if h≤12 then 12 else H
def Cell.valid (H : ℕ) (c : Cell) :=
  c.i ≤ c.a ∧ c.l ≤ c.j ∧ c.e ≤ c.j ∧ c.r ≤ c.a - c.i ∧
  c.h = c.l + c.r + c.y + c.z ∧ c.h ≤ H ∧ c.a+c.j+c.x+c.y+c.z ≤ H

def Cell.kept (H : ℕ) (c : Cell) :=
  let hi := groupHi H c.h
  c.l ≤ min hi (H-c.a) ∧ c.y+c.z ≤ hi-c.l ∧
  c.r ≤ min (c.a-c.i) (hi-c.l-c.y) ∧ c.y+c.z ≤ H-c.a-c.j ∧
  c.a+c.j ≤ H ∧ markerId c.j c.l c.e < (H+1)*6400

theorem keptOfValid {q Q : ℕ} (tier : q ≤ Q) (cap : Q ≤ 77) {c : Cell}
    (h : Cell.valid (q+1) c) : Cell.kept (Q+1) c := by
  unfold Cell.valid at h
  have hi : c.h ≤ groupHi (Q+1) c.h := by
    unfold groupHi
    split_ifs <;> omega
  unfold Cell.kept
  dsimp only
  refine ⟨le_min (by omega) (by omega),by omega,le_min (by omega) (by omega),
    by omega,by omega,?_⟩
  exact (markerKeep cap (by omega) (by omega)).mpr (by omega)

theorem shortened {q Q : ℕ} (tier : q ≤ Q) (cap : Q ≤ 77) (s : Finset Cell)
    (f : Cell → ℚ) (valid : ∀ c ∈ s, f c ≠ 0 → Cell.valid (q+1) c) :
    (∑ c ∈ s, f c) = ∑ c ∈ s, if Cell.kept (Q+1) c then f c else 0 := by
  classical
  apply sum_congr rfl
  intro c hc
  by_cases e : f c = 0
  · simp [e]
  rw [if_pos (keptOfValid tier cap (valid c hc e))]

theorem firstReservation {q Q m extra k : ℕ} (tier : q≤Q) (hm : m≤10)
    (he : extra≤1) (own : k+m+extra ≤ q+1) :
    m+extra ≤ 11 ∧ q+1-k-m-extra + (k+m+extra) = q+1 ∧
    q+1-k-m-extra ≤ Q+1-k-m-extra := by omega

theorem outerMono {q Q d i p allow : ℕ} (tier : q ≤ Q) :
    512-allow-d*Q-(2^i-d)*p ≤ 512-allow-d*q-(2^i-d)*p := by
  have h := Nat.mul_le_mul_left d tier
  omega

theorem innerMono {q Q i p allow : ℕ} (tier : q ≤ Q) :
    256-allow-4*Q-(if i=3 then 4*p else 0) ≤ 256-allow-4*q-(if i=3 then 4*p else 0) := by
  omega

#print axioms shortened
#print axioms witnessesSuffice
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
