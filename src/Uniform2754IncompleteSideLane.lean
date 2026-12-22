import Uniform2754IncompleteSideOriginal
import Uniform2754IncompleteSideChain
namespace Uniform2754.SideEval.Wide

/-- One terminal position in one lane of a batch. -/
structure Lane where
  w : Nat
  t : Nat
  k : Nat
  last : Nat
  stop : Nat
  gap : Nat
  scale : Nat
  seed : Nat
  B : Nat
  U : Nat
  cost : Nat → Nat → Nat
  fits : Nat → Nat → Bool
  f : Nat → Nat → Nat

namespace Lane
def index (p : Lane) (r : Nat) := (p.stop-r)*p.t+p.k
def floorAt (p : Lane) (r : Nat) :=
  if r = 0 then 0 else start r - p.gap + p.gap + 1
def read (p : Lane) (r a : Nat) :=
  (original p.f p.gap p.stop p.scale r).row.read a
def charge (p : Lane) (b q : Nat) := p.f b (p.read b (q+1))
def row (p : Lane) (r : Nat) :=
  atRow p.cost p.fits p.seed (p.t*p.w) p.gap p.last r

/-- Local obligations for the packed price operation and row guard. -/
structure Valid (p : Lane) : Prop where
  small : p.last < 2048
  stop : p.stop ≤ p.last
  pos : 0 < p.B
  space : (p.last+1)*p.B ≤ 2^p.w
  base : Below p.w p.B p.seed
  unit : p.scale ≤ digit p.w p.k p.seed
  init : p.fits p.last p.seed = true
  bound : ∀ b ≤ p.last, ∀ z, p.fits b z = true → Below p.w p.U z
  narrow : ∀ b ≤ p.last, ∀ x y, x ≤ y → Below p.w p.U x →
    p.fits b y = true → p.fits b x = true
  size : ∀ b, 0 < b → b ≤ p.last → ∀ z, p.fits b z = true →
    Below p.w p.B (p.cost b z)
  covers : ∀ b, 0 < b → b ≤ p.stop → ∀ z, p.fits b z = true →
    ∀ v, v ≤ digit p.w (p.index b) z →
    p.f b v ≤ digit p.w (p.index b) (p.cost b z)

def Request (p : Lane) (b q : Nat) := start b ≤ q ∧ p.gap ≤ q

structure Active (p : Lane) (r : Nat) (ys : Live) : Prop where
  sorted : Ordered start ys
  len : ys.length ≤ p.last-r
  limited : ∀ u ∈ ys, ∀ q, Below p.w p.B (lookup q u.2)
  found : ∀ b, r < b → b ≤ p.stop → start b ≤ r+p.gap →
    ∃ z, (b,z) ∈ ys ∧ ∀ q, p.Request b q →
      p.charge b q ≤ digit p.w (p.index b) (lookup q z)

structure Ready (p : Lane) (r : Nat) (s : Frame) : Prop where
  active : p.Active r s.2.1
  sorted : Ordered id s.1
  fits : ∀ a, p.fits r (p.seed+tally a s.1) = true
  covers : r ≤ p.stop → ∀ a, p.floorAt r ≤ a →
    p.read r a ≤ digit p.w (p.index r) (p.seed+tally a s.1)

variable {p : Lane} {r b : Nat}

theorem lowerQuery (q : Nat) (h : p.Request b q) : p.floorAt b ≤ q+1 := by
  unfold floorAt
  obtain ⟨_,_⟩ := h
  split <;> omega

theorem shiftedQuery (h : r ≤ b) (le : b ≤ p.stop) (v : Nat) :
    digit p.w (p.index r) (v <<< ((b-r)*(p.t*p.w))) =
      digit p.w (p.index b) v := by
  have eq : p.index r = (b-r)*p.t + p.index b := by
    unfold index
    rw [show p.stop-r = b-r+(p.stop-b) by omega,Nat.add_mul,Nat.add_assoc]
  rw [←Nat.mul_assoc,shiftDigit,eq,if_pos (by omega),Nat.add_sub_cancel_left]

#print axioms shiftedQuery
end Lane
end Uniform2754.SideEval.Wide
