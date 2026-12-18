import Uniform2754HighSourceOrbitFirstPrimary
import Uniform2754HighSourceOrbitFirstGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
abbrev Demand (n : ℕ) := List (Mark (Fin n))
variable (n j : ℕ) (i : Fin 63) (k : Fin 3) (r : Ticket) (y : ℤ)

def incident (xs : Demand n) (b : Bucket n) :=
  piece j i k r y b ∧ shape k (Event.path k r) j xs b

variable (w : WindowPlan j i)
def adjusted := frameHere (firstFrame k r j) (y+w.offset)
def payment (xs : Demand n) (q o c : ℚ) (z : Fin n → Spot → ℚ) :=
  let U := slotsHere w.width w.depth
  let d := delta q w.width w.depth
  c * (Extra.base o d U * Extra.bumps o d z U (names xs)) /
    q^(need n (j+12) w.depth w.width)

structure Input (xs : Demand n) where
  q : ℚ
  o : ℚ
  c : ℚ
  z : Fin n → Spot → ℚ
  hq : 1 ≤ q
  ho : 0 ≤ o
  hc : 0 ≤ c
  hz : ∀ a x,0 ≤ z a x
  terms : ∀ s ⊆ slotsHere w.width w.depth,
    gate (adjusted j i k r y w) k (j+12) w.width o z (names xs)
        (incident n j i k r y xs) univ s c

theorem assigned (xs : Demand n) (d : Input n j i k r y w xs) :
    probability (incident n j i k r y xs) ≤ payment n j i w xs d.q d.o d.c d.z := by
  have qq : 0 < d.q := zero_lt_one.trans_le d.hq
  unfold payment
  dsimp only
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact priced d.hq d.ho d.hc d.hz _ k _ (fun b x =>
    central w.left w.inside w.right w.time w.space x.1) d.terms

theorem perStart (rate : Pattern → Fin n → ℚ) (mass : Pattern → ℚ)
    (pos : ∀ u a,0 ≤ rate u a) (nn : ∀ u, 0 ≤ mass u)
    (book : ∀ xs∈choices n j i k r y, ∃ d : Input n j i k r y w xs,
      payment n j i w xs d.q d.o d.c d.z ≤
        mass (code xs) * (∏ a∈owners xs,rate (code xs) a) * returnPrice xs) :
    probability (piece (n:=n) j i k r y) ≤
      ∑ u∈(choices n j i k r y).image code,
        mass u * (1/2:ℚ)^u.bits * orderedCost univ (rate u) u.degree := by
  refine cohort n j i k r y rate mass pos nn ?_
  intro xs hx
  obtain ⟨d,pay⟩ := book xs hx
  exact (assigned n j i k r y w xs d).trans pay
#print axioms perStart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
