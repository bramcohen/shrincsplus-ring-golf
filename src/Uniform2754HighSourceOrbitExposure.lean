import Uniform2754HighSourceOrbitTight
import Uniform2754HighSourceOrbitBoundary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
def turned (t : Fin 46) : Equiv.Perm Ticket := ⟨invert t,invert t,invertTwice t,invertTwice t⟩

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)

include hi in
theorem half (f : FrameOf) :
    2 * probability (tight s f k (i+1)).C = probability (right s f k (i+1)) := by
  let t := clock s i hi
  let m := fun x => Masks.ind ((tight s f k (i+1)).C x)
  have law (x : Ticket) : m x + m (turned t x) = Masks.ind (right s f k (i+1) x) := by
    have site := invertSite t k x
    have bit := invertTime t x
    change (Event.path k (invert t x)).site (i+1+s.b)=(Event.path k x).site (i+1+s.b) at site
    change Event.turn (invert t x) (i+1+s.b)= !(Event.turn x (i+1+s.b)) at bit
    change m x + m (invert t x)=_
    simp only [m,tight,right,marker,site,bit]
    cases Event.turn x (i+1+s.b) <;> cases f.turnBit false <;> simp [Masks.ind] <;> split_ifs <;> first | rfl | simp_all
  have h := congrArg avg (funext law)
  rw [avgPlus,sameAvg] at h
  rw [two_mul]
  exact h

theorem fixedInitial (b : Bucket n) (x : Bucket 3) (h : 0 < due s k y i hn hi b x) :
    ∀ j : Fin 3,prep (tight s (firstFrame k y i) k (i+1)) (realSeat j) (x j) := by
  have a := startsHere s k y i hn hi b x h
  intro j
  fin_cases j
  · exact a 0
  · exact a 1
  unfold due foldWeight at h
  split at h
  next dir =>
    have m : markerTriple s k y i x := by
      by_cases w : raw s k y i hn b x
      · exact threeHere s k y i hn b x w
      by_cases z : raw s k y i hn b (mirror (clock s i hi) x)
      · exact mirrored s k y i hi x (threeHere s k y i hn b _ z)
      simp [Masks.ind,w,z] at h
    exact ⟨m.2.2,dir⟩
  exact False.elim ((lt_irrefl 0) h)
#print axioms half
#print axioms fixedInitial
end

variable {s : Shape} {k : Fin 3} {y : Ticket} {i n lag : ℕ} {hn : 3 ≤ n} {hi : i<44}

def contacts (o : Owners (tight s (firstFrame k y i) k (i+1)) lag) (x : Bucket 3) :=
  (∀ j : Fin 3,∀ d r,(o.plans j).stop=some (d,r) →
    (Event.path k (x j)).site (i+1+d)=r) ∧
  o.future (fun j => shown k (o.plans j) (x j))

theorem physicalStops (o : Owners (tight s (firstFrame k y i) k (i+1)) lag)
    (x : Bucket 3) (b : Bucket n) (h : 0 < due s k y i hn hi b x)
    (a : contacts o x) : o.holds x := by
  refine ⟨?_,a.2⟩
  intro j
  have p := fixedInitial s k y i hn hi b x h j
  cases l : (o.plans j).stop with
  | none => exact p
  | some z =>
    obtain ⟨d,r⟩ := z
    exact ⟨p,a.1 j d r l⟩

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)

def marginal (x : Bucket 3) := avg (fun b => due s k y i hn hi b x)

theorem observed (x : Bucket 3) (active : 0 < marginal s k y i hn hi x) :
    ∃ b,0 < due s k y i hn hi b x := by
  by_contra! h
  have z := avgMono (f:=fun b => due s k y i hn hi b x) (g:=fun _ => 0) h
  rw [avgConst] at z
  exact (not_le_of_gt active) z
#print axioms physicalStops
#print axioms observed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
