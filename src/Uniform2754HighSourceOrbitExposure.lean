import Uniform2754HighSourceOrbitFlip
import Uniform2754HighSourceOrbitBoundary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
section
open Finset Contacts Batch Deck Paths PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (s : Shape) (f : FrameOf) (k : Fin 3) (t : ℕ)
def right (x : Ticket) := marker f k t s.b (1024+size s.b) x
def tight : Prefix s f k t where
  A := (starts s f k t).A
  B := (starts s f k t).B
  C := fun x => right s f k t x ∧ Event.turn x (t+s.b)=f.turnBit false
  atA := (starts s f k t).atA
  atB := (starts s f k t).atB
  atC := fun x h => spent s f k t x h.1 h.2

theorem tightPast : keeps (tight s f k t) := by
  intro u a x y e
  have b := u.enough
  have l : s.b ≤ 1 := by cases s <;> decide
  cases a with
  | A => exact startPast (s:=s) (f:=f) (k:=k) u .A x y e
  | B => exact startPast (s:=s) (f:=f) (k:=k) u .B x y e
  | C =>
    simp only [prep,atSeat,tight,right,marker]
    have bit : Event.turn x (t+s.b)=Event.turn y (t+s.b) :=
      e.2.1 ⟨t+s.b,by omega⟩ (by simp only [Fin.lt_def];omega)
    rw [knownSite k e (t+s.b) (by omega),bit]

theorem stepInjective (a : Site) : Function.Injective (step a) := by
  intro b c e
  have m := congrArg Fin.val e
  cases b <;> cases c <;> simp only [step,Bool.toNat_false,Bool.toNat_true] at m <;> first | rfl | omega

theorem tightRole {d : ℕ} {r : Site} (lo : 2≤d) (hi : t+d≤44)
    (a : d≤9 → aimed (orient f.reverse f.site.val r.val d) d) :
    Role (tight s f k t) d r := by
  have g := startRole s f k t lo hi a
  refine ⟨lo,hi,a,g.freeA,g.freeB,?_⟩
  intro x b h
  let y := Window.rewriteBits k (t+d-min 11 (t+d-(t+(s.b+1)))) x b
  have l : s.b ≤ 1 := by cases s <;> decide
  have eq (j : ℕ) (hj : j ≤ t+(s.b+1)) :
      (Event.path k y).site j=(Event.path k x).site j := by
    unfold y
    rw [←drawSite k _ _ (by omega),Window.rewriteBits,Equiv.apply_symm_apply]
    rw [Window.patchStart _ _ _ _ _ (by omega),drawSite k _ _ (by omega)]
  have m := eq (t+s.b) (by omega)
  have n := eq (t+s.b+1) (by omega)
  rw [Path.follows,Path.follows,m] at n
  have z : Event.turn y (t+s.b)=Event.turn x (t+s.b) := stepInjective _ n
  change right s f k t y ∧ Event.turn y (t+s.b)=f.turnBit false
  unfold right marker
  rw [m,z]
  exact h
#print axioms tightPast
#print axioms tightRole
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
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
