import Uniform2754HighSourceOrbitFirstRoleWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
structure BatchPlan (n : ℕ) (k : Fin 3) (r : Ticket) (j : ℕ) (i : Fin 63)
    (y : ℤ) (xs : Demand n) where
  Q : Ticket → Prop
  A : Family n
  visibleQ : Exposed k (j+1) Q
  vis : ∀ i, Exposed k (j+1) (A i)
  pattern : xs∈choices n j i k r y
  cut : j+12≤36
  w : WindowPlan j i
  depth : w.depth≤11
  choosePay : ∀ (D : Fin n → Option Spot) (S : Finset (Fin n)) (v : Fin n → Role),
    Offers (j+12) D S v

namespace BatchPlan
variable (d : BatchPlan n k r j i y xs)
def beginAt (x : Ticket) (b : Bucket n) :=
  d.Q x ∧ history d.A b ∧ framed k r j i y xs x b

def permit (s : Finset Spot) (x : Ticket) (b : Bucket n) :=
  d.beginAt x b ∧ licensed (adjusted j i k r y d.w) (Event.tapes k b) (j+12) d.w.width s

def mask (x z : Ticket) := x.2=z.2

def ready (x : Ticket) (b : Bucket n) (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n) :=
  S.Nonempty ∧ essential k x b S ∧
  (∀ i∈S,legal (v i) ∧ attends k x (b i) (v i)) ∧
  history (held k (adjusted j i k r y d.w) (j+12) d.w.width
      (markedHistory d.A xs k r j) (schedule a)) b

theorem extract {b : Bucket n} (p : d.permit s x b) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n),d.ready x b S v a := by
  obtain ⟨⟨_,h,fr,piece,sh⟩,m⟩ := p
  obtain ⟨a,z⟩ := serve (earlier h fr sh) m
  have reg : Event.regular k b x := piece.1.1.1.1.1
  obtain ⟨S,v,e,u,hv⟩ := roles reg
  exact ⟨S,v,a,e,u,hv,z⟩

variable {S : Finset (Fin n)} {v : Fin n → Role} {a : ↥s ↪ Fin n} {b : Bucket n}
def make (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready x b S v a) : Cell n k (j+12) where
  Q z := (d.Q z ∧ firstFrame k z j=firstFrame k r j) ∧ mask z x
  H l z := markedHistory d.A xs k r j l z ∧ (l∈S → mask z (b l))
  D := schedule a
  S := S
  v := v
  bs := readBits x 36 10
  pay := d.choosePay _ _ _
  someRole := e.1
  valid l u := (e.2.2.1 l u).1
  vis l := by
    have z := d.cut
    refine (freezePrimary d.pattern (by omega) d.vis l).both ?_
    exact exposedRank k _ (fun _ u => l∈S → u=(b l).2)
  time l := by
    have z := d.w.time
    have m := scheduleTime a sub l
    omega
  early l := (scheduleTime a sub l).trans d.depth
  target := by
    have z := d.cut
    refine ((d.visibleQ.both (frameStable (by omega) k r)).later (by omega)).both ?_
    exact exposedRank k _ (fun _ u => u=x.2)
  late := (readBitsOk x 36 10).1

theorem emitted (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready x b S v a)
    (p : d.permit s x b) : (d.make sub e).row (adjusted j i k r y d.w) d.w.width x b := by
  refine ⟨⟨⟨⟨p.1.1,p.1.2.2.1⟩,rfl⟩,(readBitsOk x 36 10).2⟩,?_,?_⟩
  · intro l
    exact ⟨⟨(e.2.2.2 l).1,fun _ => rfl⟩,(e.2.2.2 l).2⟩
  exact fun l m => (e.2.2.1 l m).2
#print axioms emitted
end BatchPlan
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
