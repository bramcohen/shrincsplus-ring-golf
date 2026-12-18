import Uniform2754HighSourceOrbitFirstRoleChart
import Uniform2754HighSourceOrbitFirstRoleFallback
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4200
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
structure Plan (n : ℕ) (k : Fin 3) (r : Ticket) (j : ℕ) (i : Fin 63)
    (y : ℤ) (xs : Demand n) where
  Q : Ticket → Prop
  A : Family n
  visibleQ : Exposed k (j+1) Q
  vis : ∀ i, Exposed k (j+1) (A i)
  pattern : xs∈choices n j i k r y
  early : j < 26
  w : WindowPlan j i
  depth : w.depth≤11
namespace Plan
variable (d : Plan n k r j i y xs) {B : ℕ}

def beginAt (x : Ticket) (b : Bucket n) :=
  d.Q x ∧ history d.A b ∧ framed k r j i y xs x b

def frame := adjusted j i k r y d.w

def permit (s : Finset Spot) (x : Ticket) (b : Bucket n) :=
  d.beginAt x b ∧ licensed d.frame (Event.tapes k b) (j+12) d.w.width s

def ready (B : ℕ) (x : Ticket) (b : Bucket n) (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n) :=
  S.Nonempty ∧ essential B k x b S ∧
  (∀ i∈S,allowed B (v i) ∧ visit k B ⟨(Event.path k x).site B,false⟩ (v i) (b i)) ∧
  history (held k d.frame (j+12) d.w.width
      (markedHistory d.A xs k r j) (schedule a)) b

theorem extract (l : B≤44) {b : Bucket n} (p : d.permit s x b) :
    ∃ (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n),d.ready B x b S v a := by
  obtain ⟨⟨_,h,fr,pc,sh⟩,m⟩ := p
  obtain ⟨a,z⟩ := serve (earlier h fr sh) m
  have reg : Event.regular k b x := pc.1.1.1.1.1
  obtain ⟨S,v,e,u,hv⟩ := roles l reg
  exact ⟨S,v,a,e,u,hv,z⟩

variable {S : Finset (Fin n)} {v : Fin n → Role} {a : ↥s ↪ Fin n} {b : Bucket n}
def make (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready B x b S v a) :
    Chart n k (j+1) (j+12) B where
  H z := (d.Q z ∧ firstFrame k z j=firstFrame k r j) ∧ z.2=x.2
  A i z := markedHistory d.A xs k r j i z ∧ (i∈S → z.2=(b i).2)
  D := schedule a
  S := S
  v i := if i∈S then v i else ⟨0,0,[]⟩
  bs := readBits x B (46-B)
  someRole := e.1
  valid i u := by simpa only [if_pos u] using (e.2.2.1 i u).1
  vis i := by
    refine (freezePrimary d.pattern d.early d.vis i).both ?_
    exact exposedRank k _ (fun _ u => i∈S → u=(b i).2)
  clock i := by
    have z := d.w.time
    have m := scheduleTime a sub i
    omega
  early i := (scheduleTime a sub i).trans d.depth
  target := by
    have z := d.early
    refine (d.visibleQ.both (frameStable (by omega) k r)).both ?_
    exact exposedRank k _ (fun _ u => u=x.2)
  len := by rw [(readBitsOk _ _ _).1];omega

theorem emitted (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.ready B x b S v a)
    (p : d.permit s x b) {m : ℕ} (stop : m ≤ B) :
    (d.make l sub e).row d.frame d.w.width m x b := by
  have reg : Event.regular k b x := p.1.2.2.2.1.1.1.1.1.1
  refine ⟨⟨⟨⟨⟨p.1.1,p.1.2.2.1⟩,rfl⟩,fun i _ h => reg.1 i (by omega)⟩,
    (readBitsOk x B (46-B)).2⟩,?_,?_⟩
  · intro i
    exact ⟨⟨(e.2.2.2 i).1,fun _ => rfl⟩,(e.2.2.2 i).2⟩
  intro i u
  change i∈S at u
  simpa only [make,if_pos u] using (e.2.2.1 i u).2
#print axioms emitted
end Plan
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
