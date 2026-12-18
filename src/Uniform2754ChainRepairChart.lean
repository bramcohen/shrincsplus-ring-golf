import Uniform2754HighSourceOrbitFirstRoleBatch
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
namespace Plan
variable (d : Plan n k r j i y xs) {B : ℕ}

def paid (B : ℕ) (x : Ticket) (b : Bucket n) (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n) :=
  S.Nonempty ∧ Event.regular k b x ∧
  (∀ i∈S,allowed B (v i) ∧ visit k B ⟨(Event.path k x).site B,false⟩ (v i) (b i)) ∧
  history (held k d.frame (j+12) d.w.width
      (markedHistory d.A xs k r j) (schedule a)) b

theorem serveFull {b : Bucket n} (p : d.permit s x b) :
    Event.regular k b x ∧ ∃ a : ↥s ↪ Fin n, history (held k d.frame (j+12) d.w.width
      (markedHistory d.A xs k r j) (schedule a)) b := by
  obtain ⟨⟨_,h,fr,pc,sh⟩,m⟩ := p
  exact ⟨pc.1.1.1.1.1,serve (earlier h fr sh) m⟩

variable {S : Finset (Fin n)} {v : Fin n → Role} {a : ↥s ↪ Fin n} {b : Bucket n}
def makePaid (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.paid B x b S v a) :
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

theorem emittedPaid (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth) (e : d.paid B x b S v a)
    (p : d.permit s x b) {m : ℕ} (stop : m ≤ B) :
    (d.makePaid l sub e).row d.frame d.w.width m x b := by
  have reg : Event.regular k b x := p.1.2.2.2.1.1.1.1.1.1
  refine ⟨⟨⟨⟨⟨p.1.1,p.1.2.2.1⟩,rfl⟩,fun i _ h => reg.1 i (by omega)⟩,
    (readBitsOk x B (46-B)).2⟩,?_,?_⟩
  · intro i
    exact ⟨⟨(e.2.2.2 i).1,fun _ => rfl⟩,(e.2.2.2 i).2⟩
  intro i u
  change i∈S at u
  simpa only [makePaid,if_pos u] using (e.2.2.1 i u).2
#print axioms emittedPaid
end Plan
namespace Chart
variable {B a m : ℕ} {p : ℚ}
private theorem linear {X I : Type} [Fintype X] (S : Finset I) (w : I → ℚ) (F : I → X → ℚ) :
    avg (fun x => ∑ i ∈ S,w i * F i x) = ∑ i ∈ S,w i * avg (F i) := by
  unfold avg
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun i _ => by rw [←mul_sum,mul_div_assoc]

theorem weightedTotal {I : Type} (z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n a m p) (start : a ≤ m) (stop : m ≤ B) (cut : t≤B) (l : B≤44)
    (W : Finset I) (C : I → Chart n k a t B) (w : I → ℚ) (P : Ticket → Bucket n → Prop)
    (nn : ∀ i ∈ W, 0 ≤ w i)
    (cov : ∀ x b,Masks.ind (P x b) ≤ ∑ i ∈ W,w i*Masks.ind ((C i).row f g m x b)) :
    avg (fun x => probability (P x)) ≤ ∑ i∈W,w i*(C i).amount f g m p z := by
  refine le_trans ?_ (sum_le_sum (s:=W) (fun i hi' =>
    mul_le_mul_of_nonneg_left ((C i).onPath (f:=f) (g:=g) z lo hi path start stop cut l)
      (nn i hi')))
  rw [←linear W w (fun i x => probability ((C i).row f g m x))]
  apply avgMono
  intro x
  unfold probability
  rw [←linear W w (fun i b => Masks.ind ((C i).row f g m x b))]
  exact avgMono (cov x)
#print axioms weightedTotal
end Chart
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
