import Uniform2754HighSourceOrbitFirstRoleCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

def event (k : Fin 3) (B : ℕ) (Q : Bucket n → Ticket → Prop) (J : Site → Bucket n → Prop)
    (x : Ticket) (b : Bucket n) := Q b x ∧ J ((Event.path k x).site B) b

theorem phase (B : ℕ) (Q : Bucket n → Ticket → Prop) (J : Site → Bucket n → Prop)
    {p : ℚ} (cap : ∀ b y, J y b → atPin k (Q b) B y ≤ p) :
    avg (fun x => probability (event k B Q J x)) ≤ p * ∑ y,probability (J y) := by
  unfold probability
  rw [Paired.swapAvg (fun x b => Masks.ind (event k B Q J x b)),
    ←Return.avgSeries,←Return.avgMultiple]
  apply avgMono
  intro b
  have z (x : Ticket) : Masks.ind (event k B Q J x b) =
      Masks.ind (Q b x) * Masks.ind (J ((Event.path k x).site B) b) := by
    unfold event Masks.ind
    split_ifs <;> first | norm_num | tauto
    all_goals tauto
  simp_rw [z]
  rw [cutSum k (Q b) B (fun y => Masks.ind (J y b)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases h : J y b
  · simpa [Masks.ind,h] using cap b y h
  simp [Masks.ind,h]

theorem pricedPhase {B : ℕ} {A : Family n} {D : Fin n → Option Spot}
    {S : Finset (Fin n)} (v : Fin n → Role) {a : Fin n} (ha : a∈S)
    (vis : ∀ i,Exposed k t (A i)) (time : ∀ i,t+stamp D i≤46)
    (hj : stamp D a≤11) (cut : t≤B)
    (endTime : ∀ i∈S,B+(v i).lag+(v i).bits.length≤46)
    (Q : Bucket n → Ticket → Prop) {p : ℚ} (nn : 0 ≤ p)
    (cap : ∀ b y,joint k B false (held k f t g A D) S v y b → atPin k (Q b) B y ≤ p/2048) :
    avg (fun x => probability (event k B Q
      (joint k B false (held k f t g A D) S v) x)) ≤
    p * (probability (history (held k f t g A D)) * (∏ i∈S,fee t (B+(v i).lag) (v i).bits) *
      ∏ i∈S.erase a,excess t (B+(v i).lag) (stamp D i)) := by
  refine (phase B Q _ cap).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (jointPrice false v ha (stamp D)
    (fun i _ => freeze D vis time i) hj cut endTime) nn

#print axioms pricedPhase
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
