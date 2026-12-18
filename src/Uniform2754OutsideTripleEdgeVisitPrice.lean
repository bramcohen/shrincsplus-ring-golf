import Uniform2754OutsideTripleEdgeVisits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket Ranks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def origin (k : Fin 3) (x : Ticket) := (Event.path k x).site 0

theorem fixedStep (k : Fin 3) {t : ℕ} {l : Trace} {z : Site} (e : valid ((t,z)::l))
    (f : Site → Ranks → ℚ) (x : Ticket) :
    (avg fun b : Bits (t-time l) =>
      let y := Wide.replace x (time l) b
      f (origin k y) y.2 * Masks.ind (seen k ((t,z)::l) y)) =
    (f (origin k x) x.2 * fee (lastSite (origin k x) l) (t-time l) z) * Masks.ind (seen k l x) := by
  obtain ⟨u,v,w⟩ := e
  have p (b : Bits (t-time l)) :
      seen k ((t,z)::l) (Wide.replace x (time l) b) ↔
      (Event.path k (Wide.replace x (time l) b)).site t=z ∧ seen k l x := by
    simp only [seen,List.forall_mem_cons]
    exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun h =>
      by rw [Wide.start k x (time l) b (upper w p h) (by have := upper w p h;omega)]
  have same (b : Bits (t-time l)) : origin k (Wide.replace x (time l) b) = origin k x :=
    Wide.start k x (time l) b (Nat.zero_le _) (by decide)
  simp only [same,Wide.ranks,p]
  by_cases h : seen k l x
  · simp only [h,and_true,show Masks.ind True=1 from if_pos trivial,mul_one]
    rw [avgTimes]
    have n := nextMean k (time l) (t-time l) (by omega) x z
    rw [Nat.add_sub_of_le v,agrees h] at n
    rw [n]; rfl
  simp [h,Masks.ind,avg]

theorem traceLaw (k : Fin 3) {l : Trace} (e : valid l) (f : Site → Ranks → ℚ) :
    (avg fun x => f (origin k x) x.2 * Masks.ind (seen k l x)) =
    (avg fun x => f (origin k x) x.2 * price (origin k x) l) := by
  induction l generalizing f with
  | nil => simp [seen,Masks.ind,price]
  | cons p l ih =>
    rcases p with ⟨t,z⟩
    have u := e.1
    have v := e.2.1
    rw [resampleBits k (time l) (t-time l) (by omega)]
    refine Eq.trans (congrArg avg (funext (fixedStep k e f))) ?_
    rw [ih e.2.2 (fun o a => f o a * fee (lastSite o l) (t-time l) z)]
    simp only [price,mul_assoc]

def ownerSite (k : Fin 3) (o : Fin 64) : Site :=
  ⟨o.val % Event.width k,lt_of_lt_of_le (Nat.mod_lt _ (Event.limits k).1)
    ((Event.limits k).2.trans (by decide))⟩

def routeFee (k : Fin 3) (l : Trace) := avg (fun o : Fin 64 => price (ownerSite k o) l)

theorem routeRank (k : Fin 3) {l : Trace} (e : valid l) (f : Ranks → ℚ) :
    (avg fun x => f x.2 * Masks.ind (seen k l x)) = avg f * routeFee k l := by
  rw [traceLaw k e (fun _ a => f a),avgCongr Wide.draw,avgProd,routeFee,←avgTimes]
  apply congrArg avg
  funext o
  rw [avgProd]
  have a (b : Bits 46) (v : Ranks) :
      (Wide.draw.symm (o,b,v)).2=v ∧ origin k (Wide.draw.symm (o,b,v))=ownerSite k o := by
    have g := Wide.draw.apply_symm_apply (o,b,v)
    exact ⟨congrArg (fun p : Fin 64 × Bits 46 × Ranks => p.2.2) g,congrArg (fun p : Fin 64 × Bits 46 × Ranks => ownerSite k p.1) g⟩
  simp only [fun b v => (a b v).1,fun b v => (a b v).2,avgConst]
  simp only [avg,←sum_mul]
  ring

#print axioms routeRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
