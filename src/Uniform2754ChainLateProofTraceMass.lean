import Uniform2754ChainLateProofTraceCenter
import Uniform2754ChainLateProofTraceCover

/-! A finite trace mass for the ordered census. Each trace retains lane
identities, but forgets which already centered lane served a direct test.
Its charge is zero unless some admissible schedule realizes that history
and profile. A peak set supplies the terminal discount. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace StopCover
variable {n j : ℕ}

abbrev Trace (n j : ℕ) := Fin (j+1) → Finset (Fin n) × Finset (Fin n)

def seen (z : Trace n j) (i : Fin n) : ℕ → Prop
  | 0 => True
  | t+1 => ∃ h : t < j+1, i ∈ (z ⟨t,h⟩).1 ∪ (z ⟨t,h⟩).2

def finish (z : Trace n j) (i : Fin n) := lastDate j (seen z i)

variable (k : Fin 3) (x : Ticket) (b : Bucket n)

def encode (a : Schedule n j) : Trace n j :=
  fun t => (retained k x b a t.val,restart k x b a t.val)

theorem seen_encode (a : Schedule n j) (i : Fin n) (t : ℕ) (ht : t ≤ j+1) :
    seen (encode k x b a) i t ↔ reached k x (b i) a i t := by
  cases t with
  | zero => exact Iff.rfl
  | succ t =>
    rw [seen,next_iff]
    exact ⟨fun ⟨_,m⟩ => m,fun m => ⟨Nat.lt_of_succ_le ht,m⟩⟩

theorem finish_encode {a : Schedule n j} {r : Fin n → ℕ}
    (plan : admissibleStops k x b a r) : finish (encode k x b a) = r := by
  funext i
  have e : (range (j+2)).filter (seen (encode k x b a) i) =
      (range (j+2)).filter (reached k x (b i) a i) := by
    apply filter_congr
    exact fun u hu => seen_encode k x b a i u (Nat.le_of_lt_succ (mem_range.mp hu))
  exact (congrArg (fun S : Finset ℕ => S.sup id) e).trans (lastDate_eq (plan.2.2 i))

def realizes (p : Profile) (z : Trace n j) (s : Finset (Fin n)) :=
  peakSet k x b j (finish z) s ∧ runProfile j (finish z) s = p ∧
    ∃ a : Schedule n j, admissibleStops k x b a (finish z) ∧ encode k x b a = z

def terminalCharge (p : Profile) (z : Trace n j) :=
  if h : ∃ s, realizes k x b p z s then netCharge k x b j (finish z) h.choose else 0

theorem terminalNN (p : Profile) (z : Trace n j) : 0 ≤ terminalCharge k x b p z := by
  have pos (i : Fin n) : 0 ≤ rawFactor k x (b i) j (finish z i) := by
    unfold rawFactor
    split_ifs <;> norm_num
  unfold terminalCharge
  split
  · exact div_nonneg (prod_nonneg fun i _ => pos i) (prod_nonneg fun i _ => pos i)
  · exact le_rfl

theorem affordable_encode {p : Profile} {a : Schedule n j} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (plan : admissibleStops k x b a r) (peak : peakSet k x b j r s)
    (label : runProfile j r s = p) :
    affordable k x b j r (terminalCharge k x b p (encode k x b a)) := by
  have e := finish_encode k x b plan
  have h : ∃ u, realizes k x b p (encode k x b a) u := by
    refine ⟨s,?_⟩
    unfold realizes
    rw [e]
    exact ⟨peak,label,a,plan,rfl⟩
  rw [terminalCharge,dif_pos h,← e]
  exact ⟨h.choose,h.choose_spec.1.1,h.choose_spec.1.2.1,le_rfl⟩

def traceWeight (p : Profile) (z : Trace n j) :=
  avg fun v => avg fun y => terminalCharge k v y p z

end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

/-! A trace book with a charge at each bucket. Final stops identify
overlapping regions. The budget for each trace is averaged over both
the target ticket and the bucket. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

structure TraceBook (k : Fin 3) (n j : ℕ) (hn : 0 < n) (hj : j < 44)
    (T : Type) [Fintype T] where
  weight : T → ℚ
  nonneg : ∀ t, 0 ≤ weight t
  admits : T → Profile → Prop
  charge : Ticket → Bucket n → Region n → T
  stops : T → Fin n → ℕ
  price : T → Ticket → Bucket n → ℚ
  priceNN : ∀ t x b, 0 ≤ price t x b
  labels : ∀ x b H, H ∈ regions k hn hj x → H b →
    admits (charge x b H) (regionLabel k hn hj x H)
  matchesStops : ∀ x b H, H ∈ regions k hn hj x → H b →
    stops (charge x b H) = ends k hn hj x H
  dominates : ∀ x b H, H ∈ regions k hn hj x → H b →
    premiumFor k hn hj x H ≤ price (charge x b H) x b
  budget : ∀ t, avg (fun x => avg (price t x)) ≤ weight t

variable {n j : ℕ} {k : Fin 3} {hn : 0 < n} {hj : j < 44} {T : Type} [Fintype T]

theorem TraceBook.inj (B : TraceBook k n j hn hj T) (x : Ticket) (b : Bucket n)
    (H : Region n) (mh : H ∈ regions k hn hj x) (hb : H b)
    (G : Region n) (mg : G ∈ regions k hn hj x) (gb : G b)
    (e : B.charge x b H = B.charge x b G) : H = G :=
  sameEnds k hn hj x mh mg hb gb ((B.matchesStops x b H mh hb).symm.trans
    ((congrArg B.stops e).trans (B.matchesStops x b G mg gb)))

def mass (B : TraceBook k n j hn hj T) (p : Profile) : ℚ :=
  Load.unitCap k * ∑ t ∈ univ.filter (fun t => B.admits t p), B.weight t

theorem mass_nonneg (B : TraceBook k n j hn hj T) (p : Profile) : 0 ≤ mass B p :=
  mul_nonneg (Load.capPos k) (sum_nonneg fun t _ => B.nonneg t)

theorem censusLeBook (B : TraceBook k n j hn hj T) (p : Profile) :
    census k hn hj p ≤ mass B p := by
  refine StopCover.dominated k hn hj p _ B.stops B.price B.weight
    (fun t _ => B.priceNN t) ?_ (fun t _ => B.budget t)
  intro x b H mem
  obtain ⟨m,hb⟩ := mem_filter.mp mem
  obtain ⟨mh,hp⟩ := mem_filter.mp m
  exact ⟨B.charge x b H,mem_filter.mpr ⟨mem_univ _,hp ▸ B.labels x b H mh hb⟩,
    B.matchesStops x b H mh hb,B.dominates x b H mh hb⟩

namespace StopCover
abbrev Index (n j : ℕ) := Trace n j × ↥(grid n)

variable (k : Fin 3) (hn : 0 < n) (hj : j < 44)
def assign (x : Ticket) (b : Bucket n) (H : Region n) : Index n j :=
  (encode k x b (planFor k hn hj x H),⟨regionLabel k hn hj x H,inGrid _⟩)

def book : TraceBook k n j hn hj (Index n j) where
  weight t := traceWeight k t.2.val t.1
  nonneg t := by
    simp only [traceWeight,avg]
    exact div_nonneg (sum_nonneg fun x _ =>
      div_nonneg (sum_nonneg fun b _ => terminalNN k x b _ _) (by positivity)) (by positivity)
  admits t p := t.2.val = p
  charge := assign k hn hj
  stops t := finish t.1
  price t x b := terminalCharge k x b t.2.val t.1
  priceNN t x b := terminalNN k x b _ _
  labels _ _ _ _ _ := rfl
  matchesStops x b H mem hb := finish_encode k x b (assignedPlan k hn hj x mem hb)
  dominates x b H mem hb := by
    obtain ⟨_,_,g⟩ := builtFrom k hn hj x mem
    have hit : history (representative k hn hj x H).H b := by
      rw [(represents k hn hj x mem).1]
      exact hb
    exact discount k hn hj x mem hb _ (affordable_encode k x b (assignedPlan k hn hj x mem hb)
      (isPeak g hit) (labelByPeriod g).symm)
  budget _ := le_rfl

theorem census_le_mass (p : Profile) : census k hn hj p ≤ mass (book k hn hj) p :=
  censusLeBook _ _

#print axioms census_le_mass
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
