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

def M (n j : ℕ) (p : Profile) :=
  Load.unitCap k * ∑ z : Trace n j, traceWeight k p z

theorem census_le_M (hn : 0 < n) (hj : j < 44) (p : Profile) :
    census k hn hj p ≤ M k n j p := by
  refine bySchedule k hn hj p (univ : Finset (Trace n j))
    (fun z v y => terminalCharge k v y p z) seen (traceWeight k p)
    (fun z _ v y => terminalNN k v y p z) ?_ (fun _ _ => le_rfl)
  intro v y a r s plan peak label
  exact ⟨encode k v y a,mem_univ _,seen_encode k v y a,affordable_encode k v y plan peak label⟩

#print axioms census_le_M
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
