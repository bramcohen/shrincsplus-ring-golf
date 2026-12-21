import Uniform2754ChainLateProofTraceStops
import Uniform2754ChainLateProofPlanCap

/-! Record only new uses of inactive lanes. Centered lanes already
advance on the next step, even if they are not selected. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x v : Ticket} {a : Schedule n j} {y : Bucket n}
  {i : Fin n} {r : Fin n → ℕ} {t : ℕ}

def retained (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  univ.filter fun i => reached k x (y i) a i t ∧ together k x (y i) t

def restart (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  univ.filter fun i => Logged a i (t+1) ∧ i ∉ retained k x y a t

theorem next_iff :
    reached k x (y i) a i (t+1) ↔ i ∈ retained k x y a t ∪ restart k x y a t := by
  simp only [reached,restart,retained,mem_union,mem_filter,mem_univ,true_and]
  tauto

theorem live (plan : admissibleStops k x y a r) (ht : t ≤ j)
    (h : i ∈ retained k x y a t) : t < r i := by
  exact (lastReached (plan.2.2 i)).2 (t+1) (Nat.succ_le_succ ht)
    (next_iff.mpr (mem_union.mpr (.inl h)))

theorem centerTest (same : together k x v t) :
    provides k x v t ↔ ¬together k x v (t+1) ∨ Event.digits x t ≤ Event.digits v t := by
  unfold together at *
  unfold provides Sibling
  rw [Path.follows,Path.follows,same]
  have eq (b c : Bool) :
      Alias29.step ((Event.path k x).site t) b = Alias29.step ((Event.path k x).site t) c ↔
        b = c := ⟨stepChoice,fun h => by rw [h]⟩
  simp only [eq]
  cases (Event.path k v).dir t <;> cases (Event.path k x).dir t <;> simp

theorem maskedCenter (plan : admissibleStops k x y a r) (ht : t ≤ j)
    (mask : maskedOut k x y r t) (h : i ∈ retained k x y a t) :
    i ∈ retained k x y a (t+1) ∧ Event.digits (y i) t < Event.digits x t := by
  have miss := mask i (live plan ht h)
  rw [centerTest (mem_filter.mp h).2.2,not_or,not_not,not_le] at miss
  exact ⟨mem_filter.mpr ⟨mem_univ _,next_iff.mpr (mem_union.mpr (.inl h)),miss.1⟩,miss.2⟩

theorem finalCenter (plan : admissibleStops k x y a r) (h : i ∈ retained k x y a j) :
    i ∈ retained k x y a (j+1) ∧ Event.digits (y i) j < Event.digits x j :=
  maskedCenter plan le_rfl plan.2.1.1 h

theorem pairCenter (plan : admissibleStops k x y a r) (d : Fin j)
    {p : Bool → Fin n} (pair : a d = .inr p) (h : i ∈ retained k x y a d.val) :
    i ∈ retained k x y a (d.val+1) ∧ Event.digits (y i) d.val < Event.digits x d.val :=
  maskedCenter plan d.isLt.le ((plan.2.1.2 d).mpr ⟨p,pair⟩) h

theorem service (plan : admissibleStops k x y a r) (d : Fin j)
    (none : restart k x y a d.val = ∅) :
    (∃ p, a d = .inr p) ∨ ∃ i ∈ retained k x y a d.val,
      i ∉ retained k x y a (d.val+1) ∨ Event.digits x d.val ≤ Event.digits (y i) d.val := by
  cases e : a d with
  | inr p => exact .inl ⟨p,rfl⟩
  | inl q =>
    obtain ⟨i,u⟩ := q
    have h : i ∈ retained k x y a d.val := by
      by_contra off
      have m : i ∈ restart k x y a d.val :=
        mem_filter.mpr ⟨mem_univ _,.single d u e,off⟩
      rw [none] at m
      exact notMem_empty _ m
    have obs := plan.1 d
    rw [e,positiveAt] at obs
    have send : provides k x (y i) d.val := by
      cases u
      · exact .inr ⟨obs.1,obs.2 rfl⟩
      · exact .inl obs.1
    refine .inr ⟨i,h,?_⟩
    exact ((centerTest (mem_filter.mp h).2.2).mp send).imp_left
      fun ne h' => ne (mem_filter.mp h').2.2

theorem pairRestart (plan : admissibleStops k x y a r) (d : Fin j)
    {p : Bool → Fin n} (pair : a d = .inr p) :
    p false ≠ p true ∧ ∀ b, p b ∉ retained k x y a d.val ∧
      p b ∈ restart k x y a (d.val+1) := by
  have obs := plan.1 d
  rw [pair,positiveAt] at obs
  have key (b : Bool) := altBit (obs b).1 (obs b).2
  constructor
  · intro e
    have l := congrArg Fin.val (key false)
    have h := congrArg Fin.val (key true)
    rw [e] at l
    simp only [Alias29.step,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at l h
    omega
  · intro b
    have far : ¬together k x (y (p b)) (d.val+1) := by
      intro same
      have h := key b
      unfold together at same
      rw [same,Path.follows,Sibling] at h
      have e := congrArg Fin.val h
      cases b <;> cases q : (Event.path k x).dir d.val <;>
        simp only [q,Alias29.step,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at e <;>
        omega
    have off : p b ∉ retained k x y a (d.val+1) := fun h => far (mem_filter.mp h).2.2
    exact ⟨fun h => off (pairCenter plan d pair h).1,
      mem_filter.mpr ⟨mem_univ _,.double d p b pair rfl,off⟩⟩

#print axioms pairRestart
#print axioms finalCenter
#print axioms pairCenter
#print axioms service
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
