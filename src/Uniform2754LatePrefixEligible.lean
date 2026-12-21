import Uniform2754LatePrefixMembership
import Uniform2754LatePrefixPhysicalMove

/-! A new use belongs to the indicated pool and meets its age test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def available (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  pools (rowFor k n j) t (busy k x y tr t) (observed k x y tr t)

theorem use_mem (h : Legal k x y tr) (mem : i ∈ newUses tr t) :
    i ∈ available k x y tr t (freshAt k x y tr t i) := by
  have off := h.inactive mem
  change i ∈ pool (counted k x y tr t) (busy k x y tr t) _
  by_cases e : i ∈ counted k x y tr t <;> simp [pool,freshAt,e,off]

def resting (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  ∀ i ∉ busy k x y tr t, ∃ H fee, Dormant k x j H (observed k x y tr t i) fee ∧ H (y i)

theorem enabled_use (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (rest : resting k x y tr t) (a : ℕ)
    (choice : (i ∈ singles tr t ∧ a = 9) ∨ (i ∈ waiting tr (t+1) ∧ a = 8)) :
    enabled (rowFor k n j) t (freshAt k x y tr t i) a = true := by
  have mem : i ∈ newUses tr t := mem_union.mpr (choice.imp And.left And.left)
  have ok := use_mem h mem
  cases e : freshAt k x y tr t i
  · rw [e] at ok
    have age := booked_age ok
    have pos : 0 < observed k x y tr t i := Nat.zero_le _ |>.trans_lt age
    obtain ⟨H,fee,old,hy⟩ := rest i (h.inactive mem)
    have gap : phase (rowFor k n j) t + a ≤ t := by
      rcases choice with ⟨u,rfl⟩|⟨u,rfl⟩
      · have := h.single_age u old hy (z.counts.time i) pos
        omega
      · have := h.pair_age u old hy (z.counts.time i) pos
        omega
    unfold phase at gap
    simp only [enabled,Bool.false_or,decide_eq_true_eq]
    split at gap <;> split <;> omega
  · rfl

#print axioms enabled_use
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
