import Uniform2754LatePrefixBlockStep
import Uniform2754LatePrefixRegistry

/-! A running mask contains exactly those tests already made in this
four-date block. It is cleared when the block closes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {c : Calendar (Fin n)} {μ : Fin n → ℕ} {b : Fin 11} {t : ℕ} {m : Marks}

def Current (c : Calendar (Fin n)) (b : Fin 11) (t : ℕ) (μ : Fin n → ℕ) :=
  ∀ i s, s ∈ dates (μ i) ↔ date b s < t ∧ i ∈ c.helpers (date b s)

theorem current_start (c : Calendar (Fin n)) (b : Fin 11) :
    Current c b (4*b.val) (fun _ => 0) := by
  intro i s
  rw [dates_zero]
  simp [date]

def addDate (μ : Fin n → ℕ) (t : ℕ) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then μ i ||| 2^(t%4) else μ i

theorem Current.next (h : Current c b t μ) (eq : b.val = t/4) :
    Current c b (t+1) (addDate μ t (c.helpers t)) := by
  intro i s
  have same : t%4 = s.val ↔ date b s = t := by unfold date; omega
  by_cases hit : i ∈ c.helpers t
  · rw [addDate,if_pos hit,dates_or,mem_union,h,mem_dates,Nat.testBit_two_pow]
    by_cases e : date b s = t
    · simp [e,hit,(same.mpr e)]
    · have diff : t%4 ≠ s.val := mt same.mp e
      simp [diff,show date b s < t+1 ↔ date b s < t by omega]
  · rw [addDate,if_neg hit,h]
    by_cases e : date b s = t
    · simp [e,hit]
    · rw [show date b s < t+1 ↔ date b s < t by omega]

theorem Current.compile {K : Finset (Fin n)} (h : Current c b (t+1) μ)
    (r : Registry K μ m) (after : ∀ i s, i ∈ c.helpers (date b s) → date b s ≤ t) :
    Compiled c.tests b m := by
  obtain ⟨a,d,r⟩ := r
  refine ⟨a ++ d,μ,r.nodup,by rw [r.left,r.right,List.map_append],?_,?_⟩
  · intro i
    ext s
    rw [h]
    simp only [Calendar.tests,mem_filter,mem_univ,true_and]
    exact ⟨fun e => ⟨Nat.lt_succ_of_le (after i s e),e⟩,And.right⟩
  · intro i no
    exact r.absent i (fun e => no (List.mem_append.mpr (.inl e)))
      (fun e => no (List.mem_append.mpr (.inr e)))

#print axioms Current.next
#print axioms Current.compile
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
