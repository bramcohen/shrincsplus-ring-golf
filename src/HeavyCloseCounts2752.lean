import HeavyCloseRound2752
import HeavyExpandCounts2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

open LoadFamily
variable {r : Row} {s : State}

theorem output_ok (h : Counts r s) (t : ℕ) (p : Prices) :
    AllCounts r (output r t s p) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  have le : i ≤ s.center := Nat.le_of_lt_succ (List.mem_range.mp hi)
  rw [emitCount] at hx
  split at hx
  · simp at hx
  rename_i gate
  have last : t = r.last → i = s.center := by
    intro eq
    by_contra ne
    exact gate (by simp [eq,ne])
  obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨mode,hm,hv⟩ := List.mem_flatMap.mp hv
  have fit := fits_moves h le last 1 mode (List.mem_range.mp hm) hv
  unfold pay emit at hx
  split at hx
  · simp at hx
  obtain rfl := List.mem_singleton.mp hx
  exact fit.target {} (Nat.zero_le _) t

abbrev Parcel := State × Prices

def parcel (r : Row) (t : ℕ) (x : State × ℕ) : Parcel :=
  let a := x.1.reset r t
  (masked a {},fees r t a a.marks x.2)

theorem parcel_ok {x : State × ℕ} (h : Counts r x.1) (t : ℕ) :
    Counts r (parcel r t x).1 :=
  ⟨(h.reset t).busy,(h.reset t).count,Nat.zero_le _⟩

theorem parcel_eq {x : State × ℕ} (h : Counts r x.1) {t : ℕ} (cl : closing r t = true)
    (f : State → ℚ) :
    (x.2:ℚ) * step rankPrice r t f x.1 =
      linear r t (parcel r t x).1 (parcel r t x).2 f := by
  let a := x.1.reset r t
  exact source_eq cl x.1 (masked a {}) a.marks rfl (h.reset t).active x.2 f

#print axioms output_ok
#print axioms parcel_ok
#print axioms parcel_eq
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
