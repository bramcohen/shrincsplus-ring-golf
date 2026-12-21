import Uniform2754ChainLateProofTraceMass

/-! The number of distinct lanes seen since reset is exactly the
recent component of the terminal profile. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ}

def resetDate (j : ℕ) := j - j%4 - (if j%4 < 2 then 12 else 8)

def historySet (z : Trace n j) (l u : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ∃ d : Fin (j+1), l ≤ d.val ∧ d.val < u ∧ i ∈ (z d).1 ∪ (z d).2

theorem history_step (z : Trace n j) (l : ℕ) (d : Fin (j+1)) (h : l ≤ d.val) :
    historySet z l (d.val+1) = historySet z l d.val ∪ ((z d).1 ∪ (z d).2) := by
  ext i
  simp only [historySet,mem_filter,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨v,hv,lt,m⟩
    by_cases e : v.val = d.val
    · have eq : v = d := Fin.ext e
      exact .inr (eq ▸ m)
    exact .inl ⟨v,hv,by omega,m⟩
  · rintro (⟨v,hv,lt,m⟩ | m)
    · exact ⟨v,hv,by omega,m⟩
    · exact ⟨d,h,by omega,m⟩

theorem period_add (r : Fin n → ℕ) {l m u : ℕ} (a : l ≤ m) (b : m ≤ u) :
    (period r m u).card + (period r l m).card = (period r l u).card := by
  have dis : Disjoint (period r m u) (period r l m) := by
    rw [disjoint_left]
    intro i h g
    exact (Nat.not_le_of_lt (mem_filter.mp h).2.1) (mem_filter.mp g).2.2
  rw [←card_union_of_disjoint dis]
  congr 1
  ext i
  simp only [period,mem_union,mem_filter,mem_univ,true_and]
  omega

theorem profile_recent (r : Fin n → ℕ) (s : Finset (Fin n)) :
    (runProfile j r s).recent = (period r (resetDate j) (j+1)).card := by
  let b := j-j%4
  have join (l m : ℕ) (a : l ≤ m) (h : m ≤ j+1) :=
    period_add r a h
  have bound (l : ℕ) : (period r l (j+1)).card ≤ n := by
    simpa using card_le_univ (period r l (j+1))
  simp only [runProfile,packed,resetDate]
  rw [join (b-4) b (by omega) (by omega),join (b-8) (b-4) (by omega) (by omega)]
  split
  · rw [join (b-12) (b-8) (by omega) (by omega),min_eq_right (bound _)]
  · rw [Nat.add_zero,min_eq_right (bound _)]

theorem history_period {k : Fin 3} {x : Ticket} {b : Bucket n} {z : Trace n j}
    {s : Finset (Fin n)} {p : Profile} (h : realizes k x b p z s) (l : ℕ) :
    historySet z l (j+1) = period (finish z) l (j+1) := by
  obtain ⟨a,plan,e⟩ := h.2.2
  ext i
  have spec := lastReached (plan.2.2 i)
  have top := (plan.2.2 i).2.1
  simp only [historySet,period,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨d,hd,lt,m⟩
    rw [←e] at m
    have le := spec.2 (d.val+1) lt (next_iff.mpr m)
    exact ⟨by omega,top⟩
  · rintro ⟨lo,hi⟩
    let d : Fin (j+1) := ⟨finish z i-1,by omega⟩
    refine ⟨d,by unfold d; simp; omega,d.isLt,?_⟩
    rw [←e]
    apply next_iff.mp
    rw [show d.val+1 = finish z i by unfold d; simp; omega]
    exact spec.1

theorem recent_count {k : Fin 3} {x : Ticket} {b : Bucket n} {z : Trace n j}
    {s : Finset (Fin n)} {p : Profile} (h : realizes k x b p z s) :
    (historySet z (resetDate j) (j+1)).card = p.recent := by
  rw [history_period h,←h.2.1,profile_recent]

#print axioms recent_count
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
