import Uniform2754ChainLateProofTraceTests

/-! The trace determines the pending-pair flag before each date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def directAt (a : Schedule n j) (t : ℕ) (i : Fin n) :=
  ∃ d : Fin j, d.val = t ∧ ∃ u, a d = .inl (i,u)

def pendingAt (a : Schedule n j) (t : ℕ) (i : Fin n) :=
  ∃ d : Fin j, d.val+1 = t ∧ ∃ p, a d = .inr p ∧ ∃ b, p b = i

theorem directUnique {t : ℕ} {i l : Fin n}
    (hi : directAt a t i) (hl : directAt a t l) : i = l := by
  obtain ⟨d,hd,u,hu⟩ := hi
  obtain ⟨e,he,v,hv⟩ := hl
  have eq := Fin.ext (hd.trans he.symm)
  subst e
  exact congrArg Prod.fst (Sum.inl.inj (hu.symm.trans hv))

theorem restartCases (plan : admissibleStops k x y a r) (t : ℕ) (i : Fin n) :
    i ∈ restart k x y a t ↔
      (directAt a t i ∧ i ∉ retained k x y a t) ∨ pendingAt a t i := by
  constructor
  · intro m
    obtain ⟨log,off⟩ := (mem_filter.mp m).2
    generalize eq : t+1 = s at log
    cases log with
    | single d u e => exact .inl ⟨⟨d,by omega,u,e⟩,off⟩
    | double d p b e own => exact .inr ⟨d,by omega,p,e,b,own⟩
  · rintro (⟨⟨d,rfl,u,e⟩,off⟩ | ⟨d,rfl,p,e,b,rfl⟩)
    · exact mem_filter.mpr ⟨mem_univ _,.single d u e,off⟩
    · exact ((pairRestart plan d e).2 b).2

theorem pending_iff (plan : admissibleStops k x y a r) (t : ℕ) :
    1 < (restart k x y a t).card ↔
      ∃ d : Fin j, d.val+1 = t ∧ ∃ p, a d = .inr p := by
  constructor
  · intro big
    obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp big
    by_contra none
    have only (q : Fin n) (h : q ∈ restart k x y a t) : directAt a t q := by
      rcases (restartCases plan t q).mp h with h | ⟨d,e,p,h,_⟩
      · exact h.1
      · exact (none ⟨d,e,p,h⟩).elim
    exact ne (directUnique (only i hi) (only l hl))
  · rintro ⟨d,rfl,p,h⟩
    exact pairSize plan d h

def pendingTests (z : Trace n j) (u : Ranks (Fin n)) :=
  (z 0).2.card ≤ 1 ∧ ∀ d : Fin j, 1 < (z d.succ).2.card →
    ∀ i ∈ (z d.castSucc).1, i ∈ (z d.succ).1 ∧
      Paths.ordinary (fun b => u.1 b i) d.val < Paths.ordinary u.2 d.val

theorem realizedPending {p : Profile} {z : Trace n j} {s : Finset (Fin n)}
    (ok : realizes k x y p z s) : pendingTests z (oldRanks k x y) := by
  obtain ⟨a,plan,e⟩ := ok.2.2
  rw [←e]
  constructor
  · apply le_of_not_gt
    intro h
    obtain ⟨d,hd,_⟩ := (pending_iff plan 0).mp h
    omega
  · intro d h i hi
    obtain ⟨v,hv,q,hq⟩ := (pending_iff plan (d.val+1)).mp h
    have eq : v = d := Fin.ext (Nat.succ.inj hv)
    subst v
    exact pairCenter plan d hq hi

#print axioms pending_iff
#print axioms realizedPending
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
