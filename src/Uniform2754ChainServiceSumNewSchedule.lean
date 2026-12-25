import Uniform2753Ranks
import Uniform2753Wire

namespace Uniform2753.Fold.Row
open Uniform2753.Bridge Finset Alt131 Alias29.Shortage Alias29.SearchCost
noncomputable section

/- A first occurrence beyond the interval uses the right endpoint plus one. -/
theorem first_le_iff (r : Row) (c p d n j : ℕ) (len : d ≤ j+n) :
    r.first c p n j ≤ d ↔ ∃ k, j ≤ k ∧ k < d ∧ r.schedule c k = p := by
  induction n generalizing j with
  | zero =>
    rw [first]
    constructor
    · omega
    · rintro ⟨k,h1,h2,_⟩; omega
  | succ n ih =>
    rw [first]
    split
    next hit =>
      constructor
      · intro h; exact ⟨j,le_rfl,h,hit⟩
      · rintro ⟨k,h1,h2,_⟩; omega
    next miss =>
      rw [ih (j+1) (by omega)]
      constructor
      · rintro ⟨k,h1,h2,h3⟩; exact ⟨k,by omega,h2,h3⟩
      · rintro ⟨k,h1,h2,h3⟩
        have ne : j ≠ k := fun e => miss (e.symm ▸ h3)
        exact ⟨k,by omega,h2,h3⟩

def start (r : Row) (d : Digits) (c : ℕ) := r.top c - d c
def scans (r : Row) (d : Digits) (p : ℕ) : Prop :=
  ∃ c < r.size, r.plain ≤ c ∧ ∃ j < d c, r.schedule c j = p

def replays (r : Row) (d : Digits) (p : ℕ) : Prop :=
  ∃ c < r.size, r.plain ≤ c ∧ ∃ k, r.start d c ≤ k ∧ k < r.top c ∧
    r.schedule c (r.top c - 1 - k) = p

theorem start_steps {r : Row} {d : Digits} (v : r.Valid d) {c : ℕ} (hc : c < r.size) :
    r.start d c + d c = r.top c := by
  have h := v.1 c hc
  unfold start top
  omega

theorem scans_iff {r : Row} {d : Digits} (v : r.Valid d) (p : ℕ) :
    r.scans d p ↔ r.replays d p := by
  constructor
  · rintro ⟨c,hc,hh,j,hj,e⟩
    have := start_steps v hc
    refine ⟨c,hc,hh,r.top c - 1 - j,by omega,by omega,?_⟩
    rwa [show r.top c - 1 - (r.top c - 1 - j) = j by omega]
  · rintro ⟨c,hc,hh,k,hk,he,e⟩
    have := start_steps v hc
    exact ⟨c,hc,hh,r.top c - 1 - k,by omega,e⟩

theorem covers_iff_scans {r : Row} {d : Digits} (v : r.Valid d) :
    r.Covers d ↔ ∀ p < r.m+3, r.scans d p := by
  unfold Covers scans
  apply forall_congr'; intro p
  apply forall_congr'; intro _
  apply exists_congr; intro c
  constructor
  · rintro ⟨hc,e⟩
    have h := v.1 c hc
    have hn : ¬c < r.plain := fun lt => (Nat.not_le.mpr h) (by simpa [cap,lt] using e)
    rw [cap, if_neg hn, first_le_iff _ _ _ _ _ _ (by unfold top; omega)] at e
    obtain ⟨j,_,hj,hit⟩ := e
    exact ⟨hc,le_of_not_gt hn,j,hj,hit⟩
  · rintro ⟨hc,hl,j,hj,hit⟩
    have h := v.1 c hc
    refine ⟨hc,?_⟩
    rw [cap, if_neg (not_lt.mpr hl), first_le_iff _ _ _ _ _ _ (by unfold top; omega)]
    exact ⟨j,Nat.zero_le _,hj,hit⟩

theorem covers_iff_replays {r : Row} {d : Digits} (v : r.Valid d) :
    r.Covers d ↔ ∀ p < r.m+3, r.replays d p :=
  (covers_iff_scans v).trans (forall_congr' fun p => forall_congr' fun _ => scans_iff v p)

variable (i : Fin 4)
def rankIndex (x : ℕ) : Fin (newNX i) :=
  ⟨x % newNX i, Nat.mod_lt _ ((gates i i.isLt).1.trans_le (gates i i.isLt).2.1)⟩

def digitsOf (e : Ranking i) (x : ℕ) : Digits :=
  (chosen i).vec (e.symm (rankIndex i x)).val

theorem digits_valid (e : Ranking i) (x : ℕ) : (chosen i).Valid (digitsOf i e x) :=
  ((chosen i).mem_total _).mp (e.symm (rankIndex i x)).property

theorem rank_replays (e : Ranking i) (t : ℕ) (ht : t < newCT i) (x : ℕ) :
    x % newNX i ∈ (makeRanks i e t ht).ranks ↔
      ∀ p < (chosen i).m+3, (chosen i).replays (digitsOf i e x) p := by
  have h := rankAllowed i e t ht (e.symm (rankIndex i x))
  rw [e.apply_symm_apply] at h
  exact h.trans ((and_iff_right (digits_valid i e x)).trans (covers_iff_replays (digits_valid i e x)))

theorem gate_replays (e : Ranking i) (t : ℕ) (ht : t < newCT i) (x : ℕ) :
    allowed (newNX i) (newCT i) KH t (makeRanks i e t ht).ranks x = true ↔
      x < KH * newCT i * newNX i ∧ x / newNX i % newCT i = t ∧
      ∀ p < (chosen i).m+3, (chosen i).replays (digitsOf i e x) p := by
  rw [allowed,decide_eq_true_eq, rank_replays]

#print axioms gate_replays
end
end Uniform2753.Fold.Row
