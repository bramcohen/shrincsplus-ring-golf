import Uniform2752LargeFirstReadMixed

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {w b : Path} {s : ℕ}

theorem arrival_far (w : Path) (s : ℕ) :
    ¬ Rank.adjacent w s (Rank.arrivalSite w s) := by
  unfold Rank.adjacent Rank.arrivalSite
  cases w.dir s <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem decline_close (h : (Rank.decline w s).witness b w.dir) :
    Rank.adjacent w (s+1) (b.site (s+1)).val := by
  have e : (b.site (s+1)).val = (Rank.decline w s).dst := h.2.1
  rw [e,Rank.decline_site]
  unfold Rank.adjacent
  split <;> omega

theorem decline_point (h : (Rank.decline w s).witness b w.dir)
    (z : Interval) (pt : z.finish = z.start)
    (far : ¬ Rank.adjacent w z.start (b.site z.start).val) :
    preceding z (Rank.decline w s) ∨ preceding (Rank.decline w s) z := by
  have ne : z.start ≠ s+1 := fun e => far (e.symm ▸ decline_close h)
  unfold preceding
  simp only [Rank.decline]
  by_cases le : z.start ≤ s
  · rcases le.lt_or_eq with lt|eq
    · exact Or.inl (Or.inl (by omega))
    exact Or.inl (Or.inr ⟨by omega,True.intro,by omega⟩)
  exact Or.inr (Or.inl (by omega))

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

local notation "w₀" => Event.path k r

theorem run_initial (a : Runs t c) :
    ((paths45 k v (name a)).site (visit a).start).val = ((w₀).site (visit a).start).val ∨
    ((paths45 k v (name a)).site (visit a).start).val = Rank.arrivalSite w₀ (visit a).start ∧
      (paths45 k v (name a)).dir (visit a).start = !((w₀).dir (visit a).start) := by
  have h := p.run_witness k t r S c labels x y fallback v ok a
  have bit := h.2.2 _ le_rfl (p.run_times k t r c x a).2.1
  rcases a with i|i|i
  · exact Or.inl h.1
  all_goals
    refine Or.inr ⟨h.1,bit.trans ?_⟩
    simp only [runPoint,runDirection,Sum.elim_inr,Sum.elim_inl,extraPoint,fixedPoint,
      extraDir,fixedDir,Rank.incomingInterval,Rank.incomingDir,if_true]

theorem decline_run (a : Runs t c) (d : ℕ)
    (h : (Rank.decline w₀ d).witness (paths45 k v (name a)) (w₀).dir) :
    preceding (Rank.decline w₀ d) (visit a) ∨ preceding (visit a) (Rank.decline w₀ d) := by
  have far : ¬ Rank.adjacent w₀ d ((paths45 k v (name a)).site d).val := by
    have eq : ((paths45 k v (name a)).site d).val = Rank.arrivalSite w₀ d := h.1
    rw [eq]
    exact arrival_far _ _
  have start := p.run_initial k t r S c labels x y fallback v ok a
  rcases lt_trichotomy (visit a).start d with lt|eq|gt
  · exact Or.inr (Or.inl (p.run_gap k t r S c labels x y fallback v ok a d lt far))
  · rw [eq] at start
    rcases start with on|⟨_,bit⟩
    · exact (far (Or.inl on)).elim
    have hit := h.2.2 d le_rfl (Nat.lt_succ_self d)
    rw [bit] at hit
    cases hd : (w₀).dir d <;> simp [hd] at hit
  rcases (show d+1 ≤ (visit a).start from gt).lt_or_eq with lt|eq
  · exact Or.inl (Or.inl lt)
  rw [← eq] at start
  rcases start with on|⟨arr,_⟩
  · have endAt : ((paths45 k v (name a)).site (d+1)).val = (Rank.decline w₀ d).dst := h.2.1
    rw [Rank.decline_site,on] at endAt
    split at endAt <;> omega
  have near := decline_close h
  rw [arr] at near
  exact (arrival_far _ _ near).elim

#print axioms decline_point
#print axioms decline_run
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
