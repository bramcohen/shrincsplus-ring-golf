import Uniform2752LargeFirstAlphabet
import Uniform2752MarkedRun
import Alias29ContactsGuard

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Rank

theorem classify (C B : ℕ → Prop) (r : ℕ) (hr : r ≤ 4) (start : C r)
    (before : ∀ i, i < r → ¬ C i)
    (single : ∀ i, r ≤ i → i < 4 → C (i+1) → C i)
    (step : ∀ i, C i → (B i ↔ C (i+1))) :
    ∃ d : ℕ, r ≤ d ∧ d ≤ 4 ∧
      (∀ i, i ≤ 4 → (C i ↔ r ≤ i ∧ i ≤ d)) ∧
      ∀ i, i < 4 → C i → (B i ↔ i < d) := by
  let S := (range 5).filter C
  have h : r ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩
  let d := S.max' ⟨r,h⟩
  have hd : d ∈ S := max'_mem _ _
  have le : r ≤ d := le_max' _ _ h
  have bound : d ≤ 4 := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)
  have atD : C d := (mem_filter.mp hd).2
  have all (i : ℕ) (hi : i ≤ 4) : C i ↔ r ≤ i ∧ i ≤ d := by
    constructor
    · intro ci
      exact ⟨le_of_not_gt fun lt => before i lt ci,
        le_max' S i (mem_filter.mpr ⟨mem_range.mpr (by omega),ci⟩)⟩
    · rintro ⟨a,b⟩
      have back (n : ℕ) : r ≤ d-n → C (d-n) := by
        induction n with
        | zero => exact fun _ => atD
        | succ n ih =>
          intro h
          by_cases small : d ≤ n
          · rw [show d-(n+1) = r by omega]
            exact start
          · apply single _ h (by omega)
            rw [show d-(n+1)+1 = d-n by omega]
            exact ih (by omega)
      simpa [Nat.sub_sub_self b] using back (d-i) (by omega)
  refine ⟨d,le,bound,all,?_⟩
  intro i hi ci
  have := (all i (by omega)).mp ci
  rw [step i ci,all _ (by omega)]
  omega

theorem pick_run (C B : ℕ → Prop) (r : ℕ) (hr : r ≤ 4) (start : C r)
    (before : ∀ i, i < r → ¬ C i)
    (single : ∀ i, r ≤ i → i < 4 → C (i+1) → C i)
    (step : ∀ i, C i → (B i ↔ C (i+1))) (t : Digits) (y : Letter) :
    ∃ x ∈ branch r t y, x.miss = misses (fun i => C i.val) (fun i => B i.val) t y.digits ∧
      (x.carry = true ↔ C 4) := by
  obtain ⟨d,rd,hd,live,same⟩ := classify C B r hr start before single step
  unfold branch
  dsimp only
  by_cases e : d = 4
  · refine ⟨_,List.mem_map.mpr ⟨stays r t y.digits,List.mem_cons_self, rfl⟩,?_,?_⟩
    · exact (stays_eq _ _ _ _ r (fun i => by rw [live _ (by omega)]; omega)
        (fun i hi => (same i.val i.isLt hi).mpr (by omega))).symm
    · simp [stays,live 4 le_rfl,hr,e]
  · let i : Fin 4 := ⟨d,by omega⟩
    have m : i ∈ (List.finRange 4).filter (fun a => decide (r ≤ a.val)) := by
      simp [i,rd]
    refine ⟨_,List.mem_map.mpr ⟨stops r t y.digits i,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,m,rfl⟩),rfl⟩,?_,?_⟩
    · exact (stops_eq _ _ _ _ r i (fun a => live a.val (by omega))
        (fun a => same a.val a.isLt)).symm
    · simp [stops,live 4 le_rfl,show ¬ 4 ≤ d by omega]

def liveAt (a w : Path) (s i : ℕ) := a.site (s+i) = w.site (s+i)

theorem persist (a w : Path) (s i j : ℕ) (le : i ≤ j) (hj : j < 4)
    (hi : liveAt a w s i) (next : liveAt a w s (j+1)) : liveAt a w s j := by
  have h := MiddleBand.central_run (fun _ : Unit => a) w s i j le hj ()
    (mem_filter.mpr ⟨mem_univ _,hi⟩) (mem_filter.mpr ⟨mem_univ _,next⟩)
  exact (mem_filter.mp h).2

theorem live_step (a w : Path) (s i : ℕ) (h : liveAt a w s i) :
    a.dir (s+i) = w.dir (s+i) ↔ liveAt a w s (i+1) := by
  unfold liveAt at *
  rw [← Nat.add_assoc,a.follows,w.follows,h]
  constructor
  · intro e
    rw [e]
  · intro e
    cases ha : a.dir (s+i) <;> cases hw : w.dir (s+i) <;>
      rw [ha,hw] at e <;> first | rfl | exact (stepDiff _ false e).elim | exact (stepDiff _ true e).elim

theorem actual_run (k : Fin 3) (z : Fin 11) (r x : Ticket) (u : ℕ) (hu : u ≤ 4)
    (start : liveAt (Event.path k x) (Event.path k r) (4*z.val) u)
    (arr : 0 < u → ¬ liveAt (Event.path k x) (Event.path k r) (4*z.val) (u-1)) :
    ∃ a ∈ branch u (ticketDigits z r) (letterAt z ((Paths.splitRanks x.2).1 z)),
      a.miss = misses (centered k z r x) (following k z r x) (ticketDigits z r) (ticketDigits z x) ∧
      (a.carry = true ↔ liveAt (Event.path k x) (Event.path k r) (4*z.val) 4) := by
  let A := Event.path k x
  let W := Event.path k r
  let s := 4*z.val
  have before (i : ℕ) (hi : i < u) : ¬ liveAt A W s i := by
    intro prev
    apply arr (by omega)
    exact persist A W s i (u-1) (by omega) (by omega) prev (by
      rw [show u-1+1 = u by omega]
      exact start)
  exact pick_run (liveAt A W s) (fun i => A.dir (s+i) = W.dir (s+i)) u hu start before
    (fun i le hi => persist A W s u i le hi start) (live_step A W s) _ (letterAt z ((Paths.splitRanks x.2).1 z))

end Rank

#print axioms Rank.pick_run
#print axioms Rank.actual_run
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
