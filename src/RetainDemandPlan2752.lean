import RetainDemandMemo2752

namespace RetainDemand2752
open WarmDemand2752 (Level)
open WarmMemo2752 (Memo possible)
open WarmSweep2752 (sweep terminal accept)
open WarmAction2752 (Plan test)
open WarmCoverage2752 (scan sufficient)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def fill (fs : List Level) (D : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | r+1 =>
    let z := fill fs D r
    if possible fs D (r+1) = true ∧ terminal fs (r+1) ≠ true then
      (z.1+1,append z.2 z.1 (r+1-1+512*D))
    else z

def fallback (D R : Nat) : List Level → Plan
  | [] => []
  | h::ts => fill (h::ts) D R :: fallback D R ts

theorem fill_ok {h : Level} {ts : List Level} {D R : Nat} {prev : Memo}
    (pos : ∀ f ∈ h::ts, 0 < f.v) (hd : D ≤ 31) (hr : R ≤ 512)
    (below : Full ts D R prev) (n : Nat) (hn : n ≤ R) :
    let z := fill (h::ts) D n
    let a := sweep (h::ts) D (test h ts prev) (fun _ _ _ => 0) z.2 z.1
    z.2 < 16384^z.1 ∧ a.2 = true ∧ Full (h::ts) D n a.1 := by
  induction n with
  | zero => exact ⟨by simp [fill],rfl,start _ _ _⟩
  | succ n ih =>
    obtain ⟨fit,prior,cur⟩ := ih (by omega)
    have le : n+1 ≤ 512 := by omega
    rw [fill]
    dsimp only
    split
    next p =>
      dsimp only
      rw [extend _ _ _ _ _ _ _ fit hd (by omega) le]
      refine ⟨bound fit (by omega), ?_, write cur le _⟩
      simp only [Bool.and_eq_true,accept,decide_eq_true_eq]
      exact ⟨prior,⟨by omega,le,Nat.le_refl _⟩,p.1,p.2,test_ok pos below cur hn⟩
    next p => exact ⟨fit,prior,skip cur le p⟩

theorem fallback_ok {D R : Nat} (hd : D ≤ 31) (hr : R ≤ 512)
    (fs : List Level) (pos : ∀ f ∈ fs, 0 < f.v) :
    let z := scan D fs (fallback D R fs)
    z.2 = true ∧ Full fs D R z.1 := by
  induction fs with
  | nil => exact ⟨rfl,empty D R⟩
  | cons h ts ih =>
    obtain ⟨prev,below⟩ := ih (fun f hf => pos f (List.mem_cons_of_mem _ hf))
    obtain ⟨_,ok,cur⟩ := fill_ok pos hd hr below R (Nat.le_refl _)
    rw [fallback,scan]
    exact ⟨Bool.and_eq_true_iff.mpr ⟨prev,ok⟩,cur⟩

def choose (D r : Nat) (fs : List Level) (hint : Plan) :=
  if sufficient D fs hint r then hint else fallback D r fs

theorem covered {D r : Nat} (hd : D ≤ 31) (hr : r ≤ 512)
    {fs : List Level} (pos : ∀ f ∈ fs, 0 < f.v) (hint : Plan)
    (g : WarmSheet2752.Layout) (x : WarmRaw2752.Mode) :
    WarmPass2752.covered g x D fs (choose D r fs hint) r = true := by
  rw [WarmCoverage2752.covered_eq,choose]
  split
  next h => exact h
  next =>
    obtain ⟨ok,replies⟩ := fallback_ok hd hr fs pos
    exact Bool.and_eq_true_iff.mpr ⟨ok,replies r (Nat.le_refl _) D (Nat.le_refl _)⟩

end RetainDemand2752
