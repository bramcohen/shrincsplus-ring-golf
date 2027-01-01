import RetainDemandWord2752

namespace RetainDemand2752
open WarmDemand2752 (Level live)
open WarmMemo2752 (Memo store covers possible possible_eq lookup_store)
open WarmSweep2752
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Full (fs : List Level) (D R : Nat) (m : Memo) :=
  ∀ r ≤ R, ∀ d ≤ D, request fs m r d = true

variable {fs : List Level} {D R : Nat} {m : Memo}

theorem start (fs : List Level) (D : Nat) (m : Memo) : Full fs D 0 m := by
  intro r hr d _
  simp [request, terminal, show r = 0 by omega]

theorem empty (D R : Nat) : Full [] D R .empty := by
  intro r hr d _
  by_cases h : r = 0
  · simp [request,terminal,h]
  have n : possible [] d r ≠ true := by
    simp [possible_eq,live,WarmDemand2752.marked,WarmDemand2752.support,h]
  simp [request,covers,n]

theorem skip (h : Full fs D R m) (hr : R+1 ≤ 512)
    (no : ¬(possible fs D (R+1) = true ∧ terminal fs (R+1) ≠ true)) :
    Full fs D (R+1) m := by
  intro r le d hd
  by_cases e : r = R+1
  · subst r
    by_cases t : terminal fs (R+1) = true
    · simp [request,t]
    have p : possible fs d (R+1) ≠ true := fun a =>
      no ⟨(possible_eq ..).mpr (WarmPath2752.mono hr hd ((possible_eq ..).mp a)),t⟩
    simp [request,covers,p]
  exact h r (by omega) d hd

theorem write (h : Full fs D R m) (hr : R+1 ≤ 512) (w : Nat) :
    Full fs D (R+1) (store D w 9 (R+1-1) m) := by
  intro r le d hd
  by_cases z : r = 0
  · simp [request,terminal,z]
  have a : r-1 < 2^9 := by omega
  have b : R+1-1 < 2^9 := by omega
  unfold request covers WarmMemo2752.find
  rw [lookup_store _ _ _ _ _ _ a b]
  by_cases e : r = R+1
  · subst r
    simp [hd]
  rw [if_neg (show r-1 ≠ R+1-1 by omega)]
  exact h r (by omega) d hd

theorem test_ok {h : Level} {ts : List Level} {prev : Memo} {T : Nat}
    (pos : ∀ f ∈ h::ts, 0 < f.v)
    (below : Full ts D T prev) (cur : Full (h::ts) D R m) (hr : R+1 ≤ T) :
    WarmAction2752.test h ts prev m (R+1) D = true := by
  unfold WarmAction2752.test
  split
  · apply List.all_eq_true.mpr
    intro f hf
    have := pos f hf
    exact cur _ (by omega) _ (by omega)
  · apply List.all_eq_true.mpr
    intro j _
    exact below _ (by omega) _ (by omega)

end RetainDemand2752
