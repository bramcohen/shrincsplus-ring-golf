import Uniform2752LargeFirstForcedTurn
import Uniform2752LargeFirstTrajectories

/-! RetainedContact2752 §1. Only the marked helper controls the near
exit. In the free case split the term equally between the two accounts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.BoundaryFrame
open Finset Contacts Donor Ordering Refresh
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {q : ℕ}

def exitShare (w : Path) (j : ℕ) (a : Fin 6) (p : Tapes (Fin q)) (l : Fin q) (e : Bool) : ℚ :=
  if initialZeros w j (a.val+1) then
    if enters p w l (j+1+a.val) = e then 1 else 0
  else 1/2

theorem share_nonneg (w : Path) (j : ℕ) (a : Fin 6) (p : Tapes (Fin q)) (l : Fin q) (e : Bool) :
    0 ≤ exitShare w j a p l e := by
  unfold exitShare
  split_ifs <;> norm_num

theorem share_sum (w : Path) (j : ℕ) (a : Fin 6) (p : Tapes (Fin q)) (l : Fin q) :
    ∑ e, exitShare w j a p l e = 1 := by
  rw [Fintype.sum_bool]
  by_cases h : initialZeros w j (a.val+1)
  · cases he : enters p w l (j+1+a.val) <;> simp [exitShare,h,he]
  simp only [exitShare,if_neg h]
  norm_num

def assign (l : Fin q) (c : Change) (z : Fin 11) : Option (Fin q) :=
  (Cases.compulsory c z).map fun _ => l

theorem arrival_slot {w : Path} {p : Tapes (Fin q)} {l : Fin q} {s : ℕ}
    (hs : s < 44) (atA : (p.pos l s).val = siteA w s)
    (entry : enters p w l s = true) :
    let C := Refresh.sameSite p w (Cases.block s)
    l ∈ freshSet C ∧ turn C l = Cases.step s := by
  intro C
  let i := Cases.step s
  have date : 4*(Cases.block s).val+i.val = s := by
    change 4*(s/4%11)+s%4 = s
    omega
  have after : p.pos l (s+1) = w.site (s+1) := by
    rw [p.follows]
    exact ((arrival_label atA).2 _).mpr (of_decide_eq_true entry)
  have yes : l ∈ C (i.val+1) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← Nat.add_assoc,date]
    exact after
  have no : l ∉ C i.val := by
    intro h
    have e := (mem_filter.mp h).2
    rw [date] at e
    exact (arrival_label atA).1 e
  exact ⟨mem_biUnion.mpr ⟨i.val,mem_range.mpr i.isLt,mem_sdiff.mpr ⟨yes,no⟩⟩,
    (unique_turn C (same_run p w _) i yes no).1⟩

theorem assign_fits {w : Path} {j : ℕ} (hj : j < 36) (a : Fin 6)
    {p : Tapes (Fin q)} {l : Fin q} (e : Bool)
    (mark : (frame w j).atSite a.val (p.pos l (j+1+a.val)) (1024+((2^a.val : ℕ) : ℤ)))
    (live : exitShare w j a p l e ≠ 0) (z : Fin 11) :
    let C := Refresh.sameSite p w z
    let c := scan (withExit w j (a.val+1) e) (a.val+1) j
    (∀ x, assign l c z = some x → x ∈ freshSet C) ∧
      (assign l c z).map (turn C) = Cases.compulsory c z := by
  intro C c
  rcases terminal_change (by omega) mark e with ⟨atA,hc⟩ | ⟨_,s,_,_,hc⟩
  · have hz := (at_arrival_iff (by omega) mark).mp atA
    have entry : enters p w l (j+1+a.val) = e := by
      by_contra ne
      exact live (by simp [exitShare,hz,ne])
    unfold c
    rw [hc]
    cases e with
    | false => simp [assign,Cases.compulsory]
    | true =>
      obtain ⟨mem,slot⟩ := arrival_slot (by omega) atA entry
      rw [show j+(a.val+1) = j+1+a.val by omega]
      by_cases h : z = Cases.block (j+1+a.val)
      · subst z
        simp [assign,Cases.compulsory,C,mem,slot]
      · simp [assign,Cases.compulsory,h]
  · unfold c
    rw [hc]
    simp [assign,Cases.compulsory]

#print axioms share_nonneg
#print axioms share_sum
#print axioms arrival_slot
#print axioms assign_fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.BoundaryFrame
