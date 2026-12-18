import Alias29ContactsProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace Run
def first : Run → ℕ
  | dark => 4
  | initial _ => 0
  | joins i _ | visit i | send i => i

def finalBit : Run → ℕ
  | dark => 4
  | initial j | joins _ j => min (j+1) 4
  | visit i | send i => i+1

def toll : Run → ℕ
  | initial _ | dark => 0
  | _ => 1

def wide : Run → Bool
  | send _ => true
  | _ => false

theorem span {r : Run} (h : r.valid) (d : r ≠ .dark) :
    r.first + r.toll ≤ r.finalBit ∧ r.first < r.finalBit ∧ r.finalBit ≤ 4 := by
  cases r <;> simp only [first,finalBit,valid,toll,ne_eq,not_true_eq_false] at * <;> omega

theorem weight {r : Run} (h : r.valid) (boost : ℕ) :
    (r.atom boost).copies * 2^(r.finalBit-r.first-r.toll) =
      16 * (if r.wide then boost else 1) := by
  cases r with
  | dark => rfl
  | initial j => change j ≤ 4 at h;interval_cases j <;> rfl
  | joins i j =>
    change i < j ∧ j ≤ 4 at h
    obtain ⟨l,k⟩ := h
    interval_cases j <;> interval_cases i <;> rfl
  | visit i => change i < 4 at h;interval_cases i <;> rfl
  | send i => change i < 4 at h;interval_cases i <;> simp [atom,first,finalBit,toll,wide]

theorem definite {r : Run} (h : r.valid) {n : ℕ} (l : r.first ≤ n) (u : n < r.finalBit) :
    r.atSlot n ≠ .silent := by
  cases r <;> simp only [first,finalBit,valid,atSlot] at * <;>
    (try split_ifs) <;> first | decide | omega

theorem arriving {r : Run} (h : r.valid) (t : r.toll=1) :
    (r.atSlot r.first).arrival = true := by
  cases r <;> simp [toll,first,atSlot,Event.arrival] at *

theorem outOrLive {r : Run} (h : r.valid) (d : r ≠ .dark) :
    ((r.atSlot 3).live=true ∧ r.finalBit=4) ∨
    ((r.atSlot (r.finalBit-1)).out = true ∧ (r.atSlot (r.finalBit-1)).extra=r.wide) := by
  cases r with
  | dark => contradiction
  | initial j => change j ≤ 4 at h;interval_cases j <;> decide
  | joins i j =>
    change i < j ∧ j ≤ 4 at h
    obtain ⟨l,k⟩ := h
    interval_cases j <;> interval_cases i <;> decide
  | visit i => change i < 4 at h;interval_cases i <;> decide
  | send i => change i < 4 at h;interval_cases i <;> decide

theorem active {r : Run} (h : r.valid) (t : r.toll=1) (start : ℕ)
    (l : start ≤ r.first) : r ∈ activeRuns start (decide (2 ≤ r.first)) := by
  apply List.mem_flatMap.mpr
  have d : r ≠ .dark := by rintro rfl;contradiction
  obtain ⟨_,a,b⟩ := span h d
  refine ⟨r.first, by simp [l,show r.first < 4 by omega],?_⟩
  cases r <;> simp [valid,toll,inRuns,first,streaks] at *
  rcases h with ⟨g,m⟩
  omega

end Run

def fixedDir (e : Event) (c : Bool) : Bool :=
  match e with
  | .depart | .enter | .send => !c
  | _ => c

theorem determined (x y : Site) (b c : Bool) (h : emit x b y c ≠ .silent) :
    b=fixedDir (emit x b y c) c := by
  by_cases f : (emit x b y c).arrival=true
  · have k := congrArg Prod.snd (forced f)
    cases e : emit x b y c <;> rw [e] at k f <;>
      simp [Event.arrival,requirement,fixedDir] at * <;> assumption
  unfold emit at *
  split_ifs at * <;> simp [Event.arrival,fixedDir] at *
  all_goals cases b <;> cases c <;> simp_all

theorem prescribed {a w : Path} {s n : ℕ} {r : Run} (hr : Models a w s r)
    (l : r.first ≤ n) (u : n < r.finalBit) :
    a.dir (s+n) = fixedDir (r.atSlot n) (w.dir (s+n)) := by
  have d : r ≠ .dark := by rintro rfl;exact absurd (l.trans_lt u) (lt_irrefl _)
  have e := hr.2 n (u.trans_le (Run.span hr.1 d).2.2)
  rw [← e]
  apply determined
  change slot a w s n ≠ .silent
  rw [e]
  exact Run.definite hr.1 l u
#print axioms prescribed
#print axioms Run.weight
end Short2755.Primary.RootGame.Alias29.Reentry
