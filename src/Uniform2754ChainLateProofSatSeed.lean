import Uniform2754ChainLateProofSatRec
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000

/-- The part of a successor independent of the output flag, mark, and count. -/
structure Seed where
  age : ℕ
  y : ℕ
  z : ℕ
  ty : ℕ
  tz : ℕ
  deriving DecidableEq

def seed (n b age : ℕ) (w : Window) (j : ℕ) : Seed :=
  let d := depth b age w j
  if d = 1 then
    ⟨1,0,min (n-j) (up4 (w.x + if age = 1 then w.z else w.y)),0,0⟩
  else if d = 2 then
    ⟨2,w.x,min (n-j-w.x) (up4 w.z),w.tx,0⟩
  else
    let r := min w.y (n-w.x-j)
    ⟨d,w.x,r,w.tx,if r = 0 then 0 else w.ty⟩

def Seed.window (h : Seed) (j a s : ℕ) : Window :=
  ⟨s,j-s,h.y,h.z,Badges.raise a,h.ty,h.tz⟩

def Seed.gain (h : Seed) (j : ℕ) (Q : Page) : Gain :=
  fun o a s => if 10 < s then Q.pool o s else Q.fine o h.age (h.window j a s)

theorem next_eq (n b age : ℕ) (w : Window) (j : ℕ) (Q : Page) :
    next n b Q age w j = (seed n b age w j).gain j Q := by
  funext o a s
  by_cases h : depth b age w j = 1
  · simp only [next,seed,Seed.gain,Seed.window,shift,h,if_true]
  by_cases h' : depth b age w j = 2
  · simp only [next,seed,Seed.gain,Seed.window,shift,h',if_true,show ¬ (2:ℕ)=1 by decide,if_false]
  simp only [next,seed,Seed.gain,Seed.window,shift,h,h',if_false,move]

/-- Past the first step, all windows with the same first two cohorts
share a continuation for each degree, regardless of the oldest tag and count. -/
theorem shareSeed (n b age j : ℕ) (w : Window) (z tz : ℕ) (ha : 2 ≤ age) :
    seed n b age {w with z := z, tz := tz} j = seed n b age w j := by
  have no : depth b age w j ≠ 2 := by
    unfold depth
    split <;> omega
  have same : depth b age {w with z := z, tz := tz} j = depth b age w j := rfl
  simp only [seed,same,no,show age ≠ 1 by omega,if_false]


/-- A zero in the sparse table means that no bound is available. -/
def Covers (unit : ℕ) (Q V : Page) :=
  (∀ o age w, V.fine o age w ≠ 0 → Q.fine o age w ≤ V.fine o age w * unit) ∧
  (∀ o s, V.pool o s ≠ 0 → Q.pool o s ≤ V.pool o s * unit)

theorem Covers.gain {unit : ℕ} {Q V : Page} (h : Covers unit Q V)
    (t : Seed) (j : ℕ) (o : Bool) (a s : ℕ) (nz : t.gain j V o a s ≠ 0) :
    t.gain j Q o a s ≤ t.gain j V o a s * unit := by
  unfold Seed.gain at nz ⊢
  split at nz <;> rename_i hs
  · rw [if_pos hs, if_pos hs]
    exact h.2 o s nz
  rw [if_neg hs, if_neg hs]
  exact h.1 o _ _ nz

#print axioms next_eq
#print axioms shareSeed
#print axioms Covers.gain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
