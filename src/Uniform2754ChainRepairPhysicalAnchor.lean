import Uniform2754ChainRepairPhysicalAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

theorem startsEq {start : ℕ} {r : Run} {vs : List Visit} {d : Account}
    (h : (choose start d r vs).allowed s d) : (view r vs).starts=d.hot := by
  by_cases j : r=.dark
  · subst r
    cases vs with
    | nil => exact Eq.symm h
    | cons t ts =>
      simp only [choose,if_true,Act.allowed] at h
      simp only [view,if_true]
      split <;> exact h.1.symm
  simp only [choose,if_neg j,Act.allowed] at h
  simp only [view,if_neg j,h.1]
  cases (r.atSlot 0).central <;> cases (r.atSlot 3).live <;> rfl

def Archive.initial (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (u : Archive n) :=
  backward g u.masks u.tracks (terminalLane T K) bs u.rows

theorem anchor (h : u.admits B t s g c bs T K x) :
    ∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true := by
  intro i
  obtain ⟨stage,key,ok⟩ := h
  obtain ⟨good,_,endKey⟩ := stage i
  have last := key i
  change program s (c i) (script g i u.masks (u.tracks i) (c i) bs u.rows) at good
  change (process s (c i) (script g i u.masks (u.tracks i) (c i) bs u.rows)).hot=_ at endKey
  unfold Archive.initial
  cases bs with
  | nil =>
    simp only [script,process] at endKey
    rw [endKey,Function.comp_apply,←last]
    cases u.rows <;> by_cases j : i∈K <;> by_cases l : i∈T <;> simp [backward,terminalLane,j,l]
  | cons a bs =>
    cases e : u.rows with
    | nil => simp [e,compatible] at ok
    | cons y ys =>
      rw [e,script,program] at good
      exact (stepLaws _ _ _).1.trans (iff_of_eq (congrArg (·=true) (startsEq good.2.1)))

#print axioms anchor
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

