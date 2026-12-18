import Alias29PinAllCosts
import Alias29PinAllPick
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Whole
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
variable (t : Whole H)
def active (j : H) := (t.run j).toll=1 ∨ (t.marks j).isSome=true ∨ (j ∈ t.team ∧ t.run j=.dark)
def used := univ.filter t.active
def raw := t.mergedFee * ∏ j, bits8 (t.run j)
def flat (g : H → Status) := t.raw * ∏ j ∈ t.used, density (g j)
def single (g : H → Status) (j : H) :=
  bits8 (t.run j) * if t.active j then density (g j) else 1
theorem nonnegative (u : ℕ) (g : H → Status) (j : H) : 0 ≤ t.charge u g j := by
  rw [charge]
  split
  · rw [oneFee];split
    · exact nnOrdinary ..
    exact nnPin ..
  exact nnBand ..
theorem singleCap (hu : Width u) (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (ok : t.possible w R g) (j : H) :
    t.charge u g j ≤ t.single g j := by
  have a := ok.1.1 j
  have b := ok.2.2.1 j
  have z := runCap hu (old j) a.1 b.1
  rw [single,active,charge]
  split
  · rename_i h
    obtain ⟨l,v⟩ := ok.1.2 j h
    rw [oneFee,l]
    rcases v with v|v
    · have n : t.run j≠.dark := by intro e;rw [live,e] at v;contradiction
      simpa [v,h,n,simpleRun,mul_comm] using z
    rw [live,v]
    have u1 : oldEnough 44 (g j) := by
      have n := a.2.1
      rw [v] at n
      have q := old j
      cases e : g j with
      | pending => trivial
      | centered => rw [e] at n;contradiction
      | released d i rad m =>
        rw [e] at q
        obtain ⟨_,hd,hi,_⟩ := q.2
        change 4*d+i+1+8 ≤ 44
        omega
    simpa [Run.atSlot,Event.live,h,bits8,Run.first8,Run.finalBit8,density]
      using pinCap hu (old j) (by decide : 36 ≤ 44) le_rfl u1
  rename_i h
  apply (costCap hu (old j) a b).trans
  cases e : t.marks j with
  | none => simp [simpleCost,simpleRun,h,mul_comm]
  | some k =>
    have f := (a.2.2 k e).1
    simp [simpleCost,f,bits8,Run.first8,Run.finalBit8]
theorem flatCap (hu : Width u) (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (ok : t.possible w R g) : t.bill u g ≤ t.flat g := by
  rw [merge _ _ _ ok.2.1]
  have z : (∏ j, t.charge u g j) ≤ ∏ j, t.single g j :=
    prod_le_prod (fun j _ => t.nonnegative u g j) (fun j _ => t.singleCap hu old ok j)
  refine (mul_le_mul_of_nonneg_right z (show 0 ≤ t.mergedFee by unfold mergedFee merged;positivity)).trans ?_
  simp only [flat,raw,single,prod_mul_distrib,used,prod_filter]
  exact le_of_eq (by ring)
#print axioms flatCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Whole
