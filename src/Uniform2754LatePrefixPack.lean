import Uniform2754LatePrefixFlagEnd

/-! A profile may lose older extras, but releases in the last eight
transitions are permanent. Translate this sandwich to compatibility. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open scoped Classical
noncomputable section

def present (P : Prop) := if P then 1 else 0

def windowBit (r : Row) (F : ℕ → Prop) (i : ℕ) :=
  present (∃ u, r.block - 4*(3-i) ≤ u ∧ u < r.block - 4*(2-i) ∧ F u)

variable {r : Row} {s : State} {E W F : ℕ → Prop}

theorem Signals.upper (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    (sub : ∀ u, F u → E u) {i : ℕ} (hi : i < 3) (ok : i = 0 → r.last%4 < 2) :
    windowBit r F i ≤ (s.flags.testBit i).toNat := by
  unfold windowBit present
  split
  · rename_i w
    obtain ⟨u,a,b,e⟩ := w
    rw [(h.older lo hi ok).mpr ⟨u,a,b,sub u e⟩]
    exact le_rfl
  · exact Nat.zero_le _

theorem Signals.permanent (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    (sub : ∀ u, F u → E u) (late : ∀ u ≤ r.last, r.last ≤ u+8 → E u → F u)
    {i : ℕ} (which : i = 2 ∨ (i = 1 ∧ r.last = r.block)) :
    windowBit r F i = (s.flags.testBit i).toNat := by
  refine le_antisymm (h.upper lo sub (by omega) (by omega)) ?_
  cases e : s.flags.testBit i with
  | false => exact Nat.zero_le _
  | true =>
    obtain ⟨u,a,b,hit⟩ := (h.older lo (i:=i) (by omega) (by omega)).mp e
    unfold windowBit present
    unfold Row.block at *
    rw [if_pos (show ∃ v, _ from ⟨u,a,b,late u (by omega) (by omega) hit⟩)]
    exact le_rfl

theorem Signals.pack (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    (sub : ∀ u, F u → E u) (late : ∀ u ≤ r.last, r.last ≤ u+8 → E u → F u)
    (n recent x : ℕ) (count : recent = s.count) (bound : recent ≤ n)
    (now : x = (s.flags.testBit 3 || s.center != 0).toNat) :
    let a := min n recent
    let b := min a (x + windowBit r F 2 + windowBit r F 1)
    let c := min (a-b) (if r.last%4 = 0 then windowBit r F 0 else 0)
    compatible r s a b c = true := by
  refine compatible_pack r s n recent x (windowBit r F 2) (windowBit r F 1)
    (if r.last%4 = 0 then windowBit r F 0 else 0) count bound now
    (h.permanent lo sub late (.inl rfl)) (h.upper lo sub (by decide) (by omega))
    (fun eq => h.permanent lo sub late (.inr ⟨rfl,eq⟩)) ?_
  split
  · rename_i eq
    simpa only [eq,beq_self_eq_true,Bool.true_and] using h.upper lo sub (i:=0) (by decide) (by omega)
  · exact Nat.zero_le _

#print axioms Signals.pack
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
