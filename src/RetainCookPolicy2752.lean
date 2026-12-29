import RetainCookInduction2752
import Uniform2754ChainRimGuide

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open WarmPolicy2752 (policy code)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rule_eq (q slot r : ℕ) (f : WarmDemand2752.Level) (hp : 0 < f.v)
    (hw : f.policy = policy q slot f.v) (hr : r ≤ 512) :
    PhysicalSum.ChainRim.rule q slot f.v r = policyStep f r := by
  obtain ⟨lt,draw,split⟩ := WarmPolicy2752.action q slot f.v r hr
  simp only [PhysicalSum.ChainRim.rule, if_neg hp.ne', PhysicalSum.ChainRim.opcode,
    policyStep, WarmPath2752.single, WarmPath2752.many, hw, draw, split]
  have cases : code (policy q slot f.v) r = 0 ∨ code (policy q slot f.v) r = 1 ∨
      code (policy q slot f.v) r = 2 := by omega
  rcases cases with h | h | h <;> rw [h] <;> rfl

def fieldsAt (x : WarmRaw2752.Mode) (f : WarmDemand2752.Level) (n : ℕ) : Ticket :=
  let p := if x.fresh = true ∧ n = 0 then 12 else x.pad
  ⟨max f.a (p*f.b),f.b,max f.c (p*f.e),f.e⟩

theorem push_eq (x : WarmRaw2752.Mode) (f : WarmDemand2752.Level) :
    push (fieldsAt x f) = WarmRep2752.Inc x f := by
  funext u n s i
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hs : s = 0 <;> by_cases hi : i = 0 <;>
      simp [push, fieldsAt, WarmRep2752.Inc, WarmRaw2752.push, hs, hi, Nat.add_assoc]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
