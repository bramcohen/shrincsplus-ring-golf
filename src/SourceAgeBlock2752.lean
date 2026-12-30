import SourceAgeRows2752
import RetainPackedWalk2752

/-! SourceOldAge2752.md. -/
namespace RetainPacked2752.AgeRows
set_option autoImplicit false
set_option maxHeartbeats 1000000
def oldPart (z t B v E : Nat) :=
  palette (eraseThree t) z fun c =>
    let r := if t = 3 ∧ c = 2 then 1 else c
    B + (r-1)*v*E

def secondPart (w : State) (u b E H : Nat) :=
  let a := den u b / 4096
  palette (eraseThree w.ty) w.y fun c =>
    1 + enter 2 0 (trim w 2 c) * a * E + enter 2 2 (trim w 2 c) * a * H

private theorem age_linear (a E H c : Nat) (hc : 0 < c) :
    1 + enter 3 0 c * a * E + enter 3 2 c * a * H =
      (1+2*a*(E+H)) + (c-1)*(2*a)*E := by
  change 1 + 2*c*a*E + 2*a*H = _
  have eq : 2*c*a*E = 2*a*E + (c-1)*(2*a)*E := by
    conv => lhs; rw [← Nat.sub_add_cancel hc, Nat.mul_add, Nat.add_mul, Nat.add_mul,
      Nat.mul_one]
    ac_rfl
  rw [eq, Nat.mul_add]
  ac_rfl

theorem old_block (w : State) (z t u b q E H : Nat) :
    blockMass { w with z := z, tz := t } u b q E H =
      secondPart w u b E H *
      oldPart z t (1+2*(den u b/4096)*(E+H)) (2*(den u b/4096)) E *
      (1+num u b*(E+H))^(q-w.k-w.x-w.y-z) := by
  have eq (c : Nat) (hc : 0 < c) :
      0 < (if t = 3 ∧ c = 2 then 1 else c) := by split <;> omega
  simp only [blockMass,secondPart,oldPart,palette,trim,Nat.one_pow,Nat.one_mul,
    show (2 = 3) = False by decide, show (3 = 2) = False by decide,
    true_and,false_and,or_false,false_or, age_linear _ _ _ _ (eq 1 (by decide)),
    and_true, age_linear _ _ _ _ (show 0 < (if t=3 then 1 else 2) by split <;> decide), age_linear _ _ _ _ (eq 4 (by decide))]
  rw [Nat.mul_add (num u b), Nat.add_assoc 1 (num u b*E)]

def combine (w : Mass) (z : Nat) (f : Nat → Nat) :=
  if z=0 then f 0*w.zero else f 0*w.zero + f 1*w.one + f 2*w.two + f 3*w.three

theorem combine_part (B v E : Nat) (w : Mass) (z : Nat) :
    combine w z (fun t => oldPart z t B v E) = explicitAge B v E w z := by
  match z with
  | 0 => simp [combine,oldPart,palette,eraseThree,explicitAge]
  | 1 => simp [combine,oldPart,palette,eraseThree,explicitAge]
  | j+2 =>
    have h1 : min 1 (j+2) = 1 := by omega
    have h2 : min 2 (j+2) = 2 := by omega
    simp [combine,oldPart,palette,eraseThree,explicitAge,h1,h2,Nat.pow_succ,Nat.mul_assoc]
    <;> ac_rfl

def blockTags (w : State) (u b q E H : Nat) (weights : Nat → Mass) (z : Nat) :=
  combine (weights z) z fun t => blockMass {w with z := z, tz := t} u b q E H

theorem blockTags_eq (w : State) (u b q E H : Nat) (weights : Nat → Mass) (z : Nat) :
    blockTags w u b q E H weights z =
      secondPart w u b E H * (1+num u b*(E+H))^(q-w.k-w.x-w.y-z) *
      explicitAge (1+2*(den u b/4096)*(E+H)) (2*(den u b/4096)) E (weights z) z := by
  simp only [blockTags, old_block, ← combine_part, combine]
  split <;> simp only [Nat.mul_add] <;> ac_rfl

#print axioms oldPart
#print axioms secondPart
#print axioms age_linear
#print axioms old_block
#print axioms combine
#print axioms combine_part
#print axioms blockTags
#print axioms blockTags_eq
end RetainPacked2752.AgeRows
