import SourceFreshBasis2752
import RetainYoungProof2752
import RetainPlan2752

/-! SourceUniformStart2752.md. -/
namespace RetainPacked2752.Fresh
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AgeWords
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
  (encodeSample)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep
  (store_eq)

def finish (q bits unit y ty A : Nat) :=
  let m := min y ty
  A * slot q bits 0 unit 1 ^ (y-m) * slot q bits 0 (2*unit) 1 ^ m

def freshWord (u b q : Nat) (W : State → Nat) (w : State) :=
  let unit := 2*(den u b/4096)
  let X := fun z t => W {w with z := z, tz := t} % 2^192
  finish q (slots q w) unit w.y w.ty
    (directAge q (slots q w) unit (num u b) X (q-w.k-w.x-w.y))

theorem freshWord_eq (u b q : Nat) (W : State → Nat) (w : State) :
    freshWord u b q W w = youngWord u b q W w := by
  have h (z : Nat) (hz : z ≤ q-w.k-w.x-w.y) (t : Nat) (ht : t ≤ 1) :
      W {w with z := z, tz := t} % 2^192 = sample (oldStore q W w) z t := by
    rw [oldStore,store_eq,encodeSample _ _ _ _ _ (by omega) ht,Nat.zero_add]
  unfold freshWord youngWord
  dsimp only
  rw [directAge_eq _ _ _ _ _ _ _ h]
  rfl

def shared (u b q d y ty : Nat) :=
  let bits := 198+14*(d+y)
  let unit := 2*(den u b/4096)
  finish q bits unit y ty (basis q bits unit (num u b) d)

theorem uniform_eq (u b q : Nat) (W : State → Nat) (w : State) (C : Nat)
    (hc : ∀ z t, W {w with z := z, tz := t} = C) :
    freshWord u b q W w =
      C % 2^192 * shared u b q (q-w.k-w.x-w.y) w.y w.ty := by
  simp only [freshWord,hc,basis_eq,shared,finish,slots,Nat.mul_assoc]

def startWord (s : Config) (b : Nat) (w : State) :=
  if 2 ≤ b ∧ 9 < w.k+w.x then
    s.old (b-1) w.k % 2^192 * shared s.u b s.q (s.q-w.k-w.x-w.y) w.y w.ty
  else freshWord s.u b s.q (mass s (b-1)) w

theorem startWord_eq (s : Config) (b : Nat) (w : State) :
    startWord s b w = youngWord s.u b s.q (mass s (b-1)) w := by
  rw [← freshWord_eq, startWord]
  split
  next h =>
    apply Eq.symm
    apply uniform_eq
    intro z t
    have e : b-1 = (b-2)+1 := by omega
    simp only [mass,e,WarmCore.Intake.Light.Setup.state,WarmCore.Intake.Light.clip,
      if_pos h.2,Nat.zero_add]
  next => rfl

#print axioms finish
#print axioms freshWord
#print axioms freshWord_eq
#print axioms shared
#print axioms uniform_eq
#print axioms startWord
#print axioms startWord_eq
end RetainPacked2752.Fresh
