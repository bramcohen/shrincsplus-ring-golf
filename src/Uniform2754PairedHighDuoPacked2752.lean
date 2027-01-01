import Uniform2754PairedHighStage
import Uniform2754PairedHighBindPacked2752
namespace Alias29.PairLite.Tape.Duo
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 42000
def cover (B : Rates) : Rates := fun w f k x y z =>
  if f=0 then max (B w 0 k x y z) (B w 1 k x y z) else B w f k x y z
def pick (f : ℕ) := if f=0 then 1 else f

theorem above (C : Rates) (w : Bool) (f k x y z : ℕ) :
    C w (pick f) k x y z ≤ cover C w f k x y z := by
  unfold pick cover
  split
  · exact le_max_right _ _
  exact le_rfl

theorem keep (C : Rates) (w : Bool) (f k x y z : ℕ) :
    C w f k x y z ≤ cover C w f k x y z := by
  unfold cover
  split
  · subst f; exact le_max_left _ _
  exact le_rfl

theorem gainEq (B : Rates) (w : Bool) (f a x y : ℕ) :
    gain (cover B) w f a x y = gain B w (pick f) a x y := by
  funext o t s
  by_cases p : f = 0
  · subst f
    cases o <;> by_cases ht : t = 2 <;> simp [gain,guarded,pick,cover,ht] <;> split_ifs <;> simp [max_assoc]
  · cases o <;> simp [gain,guarded,pick,cover,p] <;> split_ifs <;> simp [max_assoc]

theorem chargeEq (u b : ℕ) (B : Rates) (w v : Bool) (f k x y d : ℕ) :
    charge registered u b (cover B) w v f k x y d =
    charge registered u b B w v (pick f) k x y d := by
  funext e
  have t : decide (f=2) = decide (pick f=2) := by by_cases h : f=0 <;> simp [h,pick]
  rw [charge,charge,t,gainEq]

theorem joinedSame (u b q D : ℕ) (B : Rates) (f k x y z : ℕ) :
    joined registered u b q D (cover B) f k x y z =
    joined registered u b q D B (pick f) k x y z := by
  rw [joinedEq registered registered_ok,joinedEq registered registered_ok]
  have h : tailCost registered u b (cover B) f k = tailCost registered u b B (pick f) k := by
    funext d
    rw [tailCost,tailCost,chargeEq]
  simp only [bundle,h,chargeEq]

theorem wideSame (u b q : ℕ) (B : Rates) (f k : ℕ) :
    P2.fastBroad u b q (cover B) f k = P2.fastBroad u b q B (pick f) k := by
  rw [P2.fastBroadEq,P2.fastBroadEq]
  simp only [broad,chargeEq]

theorem pickBounds (f : ℕ) (h : f<3) : 1 ≤ pick f ∧ pick f<3 := by
  unfold pick; split <;> omega

structure Two (u b q D : ℕ) (B C : Rates) : Prop where
  interior : ∀ f k x y z, 1 ≤ f → f < 3 → k < 6 → x < 9 →
      y < (if b ≤ 1 then 1 else 9) → z < (if b ≤ 2 then 1 else 9) →
      joined registered u b q D B f k x y z ≤ C false f k x y z
  wide : ∀ f k, 1 ≤ f → f < 3 → k ≤ q → P2.fastBroad u b q B f k ≤ C true f k 0 0 0

variable {u b q D : ℕ} {B C : Rates}
theorem full (h : Two u b q D B C) : StageBound u b q D (cover B) (cover C) := by
  constructor
  · intro f k x y z hf hk hx hy hz
    obtain ⟨l,r⟩ := pickBounds f hf
    rw [joinedSame]
    exact (h.interior _ k x y z l r hk hx hy hz).trans (above C false f k x y z)
  intro f k hf hk
  obtain ⟨l,r⟩ := pickBounds f hf
  rw [wideSame]
  exact (h.wide _ k l r hk).trans (above C true f k 0 0 0)

theorem prior (h : StageBound u b q D B C) : StageBound u b q D (cover B) (cover C) :=
  full ⟨fun f k x y z _ => h.interior f k x y z,fun f k _ => h.broad f k⟩

theorem last (h : StageBound u b q D B C) : StageBound u b q D B (cover C) := by
  constructor
  · intro f k x y z hf hk hx hy hz
    exact (h.interior f k x y z hf hk hx hy hz).trans (keep ..)
  intro f k hf hk
  exact (h.broad f k hf hk).trans (keep ..)
#print axioms above
#print axioms keep
#print axioms gainEq
#print axioms chargeEq
#print axioms joinedSame
#print axioms wideSame
#print axioms pickBounds
#print axioms full
#print axioms prior
#print axioms last
end Alias29.PairLite.Tape.Duo

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
open Contacts Paired Paired.RapidRank _root_.Alias29.PairLite
theorem entryDuo {k : Fin 3} {q : ℕ} {X : Tape.Rates} (p : FirstRow k q X) :
    FirstRow k q (Tape.Duo.cover X) := by
  intro n hn f hf
  rw [Tape.Duo.chargeEq]
  exact p n hn _ (by unfold Tape.Duo.pick; split <;> omega)
#print axioms entryDuo
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
