import Uniform2754HighSourceOrderedEventOrdWordResult

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000


def both (f : Bool → ℕ) := max (f false) (f true)

theorem le_both (f : Bool → ℕ) (c : Bool) : f c ≤ both f := by
  cases c
  · exact le_max_left _ _
  · exact le_max_right _ _

def earlyK (u : Data) : ℕ → ℕ → ℕ → ℕ
  | 0,t,i => both fun c => both fun d => u.K t c d i
  | n+1,t,i => both fun c =>
    let branch := fun j =>
      let y := child c i j
      earlyK u n (t+1) y
    (branch 0 * branch 1 + D^4 - 1) / D^4

def safe : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,i =>
    let ok := fun c j =>
      let y := child c i j
      y != root c && !(side c y) && safe n y
    ok false 0 && ok false 1 && ok true 0 && ok true 1

theorem safe_roots (s : Fin 45) (b : Bool) :
    safe (7-(s.val+1)) (root b) = true := by
  revert s b
  decide +kernel

def rootCheck (large : Bool) (s : ℕ) (b : Bool) :=
  earlyK (data large) (7-(s+1)) (s+1) (root b) * 2000 ≤ 2001*D^4

theorem checked (large b : Bool) : ∀ s : Fin 45, rootCheck large s.val b := by
  cases large <;> cases b <;> unfold rootCheck <;> decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
