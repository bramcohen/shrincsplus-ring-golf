import Uniform2754IncompleteTerminalFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Row Route)
open _root_.Uniform2754.IncompleteLaw (spec32)
variable {B : ℕ} {u s : Finset (Fin n)}

def value (p : ℕ → ℚ≥0 × ℚ≥0) (k : Fin 3) (B : ℕ) (u s : Finset (Fin n))
    (m l : MaskRow s) (z : EndRow s) :=
  ∑ e ∈ inventory B s, turnCharge p u s e * Masks.ind (realizes k B s e m l z)

def averageValue (p : ℕ → ℚ≥0 × ℚ≥0) (k : Fin 3) (B : ℕ) (u s : Finset (Fin n)) :=
  maskMean (fun m => maskMean (fun l => avg (value p k B u s m l)))

theorem cancelSites (A : Row t) (k : Fin 3) (lo : 36 ≤ B) (ht : t+11 ≤ B)
    (sub : u ⊆ s) (ok : Matches spec32 lastCode) :
    projected A.roots k B (t+11) u s =
      averageValue (rates A.roots (t+22-B) u.card 0) k B u s / 2^(11*s.card) := by
  let p := rates A.roots (t+22-B) u.card 0
  rw [projected,averageValue,←pairLaw ok s (invoice _ _ _ _ _ _),
    ←pairLaw ok s (value p k B u s),div_eq_mul_inv,←Paired.avgRight]
  apply congrArg avg
  funext d
  rw [invoice,value,sum_mul]
  apply sum_congr rfl
  intro e he
  rw [siteFactor A.roots lo ht sub he]
  dsimp only [p]
  ring

def Ordered (A : Row t) (k : Fin 3) (n B : ℕ) :=
  ∀ u : Finset (Fin n), u.card ≠ 1 → ∀ s ∈ eligible u,
    let p := rates A.roots (t+22-B) u.card 0
    averageValue p k B u s ≤
      (u.card.factorial : ℚ) * (s.card-u.card).factorial *
        (endAtCut B A.rho p ⟨0,s.card,u.card⟩ : ℚ)

theorem fixedOfOrdered (A : Row t) (k : Fin 3) (branch : B = 36 ∨ B = 40)
    (route : Route.allowed t (.cut B)) (hi : n ≤ 28) (checked : Differences A.roots)
    (ok : Matches spec32 lastCode) (paid : Ordered A k n B) : FixedSets A k n B := by
  apply fixedOfRaw A branch route hi checked.rates
  apply rawOfProjected A k B ok branch
  intro u ne s hs
  rw [cancelSites A k (by omega) route.2.1 (containsMarks hs) ok]
  simp only [directCost,NNRat.cast_mul,NNRat.cast_div,NNRat.cast_natCast,
    NNRat.cast_pow,NNRat.cast_ofNat,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (paid u ne s hs) (by positivity)

#print axioms fixedOfOrdered
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
