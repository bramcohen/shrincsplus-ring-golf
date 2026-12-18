import Alias29ContactsPairTapePoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem composeEq {H : Type} [Fintype H] [DecidableEq H] (ρ : H → Bool → ℕ)
    (u b n D y z : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
    (e : Tape.localMass u b n y z=countPoint ρ) :
    Tape.compose u b D n y z L U =
      let C := 1+countPoint ρ 1 1
      Tape.bottom (Tape.den u b) (fun d => if d<D then
        FastRows.acc (fun e => (countPoint ρ (C^(D+1)) (C^D) / C^(D*d+e) % C)*L d e) (d+1)
        else (countPoint ρ C C / C^d % C)*U d) n := by
  simp only [Tape.compose,e]
  split
  · rename_i p
    let s := Tape.width b n
    let h := Tape.den u b
    change countPoint ρ 1 1 * (1+Tape.lowCol D 0 h n L+Tape.highCol D 0 h n U) < 2^s at p
    have x : countPoint ρ 1 1 * Tape.lowCol D 0 h n L < 2^s :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) p
    have r : countPoint ρ 1 1 * Tape.highCol D 0 h n U < 2^s :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) p
    rw [pointLeft _ _ _ _ _ _ x,pointRight _ _ _ _ _ _ r]
    simp only [Tape.bottom,seriesAcc,packedWeight,simplePoint,pow_one,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro d hd
    split <;> simp [h]
  exact rfl

theorem bundleEq (A : Lookup) (B : Tape.Rates) (u b q D f : ℕ) (v : Window)
    (hv : validState v q) (p : promote v=v) :
    Tape.bundle A u b q D B f v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz) =
    Tape.price A u b q D B f v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz) := by
  have x := keyTag hv.1 (congrArg Window.tx p)
  have m := (massEq u b q v hv p).trans (funext fun E => funext fun L => (supplyPoint v u b q E L).symm)
  simp only [Tape.bundle,Tape.price,x.1]
  rw [composeEq _ _ _ _ _ _ _ _ _ m,m]
#print axioms bundleEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
