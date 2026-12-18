import Uniform2754HighSourceOrbitStones
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n)
    (hi : i<44)

def due (b : Bucket n) :=
  foldWeight (clock s i hi) ((firstFrame k y i).turnBit false) (raw s k y i hn b)

def initial (x : Bucket 3) := ∀ j : Fin 3,
  prep (starts s (firstFrame k y i) k (i+1)) (realSeat j) (x j)

theorem startsHere (b : Bucket n) (x : Bucket 3) (h : 0 < due s k y i hn hi b x) :
    initial s k y i x := by
  unfold due foldWeight at h
  split at h
  next dir =>
    have m : markerTriple s k y i x := by
      by_cases a : raw s k y i hn b x
      · exact threeHere s k y i hn b x a
      by_cases z : raw s k y i hn b (mirror (clock s i hi) x)
      · exact mirrored s k y i hi x (threeHere s k y i hn b _ z)
      simp [Masks.ind,a,z] at h
    intro j
    fin_cases j
    · exact m.1
    · exact m.2.1
    exact spent s (firstFrame k y i) k (i+1) (x 2) m.2.2 dir
  exact False.elim ((lt_irrefl 0) h)

theorem costEq :
    roleQuote k y i n hi (stones s) =
    (n.descFactorial 3:ℚ) * avg (fun b => avg (due s k y i hn hi b)) := by
  have fit : (stones s).length ≤ n := hn
  rw [roleQuote,dif_pos fit,←(roleRule k y i (stones s) hi (Fin.castLEEmb fit)).pass.total,
      drawAverage hn]
  unfold due
  simp_rw [foldAverage]
  rfl
#print axioms startsHere
#print axioms costEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
