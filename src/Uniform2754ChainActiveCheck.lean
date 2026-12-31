import Uniform2754ChainActiveInteger
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
def Checked (size n : ℕ) (I : Integral) (M : Matrix) :=
 ∀ a c, a+c ≤ size →
   (∑ j ∈ range 12, I ∅ a c j) = ((M a c 0 + ∑ j ∈ range 12, M a c (j+1):ℕ):ℤ) ∧
   ∀ j < 12, signed size n I a c j = (M a c (j+1):ℤ)
theorem unique {size n : ℕ} {I : Integral} {M N : Matrix}
  (l : Checked size n I M) (r : Checked size n I N) (a c : ℕ) (ac : a+c ≤ size) :
  ∀ j < 13, M a c j = N a c j := by
 have z (j : ℕ) (hj : j<12) : M a c (j+1) = N a c (j+1) :=
  Int.ofNat_inj.mp (((l a c ac).2 j hj).symm.trans ((r a c ac).2 j hj))
 intro j hj
 cases j with
 | succ j => exact z j (by omega)
 | zero =>
   have e := Int.ofNat_inj.mp ((l a c ac).1.symm.trans (r a c ac).1)
   have h := sum_congr (rfl : range 12 = range 12) (fun j hj => z j (mem_range.mp hj))
   exact Nat.add_right_cancel (by rw [h] at e;exact e)
theorem contractEq {size n : ℕ} {I : Integral} {M N : Matrix}
  (l : Checked size n I M) (r : Checked size n I N) (V : ℕ → ℕ → ℕ → ℚ) :
  contract size M V = contract size N V := by
 apply sum_congr rfl
 intro a ha
 apply sum_congr rfl
 intro c hc
 apply sum_congr rfl
 intro j hj
 rw [mem_range] at ha hc hj
 rw [unique l r a c (by omega) j hj]
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}
theorem physical (u b : ℕ) (s : H → Kind) (P : Finset H)
  (sw sh : Bool) (d : Fin 4) {n m : ℕ} (hn : centers s P = n) (hm : P.card=n+m) :
  Checked (n+m) n (grid u b s P sw sh d) (matrix u b s P sw sh d) := by
 rw [←hm]
 exact fun a c _ => ⟨totalEq ..,fun j _ => signedEq u b s P sw sh d hn hm a c j⟩
theorem replay (t l : ℕ) (sw : Bool) (d : Fin 4) {n : ℕ}
  (hn : centers s P = n) (hm : P.card=n+(t+l)) {M : Matrix}
  (ok : Checked (n+(t+l)) n (grid u b s P sw (spikeH l) d) M)
  (G : CountTable) (i : ℕ) :
  activeRow u b s P t l sw d G i = bill b n t l (population s) G i M := by
 rw [activeBill u b s P t l sw d G i n hn hm]
 unfold bill
 rw [contractEq (physical u b s P sw (spikeH l) d hn hm) ok]
#print axioms replay
end
end Uniform2754.ChainActive
