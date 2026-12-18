import Uniform2754ChainActiveFold
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

theorem hotBill {n t : ℕ} {x : ↥P} (hx : Unique (fun j : ↥P => s j.val) x .fresh)
    (hn : centers s P = n) (hm : P.card=n+(t+1)) (d : Fin 4) (G : CountTable) (i : ℕ)
    {M : ℕ → Matrix} (ok : Endpoints (n:=n) (t:=t) u b s P x M) :
    4 * activeRow u b s P t 1 false d G i =
      combine d (bill b n t 1 (population s) G i (M 1))
        (bill b n t 1 (population s) G i (M 2)) (bill b n t 1 (population s) G i (M 5))
        (bill b n t 1 (population s) G i (M 6)) := by
  have q := linResponse b n t 1 (population s) (roleGrid u b s P x) d
    (linBasis d u b (fun j : ↥P => s j.val) x) G i
  simp only [Lin] at q
  have eq : roleGrid u b s P x (spike d) = grid u b s P false (spikeH 1) d := (hot hx d).symm
  rw [eq,responseEq _ _ _ _ _ _ _ (physical u b s P false (spikeH 1) d hn hm),
    ←activeBill u b s P t 1 false d G i n hn hm,
    responseEq _ _ _ _ _ _ _ (ok 1 (by decide)),responseEq _ _ _ _ _ _ _ (ok 2 (by decide)),
    responseEq _ _ _ _ _ _ _ (ok 5 (by decide)),responseEq _ _ _ _ _ _ _ (ok 6 (by decide))] at q
  exact q

theorem warmBill {n : ℕ} {x : ↥P} (hx : Unique (fun j : ↥P => s j.val) x .older)
    (hn : centers s P = n) (hm : P.card=n+1) (d : Fin 4) (G : CountTable) (i : ℕ)
    {M : Matrix} (ok : Checked (n+1) n (roleGrid u b s P x (role 1)) M) :
    activeRow u b s P 1 0 true d G i = bill b n 1 0 (population s) G i M := by
  apply replay 1 0 true d hn hm
  have e : grid u b s P true (spikeH 0) d = roleGrid u b s P x (role 1) := warm hx d
  rw [e]
  exact ok

theorem plainBill {n t l : ℕ} (ne : l ≠ 1)
    (hn : centers s P = n) (hm : P.card=n+(t+l)) (d : Fin 4) (G : CountTable) (i : ℕ)
    {M : Matrix} (ok : Checked (n+(t+l)) n (grid u b s P false false 0) M) :
    activeRow u b s P t l false d G i = bill b n t l (population s) G i M := by
  apply replay t l false d hn hm
  simp only [grid,spikeH,decide_eq_false ne,plain d]
  exact ok

#print axioms hotBill
#print axioms warmBill
#print axioms plainBill
end
end Uniform2754.ChainActive
