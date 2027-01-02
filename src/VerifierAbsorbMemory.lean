import VerifierPairEntry

/-! A round writes three words of the selected slot and its HASH reply.
The digit setup also writes to the HASH workspace. All fixed words
of every template and all selector halfwords survive. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

def Safe (p : Word) := (p.toNat < 4096 ∨ 4192 ≤ p.toNat) ∧
  ∀ j < 10, p ≠ dst j 8 ∧ p ≠ dst j 24 ∧ p ≠ dst j 32

def Keeps (s t : MachineState) := ∀ p, Safe p → t.getMem p = s.getMem p

def pair (l : Fin 4) (ys : Ends) (k : Nat) : FoldRound.Pair :=
  let odd := PairWrite.oddRow l
  let j := PairWrite.used odd k
  (ys j, PairWrite.right ys j (PairWrite.padding odd k))

variable {s t u : MachineState} {p : Word} {l : Fin 4} {i : Fin 9}
  {ys : Ends} {tree k : Nat}

theorem Safe.outside (a : p.toNat < 4096 ∨ 4192 ≤ p.toNat)
    (b : p.toNat < 13824 ∨ 14544 ≤ p.toNat) : Safe p := by
  refine ⟨a,fun j hj => ?_⟩
  simp only [dst,ne_eq,← BitVec.toNat_inj]
  simp (disch := omega) only [bv_ofNat_toNat_of_lt]
  omega

theorem Safe.fixed (hk : k < 10) {d : Nat} (hd : d ∈ PairWrite.fixed) : Safe (dst k d) := by
  simp [PairWrite.fixed] at hd
  unfold Safe dst
  constructor
  · rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  intro j hj
  simp only [ne_eq,← BitVec.toNat_inj]
  simp (disch := omega) only [bv_ofNat_toNat_of_lt]
  omega

theorem Keeps.trans (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  fun p hp => (b p hp).trans (a p hp)

theorem Keeps.selectors (a : Keeps s t) (h : Selectors s) : Selectors t := by
  apply h.keep
  intro q lo _ _
  exact a q (.outside (by omega) (by omega))

theorem Keeps.prefix (a : Keeps s t) (h : Prefix s tree ys l i) : Prefix t tree ys l i := by
  intro j hj d hd
  exact (a _ (.fixed (hj.trans_le (PairWrite.active l i).1) hd)).trans (h j hj d hd)

theorem schedule (l : Fin 4) (i : Fin 9) (n : Nat) :
    (layer l.val).schedule i n < PairWrite.slots l i := by
  have pos : 0 < (layer l.val).pairs := by
    rcases PairWrite.shape l with ⟨_,p,_⟩|⟨_,p,_⟩ <;> omega
  have later : 0 < Row.delay i.val → 2 ≤ Row.delay i.val := by
    unfold Row.delay; split_ifs <;> omega
  unfold Row.schedule PairWrite.slots
  dsimp only
  split
  · split <;> omega
  · exact (Nat.mod_lt _ pos).trans_le (Nat.le_add_right _ _)

theorem template (h : Prefix s tree ys l i) (n : Nat) :
    let j := (layer l.val).schedule i n
    FoldRound.Template s j tree (pair l ys j) := by
  have fixed := h _ (schedule l i n)
  exact ⟨fixed 0 (by decide),fixed 16 (by decide),fixed 40 (by decide),
    fixed 48 (by decide),fixed 56 (by decide),fixed 64 (by decide)⟩

end Alias29.U2752.Verifier.Absorb
