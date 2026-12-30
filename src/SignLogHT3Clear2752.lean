import LegacyImages2752
import SignLogTreeClear
import EvaluatedExecuteSplit
import LeafMarkPlain

/-! See docs/reduction/SignLogHT3Clear2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def Inside (s : MachineState) : Prop :=
  0x5808 ≤ s.pc.toNat ∧ s.pc.toNat < 0x621c

variable {s t : MachineState} {h : Hash} {k c b : Nat}

theorem data_eq : image.data = (legacy2752.image .sign).data := rfl

theorem base_eq : dataBase image = dataBase (legacy2752.image .sign) :=
  SignerLog.base_eq.trans Signer.base_eq.symm

theorem clear_index {i : Nat} (lo : 4610 ≤ i) (hi : i < 5255) :
    i < 7964 ∧ i ∉ changed := by
  let pc := BitVec.ofNat 64 (4096 + 4*i)
  have num : pc.toNat = 4096 + 4*i := by
    unfold pc
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ok : Clear pc := clear_tree (by omega) (by omega)
  have ix : idx pc = i := by unfold idx; omega
  unfold Clear at ok
  rwa [ix] at ok

theorem fetch_eq (a : Inside s) : fetch image s = fetch Signer.image s :=
  SignerLog.fetch_eq s fun _ => clear_tree a.1 (Nat.lt_trans a.2 (by decide))

theorem codeAt {pc : Word} {code : List (BitVec 32)} (h : CodeAt Signer.image pc code)
    (lo : 0x5808 ≤ pc.toNat) (hi : pc.toNat + 4*code.length ≤ 0x621c) :
    CodeAt image pc code := by
  apply SignerLog.codeAt h
  intro j hj
  unfold idx
  exact clear_index (by omega) (by omega)

theorem steps {P : MachineState → Prop} (start : P s)
    (keep : ∀ u v i, P u → fetch Signer.image u = some i → ordinaryStep u i = some v → P v)
    (here : ∀ u, P u → Inside u) (run : Steps Signer.image s k c t) :
    Steps image s k c t :=
  SignerLog.steps P keep (fun u a => fetch_eq (here u a)) start run

theorem one (a : Inside s) : Riscv.execute image 1 s = Riscv.execute Signer.image 1 s := by
  simp only [Riscv.execute,fetch_eq a]

def Within (h : Hash) (s : MachineState) (k : Nat) : Prop :=
  ∀ n < k, Inside (evalWithAnswerFn h (Riscv.execute Signer.image n s)).state

theorem prefix_eq (stay : Within h s k) :
    evalWithAnswerFn h (Riscv.execute image k s) =
      evalWithAnswerFn h (Riscv.execute Signer.image k s) := by
  induction k with
  | zero => rw [evaluated_execute_zero,evaluated_execute_zero]
  | succ n ih =>
    have prev := ih fun j hj => stay j (by omega)
    have same := one (stay n (by omega))
    rw [evaluated_execute_split image h n s 1,evaluated_execute_split Signer.image h n s 1,prev]
    simp only [resume,same]

theorem runs (stay : Within h s k) (run : LeafMark.Runs .sign h s t k c b) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge c b := by
  have cut := run 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have old : evalWithAnswerFn h (Riscv.execute Signer.image k s) =
      { exit := .unfinished, state := t, cycles := c, compressions := b } := cut
  rw [Nat.add_comm fuel k,evaluated_execute_split image h k s fuel,prefix_eq stay,old]
  rfl

end Alias29.U2752.SignerLog.HT3Clear
