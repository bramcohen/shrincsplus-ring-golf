import HT3Coeff2752
import HT3DiscloseRecords
import SignOwnerFields
import SignPathDispatch
import LeafRetainedReveal
import SignLogCapRestore2752
import LowerLeafRanges
import LowerLeafStore
import SignOwnerSources
import SignHistoryAttached
import SignHT3Strip
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {sk : SecretKey} {h : Hash}

def TopBank (s : MachineState) : Prop :=
  ∀ k, k < 389340 → (OwnerCodec.bytes (Alias29.U2752.Retained.read s k)).toNat < 2^121 * 131

theorem TopBank.move (b : TopBank s) (kept : Alias29.U2752.Retained.Kept s t) : TopBank t := by
  intro k hk
  rw [kept k hk]
  exact b k hk

theorem TopBank.marks (b : TopBank s) (leaf : (s.getMem 0x1100).toNat < 412)
    (j : ℕ) (hj : j < Attached.count .ht2) :
    (OwnerCodec.bytes (Attached.markValue .ht2 s j)).toNat < 2^121 * 131 := by
  exact b (Reveal.Top.mark (s.getMem 0x1100).toNat j s)
    (Reveal.Top.mark_bounds (s := s) leaf hj).2.2

theorem topSlot {k : ℕ} (hk : k < 389340) :
    ∃ f j d, f < 412 ∧ j < 22 ∧ d < Top.width j ∧ LeafMark.index f j d = k := by
  by_cases short : k % 945 < 42
  · refine ⟨k/945,0,k%945,by omega,by decide,short,?_⟩
    unfold LeafMark.index
    omega
  · refine ⟨k/945,1+(k%945-42)/43,(k%945-42)%43,by omega,by omega,?_,?_⟩
    · rw [Top.width,if_neg (by omega)]
      omega
    · unfold LeafMark.index
      omega

theorem topBankOfBuilt (a : HT3Coeff.Built h sk s t) : TopBank t := by
  intro k hk
  obtain ⟨f,j,d,hf,hj,hd,rfl⟩ := topSlot hk
  have stored := (a.outputs f hf).bank j hj d hd
  rw [HT3Disclose.stored_iff.mp stored]
  rw [show ∀ x, (OwnerCodec.bytes (HT3Disclose.record x)).toNat = x.toNat from HT3Disclose.joined]
  obtain ⟨len,shape⟩ := Top.leaves_shape h sk
  have lt : f < (evalWithAnswerFn h (Top.leaves sk)).length := by rw [len]; exact hf
  rw [List.getD_eq_getElem _ _ lt]
  obtain ⟨size,small⟩ := (shape _ (List.getElem_mem lt)).2 j hj
  rw [← size] at hd
  rw [List.getD_eq_getElem _ _ hd,Nat.mul_comm (2^121) 131]
  exact small _ (List.getElem_mem hd)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Images
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def ScanB (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (s : MachineState) : Prop :=
  LogCap.ScanAt entry tree h mark fs i j s ∧ TopBank s

def LowerBank (l : Layer) (s : MachineState) : Prop :=
  ∀ j, j < LowerLeaf.chains l → ∀ k, k < LowerLeaf.width l →
    (OwnerCodec.bytes (Reveal.lowerValue s
      (LowerLeaf.markAddr l (LowerLeaf.slot l j k)))).toNat < 2^121 * 131

def nextBank := LowerBank

def incomingBank : Layer → MachineState → Prop
  | .ht2 => TopBank
  | .ht1 => LowerBank .ht2
  | .ht0 => LowerBank .ht1

def BankFrame (s t : MachineState) : Prop :=
  ∀ a : Word, 0x800000 ≤ a.toNat → a.toNat < 0xff6000 → t.getMem a = s.getMem a

variable {s t u entry tree : MachineState} {l : Layer} {p : Place} {a : BitVec 256}
  {i j : ℕ} {h : Hash} {mark : Mark} {fs : History Place}

theorem BankFrame.trans (x : BankFrame s t) (y : BankFrame t u) : BankFrame s u :=
  fun q lo hi => (y q lo hi).trans (x q lo hi)

theorem BankFrame.top (f : BankFrame s t) (b : TopBank s) : TopBank t := by
  apply b.move
  apply Alias29.U2752.Retained.Kept.of_frame
  intro q hq
  unfold Alias29.U2752.Retained.Bank at hq
  exact f q (by omega) (by omega)

theorem BankFrame.buffer (f : BankFrame s t) (l : Layer) : LowerLeaf.All.Buffer l s t := by
  intro q lo hi
  have r := LowerLeaf.buf_range l
  change LowerLeaf.buf l ≤ q.toNat at lo
  change q.toNat < LowerLeaf.buf l + 24*1134 at hi
  exact f q (by omega) (by omega)

theorem LowerBank.move (b : LowerBank l s) (f : LowerLeaf.All.Buffer l s t) : LowerBank l t := by
  intro d hd k hk
  have lt := LowerLeaf.slot_lt hd (k := k) (by unfold LowerLeaf.rounds; omega)
  have eq (p : Word) (hp : p.toNat ≤ 16) :
      t.getMem (LowerLeaf.markAddr l (LowerLeaf.slot l d k) + p) =
      s.getMem (LowerLeaf.markAddr l (LowerLeaf.slot l d k) + p) := by
    apply f
    all_goals
      rw [LowerLeaf.mark_nat l lt p hp]
      rw [show LowerLeaf.bufferBase l = LowerLeaf.buf l from rfl]
      omega
  have zero := eq 0 (by decide)
  rw [add_zero] at zero
  unfold Reveal.lowerValue
  rw [zero,eq 8 (by decide),eq 16 (by decide)]
  exact b d hd k hk

theorem BankFrame.lower (f : BankFrame s t) (b : LowerBank l s) : LowerBank l t :=
  b.move (f.buffer l)

theorem BankFrame.incoming (f : BankFrame s t) (b : incomingBank l s) : incomingBank l t := by
  cases l with
  | ht2 => exact f.top b
  | ht0 => exact f.lower (l := .ht1) b
  | ht1 => exact f.lower (l := .ht2) b

theorem incomingBank.marks (b : incomingBank l s) (leaf : l = .ht2 → (s.getMem 0x1100).toNat < 412)
    (d : ℕ) (hd : d < Attached.count l) :
    (OwnerCodec.bytes (Attached.markValue l s d)).toNat < 2^121 * 131 := by
  cases l with
  | ht2 => exact TopBank.marks b (leaf rfl) d hd
  | ht1 =>
    change LowerBank .ht2 s at b
    exact b d hd (54 - 1 - (Reveal.digit s d).toNat) (by change _ < 54; omega)
  | ht0 =>
    change LowerBank .ht1 s at b
    exact b d hd (43 - 1 - (Reveal.digit s d).toNat) (by change _ < 43; omega)

theorem LowerBank.choices (b : LowerBank .ht0 s) (d : Fin 21) (k : Fin 54) :
    (OwnerCodec.bytes (Reveal.lowerValue s (OwnerFinish.bank d k))).toNat < 2^121 * 131 :=
  b d.val d.isLt k.val k.isLt

theorem BankFrame.of_path (f : HT3.PathFrame s t) : BankFrame s t := by
  intro q lo _
  apply f q (by omega)
  intro n hn
  have small : (HT3.dst (n+1)).toNat ≤ 0x710e0 := by
    rw [HT3.dst,HT3.word,BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans (Nat.sub_le _ _)
  constructor
  · rintro rfl
    omega
  · rintro rfl
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl] at lo
    have bound := lo.trans (Nat.mod_le _ _)
    omega

theorem bankOutside {q : Word} (lo : 0x800000 ≤ q.toNat) : Outside q := by
  refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd lo (by decide)

theorem BankFrame.paying (pay : Paying s t i a p) : BankFrame s t :=
  fun q lo _ => pay.outside q (bankOutside lo)

theorem BankFrame.attached (d : AttachedEntry entry h s t i j a p) : BankFrame s t := by
  intro q lo _
  have unwritten : Stores.Unwritten q := by
    refine ⟨by unfold Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd lo (by decide)
  exact (d.memory q unwritten).trans ((reply_frame s a).mem q (bankOutside lo))

theorem ScanB.launch (b : ScanB entry tree h mark fs i j s)
    {n k : ℕ} (d : AttachedEntry entry h s t n k a p) (path : HT3.PathFrame t u) :
    TopBank u :=
  ((BankFrame.attached d).trans (.of_path path)).top b.2

theorem ScanB.reenter (b : TopBank s)
    (d : LogCap.ScanAt entry tree h mark fs i j (LogCap.reenter s)) :
    ScanB entry tree h mark fs i j (LogCap.reenter s) := by
  have f : BankFrame s (LogCap.reenter s) :=
    fun q lo _ => LogCap.reenter_mem s q (.inr (by omega))
  exact ⟨d,f.top b⟩
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
