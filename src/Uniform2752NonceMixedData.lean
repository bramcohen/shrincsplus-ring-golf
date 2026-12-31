import Uniform2752NonceMixedSeek
import SignLogA5QuarterInputs2752
import InputWritesMemFrame

/-! Separate banks at the mixed search. See NonceMixedSeek2752 and ReaderPhysicalAcross2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner (Height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure MixedData (h : Height) (a b s t : MachineState) : Prop where
  left : SameLabels h.value.toNat a s
  right : SameLabels h.value.toNat b t
  high : Stores.Menu.High s t
  degrees : Stores.Menu.Degrees t

variable {h : Height} {a b s t u v : MachineState}

theorem MixedData.move (f : MixedData h a b s t) (l : KeptCopy s u) (r : KeptCopy t v) :
    MixedData h a b u v := by
  have idc (x : MachineState) : KeptCopy x x := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have lim : h.value.toNat ≤ 6 := by cases h <;> decide
  refine ⟨f.left.move lim (idc a) l,f.right.move lim (idc b) r,?_,
    f.degrees.keep (r.inputs 5120 (by decide))⟩
  intro q hq
  exact (r.inputs q (by omega)).trans ((f.high q hq).trans (l.inputs q (by omega)).symm)

private theorem imageWord (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (q : Word) (hq : 0xff6000 ≤ q.toNat) :
    (initialState legacy2752 .sign input).getMem q =
      (initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase (legacy2752.image .sign)))
        (legacy2752.image .sign).data).getMem q := by
  have hk : legacy2752.layout.secretKey = 0 := rfl
  have hm : legacy2752.layout.message = 48 := rfl
  have hl : ∀ {n : Nat} (x : Bytes n), (ShrincsGolf.bytes x).length = n := by
    intro n x; simp [ShrincsGolf.bytes]
  obtain ⟨sk,m⟩ := input
  unfold initialState
  simp only [MachineState.getMem_setReg]
  rw (config := { transparency := .default }) [getMem_foldl_writes _ _ q]
  all_goals
    intro p hp
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [hl,hk,hm] <;> omega

theorem mixedData {x : Paid} {d w b₀ : MachineState} {y : ℕ}
    (f : Front x d w y u s a b₀) (r : LocalSeek x.p y b)
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b) :
    MixedData (height x.p) a b a b := by
  refine ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_,r.start.choose_spec.ready.parameters.digits⟩
  intro q hq
  have left : a.getMem q = x.entry.getMem q :=
    (f.pair.first.ready.retry q (.inr hq)).trans
      ((f.ring.keep q (.inl (.inr hq))).trans (x.scan.carry.high q hq))
  have init : x.entry = initialState legacy2752 .sign (x.sk,x.m) := legacy_initial _
  rw [high q hq,left,init,imageWord input q hq,imageWord (x.sk,x.m) q hq]

open Signer.MenuMiss (row)
open Signer.MenuChain (load)

theorem MixedData.loads {p : Uniform2752.Digest.Place} {y o i j : ℕ}
    (f : MixedData (height p) a b s t) (r : LocalSeek p y b)
    (ho : o < (height p).count) (hi : i < 2) (hj : j < 2) :
    load s (row o i j) = load a (row o i j) ∧
    load s (row o i j + 32) = load a (row o i j + 32) ∧
    load t (row o i j) = Signer.MenuChain.zero ∧ load t (row o i j + 32) = Signer.MenuChain.zero := by
  have atIndex {s t : MachineState} (labels : SameLabels (height p).value.toNat s t)
      (m : ℕ) (hm : m < 8*(height p).count) :
      load t (Row2.dst .labels m) = load s (Row2.dst .labels m) := by
    have eq := labels m hm
    have z := eq 0 (.inl rfl)
    rw [BitVec.add_zero] at z
    unfold load
    rw [show t.getMem (Row2.dst .labels m) = s.getMem (Row2.dst .labels m) from z,
      show t.getMem (Row2.dst .labels m+8) = s.getMem (Row2.dst .labels m+8)
        from eq 8 (.inr (.inl rfl)),
      show t.getMem (Row2.dst .labels m+16) = s.getMem (Row2.dst .labels m+16)
        from eq 16 (.inr (.inr rfl))]
  let m := 2*(4*o+2*i+j)
  have left : row o i j = Row2.dst .labels m := by
    unfold row Signer.MenuMiss.w Row2.dst Row2.word
    congr 1
    unfold m
    omega
  have right : row o i j + 32 = Row2.dst .labels (m+1) := by
    change Signer.MenuMiss.w _ + Signer.MenuMiss.w 32 = _
    rw [Signer.MenuMiss.add,Row2.dst]
    unfold Signer.MenuMiss.w Row2.word
    congr 1
    unfold m
    omega
  rw [right,left]
  have lo : m < 8*(height p).count := by unfold m; omega
  have up : m+1 < 8*(height p).count := by unfold m; omega
  exact ⟨atIndex f.left m lo,atIndex f.left (m+1) up,
    (atIndex f.right m lo).trans (r.zeros m lo),
    (atIndex f.right (m+1) up).trans (r.zeros (m+1) up)⟩

#print axioms MixedData.loads
#print axioms MixedData.move
#print axioms imageWord
#print axioms mixedData
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
