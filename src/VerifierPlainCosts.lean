import VerifierLayerFields2752
import VerifierDrawEntry

/-! A layer has three local failure exits before the plain chains.
The successful budget keeps the number of plain calls distinct from
the calls belonging to the nine later digits. -/
namespace Alias29.U2752.Verifier.FirstPlain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open LayerDraw (rankInstructions rankCycles rankAllowance)
open LayerFields (combined)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1100000

def bits (h : Hash) (a : Accepted) (l : Fin 4) (p : Pair) :=
  Draw.read (h (DrawEntry.request a l p))

variable {k : Fin 4}

structure Pass (w : Wire.Sig2752 k) (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) : Prop where
  decoded : Draw.decode l.val x = some v
  small : combined w l v < LayerCheck.radix l
  cover : (layer l.val).Covers v.word

/-- Failure PC, instruction count including HALT and total charged
cycles starting at the common draw entry. -/
inductive Reject (w : Wire.Sig2752 k) (l : Fin 4) (x : BitVec 144) : Word → ℕ → ℕ → Prop
  | cutoff (bad : Draw.decode l.val x = none) :
    Reject w l x 8416 (LayerDraw.instructions l x + 3) (LayerDraw.cycles l x + 3)
  | high {v : Draw.Entry l.val} (ok : Draw.decode l.val x = some v)
      (bad : LayerCheck.radix l ≤ combined w l v) :
    Reject w l x 8792 (rankInstructions l x + 21) (rankCycles l x + 33)
  | coverage {v : Draw.Entry l.val} (ok : Draw.decode l.val x = some v)
      (small : combined w l v < LayerCheck.radix l) (bad : ¬(layer l.val).Covers v.word) :
    Reject w l x 8916 (rankInstructions l x + 145) (rankCycles l x + 184)

theorem cases (w : Wire.Sig2752 k) (l : Fin 4) (x : BitVec 144) :
    (∃ v, Pass w l x v) ∨ ∃ pc i c, Reject w l x pc i c := by
  cases eq : Draw.decode l.val x with
  | none => exact .inr ⟨_,_,_,.cutoff eq⟩
  | some v =>
    by_cases small : combined w l v < LayerCheck.radix l
    · by_cases cover : (layer l.val).Covers v.word
      · exact .inl ⟨v,eq,small,cover⟩
      · exact .inr ⟨_,_,_,.coverage eq small cover⟩
    · exact .inr ⟨_,_,_,.high eq (Nat.le_of_not_gt small)⟩

def calls (l : Fin 4) (v : Draw.Entry l.val) := Plain.calls l v (layer l.val).plain
def remaining (l : Fin 4) (v : Draw.Entry l.val) :=
  ∑ j : Fin 9, v.word (Fin.natAdd (layer l.val).plain j)
def steps (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) :=
  rankInstructions l x + 142 + Plain.instructions (layer l.val).plain (calls l v)
def cycles (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) :=
  rankCycles l x + 181 + Plain.cycles (layer l.val).plain (calls l v)
def ordinary (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) :=
  cycles l x v - 130 * (1 + calls l v)
def budget (l : Fin 4) (n : ℕ) := rankAllowance l - 130 + 181 + (4 + 51*(layer l.val).plain + 21*n)
def failBudget (l : Fin 4) := rankAllowance l - 130 + 184

variable {w : Wire.Sig2752 k} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

theorem Pass.total (valid : Pass w l x v) : calls l v + remaining l v = newV l.val :=
  Plain.total (l := l) (v := v) (Draw.readback l.isLt valid.decoded).2.2.1

theorem ordinary_eq (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) :
    ordinary l x v = rankCycles l x - 130 + 181 +
      (4 + 51*(layer l.val).plain + 21*calls l v) := by
  unfold ordinary cycles Plain.cycles rankCycles LayerDraw.cycles
  omega

theorem limits (l : Fin 4) :
    failBudget l ≤ budget l (newV l.val) ∧ 196 ≤ rankAllowance l := by
  unfold failBudget budget rankAllowance
  omega

theorem bounds {s t : MachineState} (d : LayerDraw.Decoded s t l x v) :
    steps l x v ≤ rankAllowance l + 142 + Plain.instructions (layer l.val).plain (calls l v) ∧
    ordinary l x v ≤ budget l (calls l v) := by
  have b := d.bound
  rw [steps,ordinary_eq,budget]
  omega

end Alias29.U2752.Verifier.FirstPlain
