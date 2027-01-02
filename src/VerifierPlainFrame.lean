import VerifierLayerFields2752
import VerifierDrawEntry
namespace Alias29.U2752.Verifier.FirstPlain
section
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure Frame (s u : MachineState) (l : Fin 4) : Prop where
  saved : u.getMem 4400 = s.getReg .x24
  keep : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → q ≠ 4400 → q ≠ 4416 → q ≠ 4424 →
    q.toNat < 5648 ∨ 5648 + 16*(layer l.val).plain ≤ q.toNat →
    q.toNat < RankFront.output ∨ RankFront.output + 8*((layer l.val).plain + 9) ≤ q.toNat →
    u.getMem q = s.getMem q

variable {s t o u : MachineState} {l k : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

theorem of_gate (f : LayerDraw.Frame s t l) (mem : u.mem = t.mem) : Frame s u l := by
  have eq (q : Word) : u.getMem q = t.getMem q := by rw [MachineState.getMem,mem]; rfl
  exact ⟨(eq _).trans f.saved,fun q h ne _ _ _ _ => (eq _).trans (f.outside q h ne)⟩

theorem of_check (d : LayerDraw.Decoded s t l x v) (r : LayerCheck.Keeps t o) :
    Frame s o l :=
  ⟨(r _ (by decide) (by decide)).trans d.saved,
    fun q far a b c _ win => (r q b c).trans (d.outside q far a win)⟩

theorem Frame.plain (f : Frame s o l) {ys : PairWrite.Ends} (b : Plain.Done s o u l ys) :
    Frame s u l :=
  ⟨(b.mem _ (by decide) (.inl (by decide))).trans f.saved,
    fun q far a d c lo hi => (b.mem q far lo).trans (f.keep q far a d c lo hi)⟩

theorem Frame.low (f : Frame s u l) (q : Word)
    (before : q.toNat < 4096 ∨ 4192 ≤ q.toNat ∧ q.toNat < 4400) :
    u.getMem q = s.getMem q := by
  refine f.keep q (by omega) ?_ ?_ ?_ (.inl (by omega)) (.inl (by unfold RankFront.output; omega))
  all_goals rintro rfl; exact absurd before (by decide)

theorem Frame.high (f : Frame s u l) (q : Word)
    (after : 8192 ≤ q.toNat ∧ q.toNat < 16384 ∨ 16560 ≤ q.toNat) :
    u.getMem q = s.getMem q := by
  have := (Plain.size l).2
  refine f.keep q (by omega) ?_ ?_ ?_ (by omega) (by unfold RankFront.output; omega)
  all_goals rintro rfl; exact absurd after (by decide)

theorem Frame.records (f : Frame s u l) {w : Wire.Sig2752 k} (r : Unpack.Records s w) :
    Unpack.Records u w :=
  r.keep_regions (fun q lo hi => f.high q (by omega)) (fun q lo _ => f.high q (by omega))

theorem Frame.inputs (f : Frame s u l) {input : ShrincsGolf.Input size .verify}
    (inp : readInputs .verify s = input) : readInputs .verify u = input :=
  VerifyDigest.retain inp (fun q _ hi => f.low q (by omega))

theorem Frame.data (f : Frame s u l) {a : Accepted} (d : DrawEntry.Data s a) :
    DrawEntry.Data u a :=
  d.keep (fun q lo hi => f.low q (by omega))
    (fun q lo => f.high q (.inr ((by decide : 16560 ≤ rows).trans lo)))
end
end Alias29.U2752.Verifier.FirstPlain
