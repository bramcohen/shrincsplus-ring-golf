import VerifierPlainCosts

/-! The draw saves x24 before it is reused as the endpoint mask.
Both success and rejection preserve the two disjoint record tables
and the address words for this layer and the later ones. -/
namespace Alias29.U2752.Verifier.FirstPlain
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

end Alias29.U2752.Verifier.FirstPlain
