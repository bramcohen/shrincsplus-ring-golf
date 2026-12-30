import SignHT3SavedScan
import HT3RootScan2752

/-! Include the actual HT3 root scan, return and branch. The source
record representation is supplied on the incoming heap, using only
the two pointers picked by the successful row and column. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.Contest Alias29.SignRetry OracleComp
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
open Alias29.U2752.Retained (Kept)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
attribute [local irreducible] SaltWire.index SaltWire.hide
open Alias29.U2752.HT3.Root (Accepted Readable Workspace accept aligned successCost)

variable {s tree : MachineState} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {h : Hash} {m n i j r : ℕ} {ra : Word} {c : VT × VT}

private theorem Original.transfer {u v : MachineState} {k : ℕ} {x : VT}
    (data : Original u k x) (src : SaveTop.source v = SaveTop.source u)
    (mem : v.mem = u.mem) : Original v k x := by
  have label (l : ℕ) (a : Node) (d : SourceLabel u l a) : SourceLabel v l a := by
    refine ⟨by rw [src]; exact d.valid, d.bound, ?_⟩
    simp only [src, MachineState.getMem, mem]
    exact d.read
  induction x generalizing k with
  | low a nonce =>
    rw [Original] at data ⊢
    obtain ⟨lab, lo, hi, bound, read⟩ := data
    refine ⟨label _ _ lab, lo, hi, bound, ?_⟩
    simp only [src, MachineState.getMem, mem]
    exact read
  | up a l r ihl ihr =>
    rw [Original] at data ⊢
    obtain ⟨lab, lo, hi, left, right⟩ := data
    exact ⟨label _ _ lab, lo, hi, ihl left, ihr right⟩

theorem Roots.accepted (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) c)
    (out : Accepted s tree ra m n i j) : Roots tree c :=
  ⟨roots.left.transfer out.source out.mem, roots.right.transfer out.source out.mem⟩

/-- From the root scan through the first admitted opening. In particular
the source validity, startup tokens and copied heap all follow from the
representation before the signer returns from the root routine. -/
theorem Roots.from_root_preserved {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 m n)
    (first : TopCombine.First (TopBatch.prepared s) m n i j)
    (space : Workspace (initialState legacy2752 .sign input) s)
    (limit : r < 2^25)
    (skip : ∀ l, l < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h l)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h r)) = some p) :
    let z := initialState legacy2752 .sign input
    ∃ tree v k c, Accepted s tree 0x1010 m n i j ∧ Roots tree (S.chosen t.out) ∧
      Preserved s z tree v S t h (2^25 - (r+1)) 25 [] p ∧
      k ≤ successCost n i j + 61341 + 249*(r+1) ∧ c ≤ successCost n i j + 61713 + 378*(r+1) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + k) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c (r+2) := by
  have safe : Readable s i j := roots.selected.valid
  obtain ⟨tree, run, out⟩ := accept TopBatch.signer_batch TopCall.signer ready first (aligned safe)
  have next := Entry.selected (t := tree) out.pc (by rw [out.flag]; decide)
  have d := out.chosen safe space
  have data := roots.accepted out
  have root : High s tree := fun x _ => by
    rw [MachineState.getMem, out.mem]; rfl
  obtain ⟨v, k, c, done, hk, hc, exec⟩ := data.first_preserved d.state d.frame limit skip hit
  exact ⟨tree, v, k+(successCost n i j+1), successCost n i j+1+c,
    out, data, done.prepend root, by omega, by omega, fun fuel => by
      rw [← Nat.add_assoc, (run.trans next).execute, evalWithAnswerFn_map, exec, charge_charge,
        Nat.zero_add]⟩

theorem Roots.from_root_kept {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 m n)
    (first : TopCombine.First (TopBatch.prepared s) m n i j)
    (space : Workspace (initialState legacy2752 .sign input) s)
    (limit : r < 2^25)
    (skip : ∀ l, l < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h l)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h r)) = some p) :
    let z := initialState legacy2752 .sign input
    ∃ tree v k c, Accepted s tree 0x1010 m n i j ∧ Roots tree (S.chosen t.out) ∧
      Admitted z tree v S t h (2^25 - (r+1)) 25 [] p ∧ Kept s v ∧
      k ≤ successCost n i j + 61341 + 249*(r+1) ∧ c ≤ successCost n i j + 61713 + 378*(r+1) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + k) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c (r+2) := by
  obtain ⟨tree, v, k, c, out, data, done, hk, hc, run⟩ :=
    roots.from_root_preserved ready first space limit skip hit
  exact ⟨tree, v, k, c, out, data, done.admitted, done.kept, hk, hc, run⟩

theorem Roots.from_root {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (roots : Roots (Alias29.U2752.HT3.Root.chosen s i j) (S.chosen t.out))
    (ready : Alias29.U2752.HT3.Root.Ready s 0x5808 0x1010 m n)
    (first : TopCombine.First (TopBatch.prepared s) m n i j)
    (space : Workspace (initialState legacy2752 .sign input) s)
    (limit : r < 2^25)
    (skip : ∀ l, l < r → Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h l)) = none)
    (hit : Digest.select (TopTokens.mark (S.pair t.out)) []
      (h (SaltWire.index (initialState legacy2752 .sign input) h r)) = some p) :
    let z := initialState legacy2752 .sign input
    ∃ tree v k c, Accepted s tree 0x1010 m n i j ∧ Roots tree (S.chosen t.out) ∧
      Admitted z tree v S t h (2^25 - (r+1)) 25 [] p ∧
      k ≤ successCost n i j + 61341 + 249*(r+1) ∧ c ≤ successCost n i j + 61713 + 378*(r+1) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + k) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c (r+2) := by
  obtain ⟨tree, v, k, c, out, data, done, _, hk, hc, run⟩ :=
    roots.from_root_kept ready first space limit skip hit
  exact ⟨tree, v, k, c, out, data, done, hk, hc, run⟩

#print axioms Roots.from_root_preserved
#print axioms Roots.from_root_kept
#print axioms Roots.accepted
#print axioms Roots.from_root
end Alias29.U2752.Signer.Scan.HT3.Opening
