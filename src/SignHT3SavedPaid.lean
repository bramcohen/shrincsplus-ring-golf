import SignHT3SavedStart

/-! The two history tests have admitted an answer. Execute the
decoder, profile stores and the complete HT3 opening on this answer. -/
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

variable {entry tree s d u v : MachineState} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {a : BitVec 256} {h : Hash} {n k r : ℕ} {st : St}

theorem attached_keep (hit : AttachedEntry entry h s u n k a p)
    (x : Word) (hx : region x) : u.getMem x = s.getMem x := by
  rcases hx with (heap|table)|slot
  · exact hit.heap_frame x (by omega) (by omega)
  · exact hit.keep x (.inl (.inr (by omega)))
  · refine (hit.memory x ?_).trans ((reply_frame s a).mem x (outside (.inr slot)))
    refine ⟨?_,?_⟩
    · unfold Alias29.Images.Fields.Outside; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd slot (by decide)

theorem output_keep (out : Output r u v) (x : Word) (hx : region x) :
    v.getMem x = u.getMem x := by
  apply out.frame
  unfold region SavedPath.region at hx
  refine ⟨by omega, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd hx (by decide)

/-- The admitted digest and the existing HT2 entry interface refer to
the same decoded state. Preserve the saved memory and the retry frame
relative to the live scan that issued the digest. -/
def Paid (entry tree s v : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (h : Hash) (n k : ℕ) (a : BitVec 256) (p : Place) : Prop :=
  ∃ u o, AttachedEntry entry h s u n k a p ∧ AtHT2 u v S t p o ∧
    Cache tree u (S.pair t.out) ∧ Cache tree v (S.pair t.out) ∧
    ∀ x, RetryWord x ∨ Bitmap.Region x ∨ region x → v.getMem x = s.getMem x

theorem Roots.paid (roots : Roots tree (S.chosen t.out))
    (live : Live entry h (TopTokens.mark (S.pair t.out))
      (withMemory entry h (projection tree (S.pair t.out))) (n+1) (k+1) st s)
    (select : Digest.select (TopTokens.mark (S.pair t.out)) st.1 a = some p)
    (pay : Paying s d (2^25 - (n+1)) a p) :
    ∃ v j c, Steps image d j c v ∧ j ≤ 5833 ∧ c ≤ 6058 ∧ Paid entry tree s v S t h n k a p ∧
      ∀ fuel, Riscv.execute image (fuel + j) d =
        (fun e : Execution => e.charge c 0) <$> Riscv.execute image fuel v := by
  obtain ⟨u, run, hit⟩ := live.attached select pay
  have scan : Cache tree s (S.pair t.out) := projected.mp live.tables.2
  have data := scan.keep (attached_keep hit)
  obtain ⟨o, v, j, c, at2, walk, lim, cost, _⟩ :=
    Opening.execute hit.pc hit.base hit.coords (roots.copied data.data) data.stored data.data.table
  refine ⟨v, _, _, run.trans walk, by omega, by omega, ⟨u, o, hit, at2, data,
    data.keep (output_keep at2.out), ?_⟩, (run.trans walk).execute⟩
  intro x hx
  rcases or_assoc.mpr hx with prior|saved
  · exact (at2.out.keep x prior).trans (hit.keep x prior)
  · exact (output_keep at2.out x saved).trans (attached_keep hit x saved)

/-- The attached decoder stores the two salt words at the start of
the packing region. Every subsequent word still has its scan value. -/
theorem attached_fields (hit : AttachedEntry entry h s u n k a p)
    (x : Word) (lo : 0x70010 ≤ x.toNat) : u.getMem x = s.getMem x := by
  refine (hit.memory x ⟨?_,?_⟩).trans ((reply_frame s a).mem x ⟨?_, ?_, .inr (by omega)⟩)
  · unfold Alias29.Images.Fields.Outside; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd lo (by decide)
  all_goals rintro rfl; exact absurd lo (by decide)

theorem attached_kept (hit : AttachedEntry entry h s u n k a p) : Kept s u :=
  Kept.of_frame fun x hx => attached_fields hit x ((by decide : 0x70010 ≤ 0x830000).trans hx.1)

theorem output_kept (out : Output r u v) : Kept u v := by
  apply Kept.of_frame
  intro x hx
  have lo := hx.1
  refine out.frame x ⟨.inr (by omega), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd lo (by decide)

theorem Paid.kept (paid : Paid entry tree s v S t h n k a p) : Kept s v := by
  obtain ⟨u, o, hit, at2, _⟩ := paid
  exact (attached_kept hit).trans (output_kept at2.out)

end Alias29.U2752.Signer.Scan.HT3.Opening
