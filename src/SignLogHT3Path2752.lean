import SignLogTransport2752
import SignHistoryToHT2
import SignPathTables

/-!
The redesigned signer's HT3 walk. Both the walk and the shared divider are unchanged.
The seven positive halfwords are in the original payload. Only the two words holding
them need to be preserved between loading the image and scanning the salt.
-/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- Neither the 80 words of the walk nor the 18 words of the divider have changed. -/
theorem ht3_code : HT3.WalkCode image :=
  ⟨codeAt HT3.code_at (by decide), codeAt HT3.divide_at (by decide)⟩

variable {entry s u v : MachineState} {h : Hash} {n k : ℕ} {p : Place} {a : BitVec 256}

/-- Loading the signer depends on its payload and input, independently of its instruction words. -/
private theorem initial_code (input : ShrincsGolf.Input sub.sizes .sign) (code : List (BitVec 32)) :
    initialState sub .sign input =
      initialState (submission Keygen.Image2752.image ⟨code,Signer.payload⟩ Verifier.image) .sign input := by
  have same (a b : List (BitVec 32)) (data : List (BitVec 8)) :
      initialState (submission Keygen.Image2752.image ⟨a, data⟩ Verifier.image) .sign input =
      initialState (submission Keygen.Image2752.image ⟨b, data⟩ Verifier.image) .sign input := rfl
  exact same SignerLog.code code Signer.payload

/-- Compare to the installed submission without expanding either instruction list. -/
theorem initial_sign_eq (input : ShrincsGolf.Input sub.sizes .sign) :
    initialState sub .sign input = initialState images2752 .sign input :=
  initial_code input (images2752.image .sign).code

/-- Table-loading results use the original payload-bearing submission. -/
theorem legacy_initial (input : ShrincsGolf.Input sub.sizes .sign) :
    initialState sub .sign input =
      initialState (submission Keygen.Image2752.image Signer.image Verifier.image) .sign input :=
  initial_code input Signer.code

/-- Only two aligned words are needed for the seven positive moduli. -/
theorem ht3_table (input : ShrincsGolf.Input sub.sizes .sign)
    (first : s.getMem 0xffb360 = (initialState sub .sign input).getMem 0xffb360)
    (second : s.getMem 0xffb368 = (initialState sub .sign input).getMem 0xffb368) :
    HT3.Table s := by
  have loaded : PathData.Table (initialState sub .sign input) := by
    rw [legacy_initial]
    exact PathData.loaded input
  intro i hi
  have atWord : alignToDword (HT3.tab i) = 0xffb360 ∨ alignToDword (HT3.tab i) = 0xffb368 := by
    interval_cases i <;> decide
  have eq : HT3.modAt s i = HT3.modAt (initialState sub .sign input) i := by
    unfold HT3.modAt MachineState.getHalfword
    rcases atWord with e|e
    · rw [e, first]
    · rw [e, second]
  rw [eq]
  exact loaded.top i hi

/-- Execute from the decoded state through the HT2 call. The heap and moduli are
specified on the pre-HASH state, before saving the salt and decoding the digest. -/
theorem ht3_run (hit : AttachedEntry entry h s u n k a p)
    (heap : HT3.Children s) (table : HT3.Table s) :
    ∃ v l c, Steps image u l c v ∧ l ≤ 5523 ∧ c ≤ 5634 ∧
      HT3.Output p.2.2.2.val u v ∧ HT3.PathFrame u v :=
  HT3.to_ht2_framed_of_code ht3_code hit.pc hit.base p.2.2.2.isLt
    hit.coords.row hit.coords.cursor (hit.heap heap)
    (table.of_high fun x lo _ => hit.keep x (.inl (.inr (by omega))))

/-- HT2 gets the coordinate word the decoder packed for the selected place.
The copied salt and the four reply words are still in memory. -/
theorem ht3_saved (hit : AttachedEntry entry h s u n k a p) (out : HT3.Output p.2.2.2.val u v) :
    let salt := Uniform2752.Loop.nonce (Uniform2752.Loop.baseOf entry h) (2^25) n
    v.getMem 4320 = Stores.packCoords (HT3.word p.1.val) (HT3.word p.2.1.val)
      (HT3.word p.2.2.1.val) (HT3.word p.2.2.2.val) ∧
    v.getMem 0x70000 = HT3.word salt.val ∧ v.getMem 0x70008 = HT3.word (salt.val / 2^64) ∧
    Alias29.Images.Check.Words v a := by
  obtain ⟨a0, a1, a2, a3⟩ := hit.digest
  refine ⟨(out.frame _ ?_).trans hit.coords.packed,
    (out.frame _ ?_).trans hit.salt.1, (out.frame _ ?_).trans hit.salt.2,
    (out.frame _ ?_).trans a0, (out.frame _ ?_).trans a1,
    (out.frame _ ?_).trans a2, (out.frame _ ?_).trans a3⟩
  all_goals unfold HT3.Protected; decide

/-- The 26 slots and their count lie between the two bitmap regions. -/
theorem ht3_log_word {r : ℕ} (out : HT3.Output r u v) (j : ℕ) (hj : j ≤ 26) :
    v.getMem (BitVec.ofNat 64 (0x58200 + 8*j)) = u.getMem (BitVec.ofNat 64 (0x58200 + 8*j)) := by
  have lo : 0x58200 ≤ (BitVec.ofNat 64 (0x58200 + 8*j)).toNat ∧
      (BitVec.ofNat 64 (0x58200 + 8*j)).toNat < 0x59000 := by
    rw [BitVec.toNat_ofNat]
    omega
  apply out.frame
  refine ⟨.inl (by omega), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (e|e|e|e|e|e|e|e) <;> rw [e] at lo <;> exact absurd lo (by decide)

#print axioms ht3_code
#print axioms initial_code
#print axioms initial_sign_eq
#print axioms legacy_initial
#print axioms ht3_table
#print axioms ht3_run
#print axioms ht3_saved
#print axioms ht3_log_word
end Alias29.U2752.SignerLog.Scan
