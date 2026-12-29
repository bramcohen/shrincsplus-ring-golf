import SignLogAttached2752
import SignLogHT3Path2752

/-!
From the selected branch of the failure-log signer through the call to HT2.
The decoder and tree walk make no HASH. The continuation receives the actual
reachable state, including the packed coordinates and the entire failure log.
-/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u v : MachineState} {h : Hash} {n k : ℕ}
    {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

/-- The entire band containing both bitmaps and the log is untouched, including
the gap between the last row byte and the first pair byte. -/
theorem ht2_band (hit : AttachedEntry entry h s u n k a p) (out : HT3.Output p.2.2.2.val u v)
    (x : Word) (lo : 0x58000 ≤ x.toNat) (hi : x.toNat < 0x70000) :
    v.getMem x = s.getMem x := by
  have range := And.intro lo hi
  refine (out.frame x ?_).trans ((hit.memory x ?_).trans ((reply_frame s a).mem x ?_))
  · refine ⟨.inl (by omega), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd range (by decide)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd range (by decide)
  · refine ⟨?_, ?_, .inr (by omega)⟩ <;> rintro rfl <;> exact absurd range (by decide)

/-- The intermediate decoder state and the parameters passed to HT2.
`ht3_saved` reads the packed coordinate, salt and digest from the last state. The attached
entry carries slot argument `k + 11` (the capped image's 15 slots, `SignLogAttached2752`). -/
structure HT2Entry (entry : MachineState) (h : Hash) (st : St) (s u v : MachineState)
    (n k : ℕ) (a : BitVec 256) (p : Place) : Prop where
  decoded : AttachedEntry entry h s u n (k+11) a p
  output : HT3.Output p.2.2.2.val u v
  path : HT3.PathFrame u v
  log : LogInv st.1 v

theorem HT2Entry.keep (hit : HT2Entry entry h st s u v n k a p)
    (x : Word) (hx : RetryWord x ∨ Bitmap.Region x) : v.getMem x = s.getMem x :=
  (hit.output.keep x hx).trans (hit.decoded.keep x hx)

/-- The original bitmap entries and coordinate limits still describe the HT2 state. -/
theorem HT2Entry.records (hit : HT2Entry entry h st s u v n k a p)
    (live : Live' entry h mark inv (n+1) (k+1) st s) (record : Records inv) :
    Bitmap.inv st.1 (Bitmap.mem v) ∧ Coordinates.Limits v := by
  obtain ⟨bitmap, limits⟩ := record st.1 s live.1.tables
  exact ⟨Bitmap.preserve bitmap (fun x hx => hit.keep x (.inr hx)),
    limits.preserve (fun x hx => hit.keep x (.inl (.inr (by omega))))⟩

/-- Follow the successful check at 0x13c0 for 310 ordinary decoder instructions
and at most 5,523 ordinary tree-walk instructions. -/
theorem Live'.to_ht2 (live : Live' entry h mark inv (n+1) (k+1) st s)
    (select : Phys.selectPhys mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p)
    (heap : HT3.Children s) (table : HT3.Table s) :
    ∃ u v j c, Steps image t j c v ∧ j ≤ 5833 ∧ c ≤ 6058 ∧ HT2Entry entry h st s u v n k a p := by
  obtain ⟨u,decode,hit⟩ := live.1.attached' select pay
  obtain ⟨v,l,c,walk,len,cap,out,path⟩ := ht3_run hit heap table
  refine ⟨u,v,_,_,decode.trans walk,by omega,by omega,hit,out,path,live.2.frame ?_⟩
  intro i hi
  apply ht2_band hit out <;> rw [BitVec.toNat_ofNat] <;> omega

/-- It suffices to provide the stored heap and moduli on selected scans, and
the remaining piece from a reachable HT2 invocation. -/
def HT2Only' (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (loop : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index entry h i)
    ∀ p, Phys.selectPhys mark st.1 a = some p →
      1 ≤ loop.charge n k st a ∧ HT3.Children s ∧ HT3.Table s ∧
      ∀ t, Paying s t i a p → ∀ u v j c, Steps image t j c v → j ≤ 5833 → c ≤ 6058 →
        HT2Entry entry h st s u v n k a p →
        Piece image h (after' entry h mark inv n k (loop.visit n k st a)) v (loop.charge n k st a - 1)

theorem HT2Only'.paidOnly {loop : PaidLoop St (BitVec 256)}
    (rest : HT2Only' entry h mark inv loop) : PaidOnly' entry h mark inv loop := by
  intro n k st s live i a p selected
  obtain ⟨fee,heap,table,tail⟩ := rest n k st s live p selected
  refine ⟨fee, ?_⟩
  intro t pay
  obtain ⟨u,v,j,c,run,len,cap,hit⟩ := live.to_ht2 selected pay heap table
  obtain ⟨_,done⟩ := tail t pay u v j c run len cap hit
  exact ⟨_, .steps run done⟩

#print axioms ht2_band
#print axioms HT2Entry.keep
#print axioms HT2Entry.records
#print axioms Live'.to_ht2
#print axioms HT2Only'.paidOnly
end Alias29.U2752.SignerLog.Scan
