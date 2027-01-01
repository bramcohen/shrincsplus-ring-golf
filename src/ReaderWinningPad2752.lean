import ReaderWinningMachine2752
import Uniform2752ReaderService

/-! Padding introduces only reads. See ReaderWinningWalk2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size images2752)
open _root_.Alias29.U2752.Verifier.Reference (Decoded accepted_iff)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin)
open Uniform2752.Reader.Program (queryList queryList_cons queryList_bind queryList_pure)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
noncomputable section
variable {pg : Programs size} {sk : SecretKey} {h : Hash} {pk : PublicKey}
  {es ev : History size} {log : SigningLog size}
open Uniform2754.Compiler.Tape.ReaderService (reads pad unpack priced)
open Short2755.Primary.RootGame.Alias29.External.Projection (execute)
variable {ys : History size} {j : Query} {B d N : ℕ}

structure Preserves (es ev : History size) : Prop where
  subset : es ⊆ ev
  issues : ∀ m v, Event.issue m v ∈ ev → Event.issue m v ∈ es

theorem Preserves.refl (es : History size) : Preserves es es :=
  ⟨fun _ h => h, fun _ _ h => h⟩

theorem Preserves.trans (a : Preserves es ev) (b : Preserves ev ys) : Preserves es ys :=
  ⟨fun _ h => b.subset (a.subset h),fun m v h => a.issues m v (b.issues m v h)⟩

theorem Preserves.cons (a : Preserves es ev) (e : Event size) :
    Preserves (e::es) (e::ev) := by
  refine ⟨?_,?_⟩
  · intro t ht
    exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (fun h => a.subset h))
  · intro m v hv
    exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp_right (a.issues m v))

theorem Preserves.read (a : Preserves es ev) (q : Query) (w : BitVec 256) :
    Preserves es (.read q w::ev) :=
  ⟨fun _ h => List.mem_cons_of_mem _ (a.subset h),
    fun m v hv => a.issues m v ((List.mem_cons.mp hv).resolve_left (by intro e; cases e))⟩

theorem Preserves.reverse (a : Preserves es ev) : Preserves es ev.reverse :=
  ⟨fun _ h => List.mem_reverse.mpr (a.subset h),
    fun m v hv => a.issues m v (List.mem_reverse.mp hv)⟩

theorem unpack_id (t : Raw size Bool) : unpack (us := size) id t = t := by
  induction t with
  | done => rfl
  | ask q k ih => exact congrArg (Raw.ask q) (funext ih)
  | sign m k ih =>
    exact congrArg (Raw.sign m) (funext ih)

def events (pg : Programs size) (sk : SecretKey) (h : Hash) (t : Raw size Bool) :=
  (Raw.eval h pg sk t).2.2

theorem extra_reads (pg : Programs size) (sk : SecretKey) (h : Hash)
    (j : Query) (t : Raw size Bool) (d : ℕ) :
    Preserves (events pg sk h t) (events pg sk h (reads j t d)) ∧
    (events pg sk h (reads j t d)).length = d + (events pg sk h t).length := by
  induction d with
  | zero => exact ⟨Preserves.refl _,(Nat.zero_add _).symm⟩
  | succ d ih =>
    refine ⟨ih.1.read j (h j),?_⟩
    change (Event.read j (h j)::events pg sk h (reads j t d)).length = _
    rw [List.length_cons,ih.2]
    omega

def PaidIssues (pg : Programs size) (sk : SecretKey) (h : Hash) (B : ℕ)
    (es : History size) : Prop :=
  ∀ m v, Event.issue m v ∈ es → B + 1 ≤ calls h (pg .sign (sk,m))

theorem padded (j : Query) (t : Raw size Bool) (pay : PaidIssues pg sk h B (events pg sk h t)) :
    Preserves (events pg sk h t) (events pg sk h (pad j B t)) ∧
    (events pg sk h (pad j B t)).length ≤ (Raw.eval h pg sk t).2.1 := by
  induction t with
  | done => exact ⟨Preserves.refl _,le_rfl⟩
  | ask q k ih =>
    have tail := ih (h q) (fun m v hv => pay m v (List.mem_cons_of_mem _ hv))
    refine ⟨tail.1.cons (.read q (h q)),?_⟩
    change (Event.read q (h q)::events pg sk h (pad j B (k (h q)))).length ≤
      1 + (Raw.eval h pg sk (k (h q))).2.1
    rw [List.length_cons,Nat.add_comm 1]
    exact Nat.succ_le_succ tail.2
  | sign m k ih =>
    let v := evalWithAnswerFn h (pg .sign (sk,m))
    have cost := pay m v List.mem_cons_self
    have tail := ih v (fun a b hb => pay a b (List.mem_cons_of_mem _ hb))
    have extra := extra_reads pg sk h j (.sign m (fun b => pad j B (k b))) B
    rw [pad]
    refine ⟨(tail.1.cons (.issue m v)).trans extra.1,?_⟩
    rw [extra.2]
    change B + (Event.issue m v::events pg sk h (pad j B (k v))).length ≤
      calls h (pg .sign (sk,m)) + (Raw.eval h pg sk (k v)).2.1
    rw [List.length_cons]
    have lim := tail.2
    omega

#print axioms Preserves.refl
#print axioms Preserves.trans
#print axioms Preserves.cons
#print axioms Preserves.read
#print axioms Preserves.reverse
#print axioms unpack_id
#print axioms extra_reads
#print axioms padded
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
