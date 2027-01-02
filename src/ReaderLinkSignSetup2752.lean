import ReaderLinkSession2752

/-! ReaderLinkSignSetup2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open OracleComp
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.Program (queryList queryList_cons)
open _root_.Uniform2752.Reader.PM (Tab)
namespace Exposure
variable {D : Finset Query} {β B : Type}
open CappedWriter (programs size)
open _root_.Uniform2752.Reader.Program (queryList_bind queryList_pure)
open _root_.Uniform2752.Reader.FocusedFoot (queryList_and_eval_eq)
set_option synthInstance.maxSize 35000

def signing (sk : SecretKey) : List Message → OracleComp HashSpec Unit
  | [] => pure ()
  | m :: ms => programs .sign (sk,m) >>= fun _ => signing sk ms

theorem signing_mem (sk : SecretKey) (h : Hash) (ms : List Message) (q : Query) :
    q ∈ queryList h (signing sk ms) ↔
    ∃ m ∈ ms, q ∈ queryList h (programs .sign (sk,m)) := by
  induction ms with
  | nil => simp [signing]
  | cons m ms ih =>
    rw [signing,queryList_bind,List.mem_append,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hit | ⟨k,hk,hit⟩)
      · exact ⟨m,.inl rfl,hit⟩
      · exact ⟨k,.inr hk,hit⟩
    · rintro ⟨k,rfl | hk,hit⟩
      · exact .inl hit
      · exact .inr ⟨k,hk,hit⟩

def complete (sk : SecretKey) : OracleComp HashSpec Unit :=
  programs .keygen sk >>= fun _ => signing sk univ.toList

theorem complete_mem (sk : SecretKey) (h : Hash) (q : Query) :
    q ∈ queryList h (complete sk) ↔
      q ∈ queryList h (programs .keygen sk) ∨
      ∃ m, q ∈ queryList h (programs .sign (sk,m)) := by
  simp only [complete,queryList_bind,List.mem_append,signing_mem,mem_toList,
    mem_univ,true_and]

variable [Fintype B] (sk : B → SecretKey)

def allScan (D : Finset Query) := setupScan (fun b => complete (sk b)) D

theorem all_used (b : B) (f : Tab D) (q : Query) :
    q ∈ used (allScan sk D b) f ↔ q ∈ D ∧
      (q ∈ queryList (extend D ∅ f) (programs .keygen (sk b)) ∨
        ∃ m, q ∈ queryList (extend D ∅ f) (programs .sign (sk b,m))) := by
  rw [allScan,used_iff,complete_mem]

theorem covered_eval (b : B) (f : Tab D) (p : OracleComp HashSpec β)
    (cover : ∀ q ∈ queryList (extend D ∅ f) p,
      q ∈ queryList (extend D ∅ f) (complete (sk b))) :
    evalWithAnswerFn (extend D ∅ f) p =
      evalWithAnswerFn (extend D ∅ (frame (allScan sk D) b f).2.2) p := by
  refine (queryList_and_eval_eq _ _ _ ?_).2
  intro q hit
  by_cases h : q ∈ D
  · have hu := (used_iff (fun t => complete (sk t)) b f q).mpr ⟨h,cover q hit⟩
    have keep : q ∉ hidden D (used (allScan sk D b) f) :=
      fun e => (mem_filter.mp e).2.1 hu
    have same : (frame (allScan sk D) b f).2.2 ⟨q,h⟩ = f ⟨q,h⟩ := if_neg keep
    simp only [extend,dif_pos h,same]
  · simp only [extend,dif_neg h]

theorem all_key (b : B) (f : Tab D) :
    actualKey (sk b) (extend D ∅ f) =
      actualKey (sk b) (extend D ∅ (frame (allScan sk D) b f).2.2) :=
  congrArg (fun o : Option PublicKey => o.getD 0)
    (covered_eval sk b f (programs .keygen (sk b))
      (fun q h => (complete_mem _ _ q).mpr (.inl h)))

theorem all_sign (b : B) (f : Tab D) (m : Message) :
    evalWithAnswerFn (extend D ∅ f) (programs .sign (sk b,m)) =
      evalWithAnswerFn (extend D ∅ (frame (allScan sk D) b f).2.2)
        (programs .sign (sk b,m)) :=
  covered_eval sk b f _ (fun q h => (complete_mem _ _ q).mpr (.inr ⟨m,h⟩))

#print axioms signing_mem
#print axioms complete_mem
#print axioms all_used
#print axioms covered_eval
#print axioms all_key
#print axioms all_sign
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
