import ReaderInstalledCompiled2752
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

open _root_.Alias29.U2752
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)

abbrev KeyInfo := (Startup.Node × Startup.Node) × BitVec 256 × BitVec 256

def diagnose (k : SecretKey) : OracleComp HashSpec KeyInfo := do
  let top ← Top.root Top.scanFull k
  let pair := KeygenTie.narrow (top.getD (0,0))
  let x ← hQuery (Pk.merge pair)
  let y ← hQuery (Pk.repeatQ 0 x)
  let _ ← hQuery (Pk.repeatQ 1 y)
  return (pair,x,y)

def enriched (k : SecretKey) := signing k univ.toList >>= fun _ => diagnose k

theorem diagnose_eval (k : SecretKey) (h : Hash) :
    evalWithAnswerFn h (enriched k) =
      let pair := KeygenTie.narrow ((evalWithAnswerFn h (Top.root Top.scanFull k)).getD (0,0))
      let x := h (Pk.merge pair)
      (pair,x,h (Pk.repeatQ 0 x)) := by
  simp only [enriched,diagnose,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure]

variable [Fintype B] (sk : B → SecretKey)

def allScan (D : Finset Query) := setupScan (fun b => enriched (sk b)) D

theorem all_used (b : B) (f : Tab D) (q : Query) :
    q ∈ used (allScan sk D b) f ↔ q ∈ D ∧
      ((∃ m, q ∈ queryList (extend D ∅ f) (programs .sign (sk b,m))) ∨
        q ∈ queryList (extend D ∅ f) (diagnose (sk b))) := by
  rw [allScan,used_iff,enriched,queryList_bind,List.mem_append,signing_mem]
  simp only [mem_toList,mem_univ,true_and]

theorem setup_info (b : B) (f : Tab D) :
    evalWithAnswerFn (extend D ∅ f) (enriched (sk b)) =
      evalWithAnswerFn (extend D ∅ (frame (allScan sk D) b f).2.2) (enriched (sk b)) :=
  (setup_eq (fun t => enriched (sk t)) b f).2

theorem covered_word (b : B) (f : Tab D) (q : Query)
    (hit : q ∈ queryList (extend D ∅ f) (enriched (sk b))) :
    extend D ∅ f q = extend D ∅ (frame (allScan sk D) b f).2.2 q := by
  by_cases h : q ∈ D
  · have hu : q ∈ used (allScan sk D b) f :=
      (used_iff (fun t => enriched (sk t)) b f q).mpr ⟨h,hit⟩
    have keep : q ∉ hidden D (used (allScan sk D b) f) :=
      fun e => (mem_filter.mp e).2.1 hu
    have same : (frame (allScan sk D) b f).2.2 ⟨q,h⟩ = f ⟨q,h⟩ := if_neg keep
    simp only [extend,dif_pos h,same]
  · simp only [extend,dif_neg h]

theorem model_key (k : SecretKey) (h : Hash) :
    let v := evalWithAnswerFn h (enriched k)
    actualKey k h = Pk.pkRootOf v.1 (h (Pk.repeatQ 1 v.2.2)) := by
  let p := (evalWithAnswerFn h (Top.root Top.scanFull k)).getD (0,0)
  have eq := SignedRow.actualDefaultPacket (sk := k) (H := h) (h := h) (p := p)
    rfl (fun _ _ => rfl)
  rw [eq,diagnose_eval]
  change evalWithAnswerFn h (Pk.root (KeygenTie.narrow p)) = _
  simp only [Pk.root,Pk.repeats,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure]

theorem last_mem (k : SecretKey) (h : Hash) :
    Pk.repeatQ 1 (evalWithAnswerFn h (enriched k)).2.2 ∈ queryList h (enriched k) := by
  rw [diagnose_eval,enriched,queryList_bind]
  apply List.mem_append.mpr
  right
  unfold diagnose
  rw [queryList_bind]
  exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))

theorem all_key (b : B) (f : Tab D) :
    actualKey (sk b) (extend D ∅ f) =
      actualKey (sk b) (extend D ∅ (frame (allScan sk D) b f).2.2) :=
  by
    rw [model_key,model_key,← setup_info sk b f]
    exact congrArg (Pk.pkRootOf _) (covered_word sk b f _ (last_mem _ _))

theorem all_sign (b : B) (f : Tab D) (m : Message) :
    evalWithAnswerFn (extend D ∅ f) (programs .sign (sk b,m)) =
      evalWithAnswerFn (extend D ∅ (frame (allScan sk D) b f).2.2)
        (programs .sign (sk b,m)) :=
  by
    refine (queryList_and_eval_eq _ _ _ ?_).2
    intro q hit
    apply covered_word sk b f
    rw [enriched,queryList_bind,List.mem_append,signing_mem]
    exact .inl ⟨m,by simp,hit⟩

#print axioms signing_mem
#print axioms diagnose_eval
#print axioms setup_info
#print axioms all_used
#print axioms covered_word
#print axioms model_key
#print axioms last_mem
#print axioms all_key
#print axioms all_sign
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
