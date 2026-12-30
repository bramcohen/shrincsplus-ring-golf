import SignLogTarget2752
import Uniform2752PhysPick

/-! See SignLogFailureReplay2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf OracleComp
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (Stages AddressStages)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.Loop (History)
open Scan.TargetStages (S visit)

variable {sk : SecretKey} {m : Message} {h : Hash}
    {sa sb : Salt} {a b : BitVec 256} {p q r : Place} {f g : Stage}
    {fs : History Place}

private theorem visitFlags (sk : SecretKey) (m : Message) (h : Hash)
    (sa : Salt) (a : BitVec 256) (p : Place) :
    let out := evalWithAnswerFn h (visit sk m sa a p)
    let t := S sk m sa a
    (out = Sum.inl Stage.third ↔ (t.r3 h p).2.1 = false) ∧
    (out = Sum.inl Stage.second ↔ (t.r3 h p).2.1 = true ∧ (t.r2 h p).2.1 = false) ∧
    (out = Sum.inl Stage.first ↔ (t.r3 h p).2.1 = true ∧ (t.r2 h p).2.1 = true ∧
      (t.r1 h p).2.1 = false) := by
  simp only [Scan.TargetStages.compose,Stages.compose_eval]
  unfold Stages.outcome
  generalize ((S sk m sa a).r3 h p).2.1 = X
  generalize ((S sk m sa a).r2 h p).2.1 = Y
  generalize ((S sk m sa a).r1 h p).2.1 = Z
  generalize ((S sk m sa a).r0 h p).2 = last
  cases X <;> cases Y <;> cases Z <;> cases last <;> simp

theorem upperSharedFailure
    (bad : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (shared : addrEq f q p) (upper : f ≠ Stage.owner) (sb : Salt) (b : BitVec 256) :
    evalWithAnswerFn h (visit sk m sb b q) = Sum.inl f := by
  have left := visitFlags sk m h sa a p
  have right := visitFlags sk m h sb b q
  cases f with
  | third =>
    change q.2.2.2 = p.2.2.2 at shared
    have flags := left.1.mp bad
    apply right.1.mpr
    simp only [Stages.r3,S,AddressStages.S,AddressStages.select_eval,shared] at flags ⊢
    exact flags
  | second =>
    change q.2.2 = p.2.2 at shared
    have flags := left.2.1.mp bad
    apply right.2.1.mpr
    simp only [Stages.r2,Stages.r3,S,AddressStages.S,AddressStages.select_eval,shared] at flags ⊢
    exact flags
  | first =>
    change q.2 = p.2 at shared
    have flags := left.2.2.mp bad
    apply right.2.2.mpr
    simp only [Stages.r1,Stages.r2,Stages.r3,S,AddressStages.S,AddressStages.select_eval,shared]
      at flags ⊢
    exact flags
  | owner => exact (upper rfl).elim

def apart (u v : Place × Stage) : Prop :=
  ∀ r, addrEq u.2 r u.1 → addrEq v.2 r v.1 → False

private theorem nested (rp : addrEq f r p) (rq : addrEq g r q)
    (fresh : ¬ addrEq g p q) : f ≠ Stage.owner ∧ addrEq f q p := by
  cases f <;> cases g <;> simp only [addrEq] at rp rq fresh ⊢
  all_goals first
    | exact (fresh (rp.symm.trans rq)).elim
    | exact (fresh ((congrArg Prod.snd rp).symm.trans rq)).elim
    | exact (fresh ((congrArg (fun t => t.2.2) rp).symm.trans rq)).elim
    | exact (fresh ((congrArg (fun t => t.2.2.2) rp).symm.trans rq)).elim
    | exact ⟨(by intro e; cases e),(congrArg Prod.snd rq).symm.trans rp⟩
    | exact ⟨(by intro e; cases e),(congrArg (fun t => t.2.2) rq).symm.trans rp⟩
    | exact ⟨(by intro e; cases e),(congrArg (fun t => t.2.2.2) rq).symm.trans rp⟩

theorem failuresApart
    (left : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (right : evalWithAnswerFn h (visit sk m sb b q) = Sum.inl g)
    (fresh : ¬ addrEq g p q) : apart (p,f) (q,g) := by
  intro r rp rq
  obtain ⟨upper,same⟩ := nested (p := p) (q := q) (r := r) (f := f) (g := g) rp rq fresh
  have eq : f = g := Sum.inl.inj ((upperSharedFailure left same upper sb b).symm.trans right)
  subst g
  apply fresh
  cases f <;> simp only [addrEq] at same ⊢ <;> exact same.symm

theorem apartOfFailures
    (source : ∀ e ∈ fs, ∃ sa a,
      evalWithAnswerFn h (visit sk m sa a e.1) = Sum.inl e.2)
    (fresh : fs.Pairwise fun x y => ¬ addrEq y.2 x.1 y.1) :
    fs.Pairwise apart := by
  induction fs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp fresh
    have rest := ih (fun e he => source e (List.mem_cons_of_mem x he)) tail
    refine List.pairwise_cons.mpr ⟨?_,rest⟩
    intro y hy
    obtain ⟨sa,a,left⟩ := source x (List.mem_cons_self ..)
    obtain ⟨sb,b,right⟩ := source y (List.mem_cons_of_mem x hy)
    exact failuresApart (sk := sk) (m := m) (p := x.1) (f := x.2)
      (q := y.1) (g := y.2) left right (head _ hy)

theorem coverUnique (sep : fs.Pairwise apart)
    {u v : Place × Stage} (hu : u ∈ fs) (hv : v ∈ fs)
    (ru : addrEq u.2 r u.1) (rv : addrEq v.2 r v.1) : u = v := by
  induction fs with
  | nil => cases hu
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hu with eq | um
    · subst u
      rcases List.mem_cons.mp hv with eq | vm
      · exact eq.symm
      · exact (head v vm r ru rv).elim
    · rcases List.mem_cons.mp hv with eq | vm
      · subst v
        exact (head u um r rv ru).elim
      · exact ih tail um vm

#print axioms visitFlags
#print axioms upperSharedFailure
#print axioms apart
#print axioms nested
#print axioms failuresApart
#print axioms apartOfFailures
#print axioms coverUnique
end Alias29.U2752.SignerLog.Reader.Replay
end
