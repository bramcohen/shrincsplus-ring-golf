import SignLogReaderOpening2752
import SignLogCapPrefix2752

/-! Successful capped selection with the exact failure list.
See SignLogReaderJoint2752, capped scan extraction. -/
namespace Alias29.U2752.SignerLog.Reader.CapReplay
open ShrincsGolf OracleComp OracleSpec
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
attribute [local irreducible] msg

def level : Stage → Fin 4
  | .owner => 0
  | .first => 1
  | .second => 2
  | .third => 3

def stage (l : Fin 4) : Stage :=
  match l.val with
  | 0 => .owner
  | 1 => .first
  | 2 => .second
  | _ => .third

def address (l : Fin 4) (p : Place) : Set Place := {q | addrEq (stage l) q p}

theorem shared {s : Stage} {p q : Place} (same : addrEq s p q) :
    address (level s) q = address (level s) p := by
  ext a
  change addrEq (stage (level s)) a q ↔ addrEq (stage (level s)) a p
  rw [show stage (level s) = s by cases s <;> rfl]
  cases s <;> simp only [addrEq] at same ⊢ <;> rw [same]

variable {Out : Type} (mark : Mark)
  (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out))
  (m : Message) (base : Salt) (h : Hash)

def raw (i : Nat) := h (msg (base + (i : Salt)) m)

def result (i : Nat) (p : Place) :=
  evalWithAnswerFn h (visit (base + (i : Salt)) (raw m base h i) p)

structure Prefix (i j : Nat) (fs : History Place) : Prop where
  count : fs.length = j
  source : ∀ f ∈ fs, ∃ u < i, pick mark (raw m base h u) = some f.1 ∧
    result visit m base h u f.1 = .inl f.2 ∧
    ∃ earlier, selectPhys mark earlier (raw m base h u) = some f.1
  past : ∀ u < i, ∀ p, pick mark (raw m base h u) = some p →
    (∃ s, result visit m base h u p = .inl s ∧ (p,s) ∈ fs) ∨
    ∃ v < u, ∃ q s, pick mark (raw m base h v) = some q ∧
      result visit m base h v q = .inl s ∧ (q,s) ∈ fs ∧ addrEq s p q

variable {mark visit m base h} {i j : Nat} {fs : History Place} {p : Place} {s : Stage}

theorem Prefix.skip (a : Prefix mark visit m base h i j fs)
    (e : selectPhys mark fs (raw m base h i) = none) :
    Prefix mark visit m base h (i+1) j fs := by
  refine ⟨a.count,?_,?_⟩
  · intro f hf
    obtain ⟨u,hu,r⟩ := a.source f hf
    exact ⟨u,by omega,r⟩
  intro u hu p ep
  by_cases eq : u = i
  · subst u
    have ex : excluded fs p := by
      by_contra no
      simp [selectPhys,ep,no,Option.filter] at e
    obtain ⟨f,hf,same⟩ := ex
    obtain ⟨v,hv,hp,fail,_⟩ := a.source f hf
    exact Or.inr ⟨v,hv,f.1,f.2,hp,fail,hf,same⟩
  exact a.past u (by omega) p ep

theorem Prefix.retry (a : Prefix mark visit m base h i j fs)
    (e : selectPhys mark fs (raw m base h i) = some p)
    (fail : result visit m base h i p = .inl s) :
    Prefix mark visit m base h (i+1) (j+1) ((p,s)::fs) := by
  refine ⟨by rw [List.length_cons,a.count],?_,?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | old
    · exact ⟨i,by omega,(selectPhys_some e).1,fail,fs,e⟩
    obtain ⟨u,hu,r⟩ := a.source f old
    exact ⟨u,by omega,r⟩
  intro u hu q eq
  by_cases same : u = i
  · subst u
    have pq := Option.some.inj ((selectPhys_some e).1.symm.trans eq)
    subst q
    exact Or.inl ⟨s,fail,List.mem_cons_self⟩
  rcases a.past u (by omega) q eq with ⟨t,r,mem⟩ | ⟨v,hv,b,t,pickB,r,mem,addr⟩
  · exact Or.inl ⟨t,r,List.mem_cons_of_mem _ mem⟩
  exact Or.inr ⟨v,hv,b,t,pickB,r,List.mem_cons_of_mem _ mem,addr⟩

variable (mark visit m base h)

structure Success (out : Out) (i j : Nat) (fs : History Place) (p : Place) : Prop where
  pre : Prefix mark visit m base h i j fs
  live : j < 15 ∧ i < bound j
  selected : selectPhys mark fs (raw m base h i) = some p
  returned : result visit m base h i p = .inr out

private theorem hash_answer (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

theorem extract (out : Out) (fuel : Nat) :
    ∀ i j fs, Prefix mark visit m base h i j fs →
      evalWithAnswerFn h (loopCapAux (jobPhys mark visit) m base fuel i j fs) = some out →
      ∃ n k hist q, Success mark visit m base h out n k hist q := by
  induction fuel with
  | zero =>
    intro i j fs _ e
    rw [loopCapAux,evalWithAnswerFn_pure] at e
    contradiction
  | succ fuel ih =>
    intro i j fs pre e
    by_cases live : j < 15 ∧ i < bound j
    · rw [loopCapAux,if_pos live,evalWithAnswerFn_bind,hash_answer] at e
      dsimp only [jobPhys] at e
      cases hs : selectPhys mark fs (h (msg (base + (i : Salt)) m)) with
      | none =>
        rw [hs] at e
        exact ih _ _ _ (pre.skip hs) e
      | some p =>
        rw [hs] at e
        dsimp only [] at e
        rw [evalWithAnswerFn_bind] at e
        cases hv : evalWithAnswerFn h
            (visit (base + (i : Salt)) (h (msg (base + (i : Salt)) m)) p) with
        | inl s =>
          rw [hv] at e
          exact ih _ _ _ (pre.retry hs hv) e
        | inr b =>
          rw [hv] at e
          dsimp only [] at e
          rw [evalWithAnswerFn_pure] at e
          cases e
          exact ⟨i,j,fs,p,pre,live,hs,hv⟩
    · rw [loopCapAux,if_neg live,evalWithAnswerFn_pure] at e
      contradiction

theorem successful {out : Out}
    (ok : evalWithAnswerFn h (loopCap (jobPhys mark visit) m base 0 0 []) = some out) :
    ∃ n k hist q, Success mark visit m base h out n k hist q := by
  apply extract mark visit m base h out (2^25 - 0) 0 0 [] _ ok
  exact ⟨rfl,by simp,by simp⟩

#print axioms extract
#print axioms successful
#print axioms Prefix.skip
#print axioms Prefix.retry
#print axioms shared
end
end Alias29.U2752.SignerLog.Reader.CapReplay
