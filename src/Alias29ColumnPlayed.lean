import Alias29ColumnInvoices
import Alias29ColumnWon
import Alias29ColumnKeygen
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
section
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (rel : Mirrors w h sk d r T) (min : ∀ m, 1 ≤ usedAt h sk m)
include rel min in
theorem lockstep (p : Session) (v : Submit) (u i q L : ℕ) (s : S) (c : View)
    (ok : TInv d r T c)
    (done : (scripted h w.coins sk p u i).1.1 = some v)
    (enough : (scripted h w.coins sk p u i).2.1 < u + q)
    (length : (scripted h w.coins sk p u i).1.2.length ≤ L) :
    Escort w h sk d r T v (scripted h w.coins sk p u i).1.2 c (during w d r T p i s q L c) := by
  induction p using OracleComp.inductionOn generalizing u i q L s c with
  | pure x =>
    change x = some v at done
    subst x
    change u < u + q at enough
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨_,i,e,j⟩ := askHash_ok d r T (w.salt v.signature) v.message c ok
      exact ⟨fun m x t => Or.inl (e _ _ t),j,i⟩
  | query_bind j f ih =>
    rcases j with (n|j)|m
    · rw [sc_coin] at done enough length ⊢
      exact ih (coin w.coins i n) u (i+1) q L s c ok done enough length
    · rw [sc_hash] at done enough length ⊢
      have cost := length_le h sk w.coins (u+1) i min (f (h j))
      cases q with
      | zero => omega
      | succ q =>
        cases e : w.frame j with
        | none =>
          rw [afterOutside w h sk d r T j f i s q L c e rel]
          exact ih (h j) (u+1) i q L _ c ok done (by omega) length
        | some z =>
          obtain ⟨x,m⟩ := z
          rw [afterDigest w h sk d r T j x m f i s q L c ok e rel]
          obtain ⟨_,j',e',_⟩ := askHash_ok d r T x m c ok
          apply Escort.hash _ e'
          exact ih (h j) (u+1) i q L _ _ j' done (by omega) length
    · rw [sc_sign] at done enough length ⊢
      simp only [put,paste,List.singleton_append,List.length_cons] at done enough length ⊢
      have cost := length_le h sk w.coins (u+usedAt h sk m) i min (f (answerAt h sk m))
      have one := min m
      cases q with
      | zero => omega
      | succ q =>
        cases L with
        | zero => omega
        | succ L =>
          rw [afterSign w h sk d r T m f i s q L c ok rel]
          obtain ⟨_,j',e'⟩ := askSign_ok d r T m c ok
          apply Escort.sign _ m e'
          exact ih (answerAt h sk m) (u+usedAt h sk m) i q L _ _ j' done (by omega) (by omega)
#print axioms lockstep
end

variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (rel : Mirrors w h sk d r T) (min : ∀ m, 1 ≤ usedAt h sk m)
open Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
def lastView := (erun d r T (opponent w a pk s).player (Q-2) L emptyCore).1
def Reached (b : View) :=
  ∃ v : Submit, ∃ log : Log,
    ¬log.Contains v.message v.signature ∧
    (evalWithAnswerFn h (machinePrograms candidate .verify (v.message,pk,v.signature))).isSome = true ∧
    Escort w h sk d r T v log emptyCore b
include rel min in
theorem played (perm : Stopped.permitted (Q-2) L)
    (kg : evalWithAnswerFn h (machinePrograms candidate .keygen sk) = some pk)
    (ok : succeeds a sk Q h w.coins) :
    Reached w h sk d r T pk (lastView w d r T a Q L s pk) := by
  obtain ⟨v,done,len,novel,checked,paid⟩ := won h w.coins sk a Q pk kg ok
  have key : 3 ≤ charge h sk := KeyFloor.three h sk
  have b : charge h sk + (acted h w.coins sk a pk).1.2.length ≤ (acted h w.coins sk a pk).2.1 :=
    length_le h sk w.coins _ _ min (a pk)
  have enough : (acted h w.coins sk a pk).2.1 < charge h sk + (Q-2) := by omega
  have permitted : (acted h w.coins sk a pk).1.2.length ≤ L := by
    change (acted h w.coins sk a pk).1.2.length ≤ 2^40 at len
    unfold Stopped.permitted at perm
    omega
  exact ⟨v,_,novel,checked,lockstep w h sk d r T rel min (a pk) v (charge h sk) 0 (Q-2) L s
    emptyCore (tinv_empty d r T) done enough permitted⟩
#print axioms played
end
end Short2755.Primary.RootGame.Alias29.External.Projection
