import Alias29ColumnLocalAction
import Alias29ColumnPlayed
import Alias29ColumnWon
import Alias29ColumnKeygen
import Alias29ColumnPremium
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
namespace Local
variable (i : ℕ) (s : S)
theorem coin_path (n : ℕ) (f : Fin (n+1) → Session) :
    OnPath w h sk d r T (FSpec.query (.inl (.inl n)) >>= f) i s =
    OnPath w h sk d r T (f (coin w.coins i n)) (i+1) s := by
  unfold OnPath;rw [OracleComp.construct_query_bind]
theorem hash_path (j : Query) (f : BitVec 256 → Session) (x : Salt) (m : Message) (e : w.frame j = some (x,m)) :
    OnPath w h sk d r T (FSpec.query (.inl (.inr j)) >>= f) i s =
    ((w.fiber s x m (T (x,m))).1 = h j ∧ OnPath w h sk d r T (f (h j)) i (w.fiber s x m (T (x,m))).2) := by
  unfold OnPath;rw [OracleComp.construct_query_bind];simp only [e]
theorem out_path (j : Query) (f : BitVec 256 → Session) (e : w.frame j = none) :
    OnPath w h sk d r T (FSpec.query (.inl (.inr j)) >>= f) i s =
    ((w.other s j).1 = h j ∧ OnPath w h sk d r T (f (h j)) i (w.other s j).2) := by
  unfold OnPath;rw [OracleComp.construct_query_bind];simp only [e]
theorem sign_path (m : Message) (f : Option Sig → Session) :
    OnPath w h sk d r T (FSpec.query (.inr m) >>= f) i s =
    ((w.signed s m (opening d r T m)).1 = answerAt h sk m ∧
      OnPath w h sk d r T (f (answerAt h sk m)) i (w.signed s m (opening d r T m)).2) := by
  unfold OnPath;rw [OracleComp.construct_query_bind]
#print axioms sign_path
end Local
end

section
section
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local
variable (min : ∀ m, 1 ≤ usedAt h sk m)
attribute [local irreducible] OnPath
include min in
theorem lockstep (p : Session) (v : Submit) (u i q L : ℕ) (s : S) (c : View)
    (ok : TInv d r T c) (rel : OnPath w h sk d r T p i s)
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
      rw [coin_path] at rel
      exact ih (coin w.coins i n) u (i+1) q L s c ok rel done enough length
    · rw [sc_hash] at done enough length ⊢
      have cost := length_le h sk w.coins (u+1) i min (f (h j))
      cases q with
      | zero => omega
      | succ q =>
        cases e : w.frame j with
        | none =>
          rw [out_path w h sk d r T i s j f e] at rel
          rw [afterOutside w h d r T j f i s q L c e rel.1]
          exact ih (h j) (u+1) i q L _ c ok rel.2 done (by omega) length
        | some z =>
          obtain ⟨x,m⟩ := z
          rw [hash_path w h sk d r T i s j f x m e] at rel
          rw [afterDigest w h d r T j x m f i s q L c ok e rel.1]
          obtain ⟨_,j',e',_⟩ := askHash_ok d r T x m c ok
          apply Escort.hash _ e'
          exact ih (h j) (u+1) i q L _ _ j' rel.2 done (by omega) length
    · rw [sc_sign] at done enough length ⊢
      simp only [put,paste,List.singleton_append,List.length_cons] at done enough length ⊢
      have cost := length_le h sk w.coins (u+usedAt h sk m) i min (f (answerAt h sk m))
      rw [sign_path] at rel
      have one := min m
      cases q with
      | zero => omega
      | succ q =>
        cases L with
        | zero => omega
        | succ L =>
          rw [afterSign w h sk d r T m f i s q L c ok rel.1]
          obtain ⟨_,j',e'⟩ := askSign_ok d r T m c ok
          apply Escort.sign _ m e'
          exact ih (answerAt h sk m) (u+usedAt h sk m) i q L _ _ j' rel.2 done (by omega) (by omega)
#print axioms lockstep
end Local
end

variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local
variable (min : ∀ m, 1 ≤ usedAt h sk m)
open Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
include min in
theorem played (rel : OnPath w h sk d r T (a pk) 0 s) (perm : Stopped.permitted (Q-2) L)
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
  exact ⟨v,_,novel,checked,lockstep w h sk d r T min (a pk) v (charge h sk) 0 (Q-2) L s
    emptyCore (tinv_empty d r T) rel done enough permitted⟩
#print axioms played
end Local
end

section
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (rel : Mirrors w h sk d r T) (min : ∀ m, 1 ≤ usedAt h sk m)
open Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
variable (g : Game Answer) (aux : View → ℝ≥0∞) (credit : ℝ≥0∞)
namespace Local
theorem premium (perm : Stopped.permitted (Q-2) L)
    (kg : evalWithAnswerFn h (machinePrograms candidate .keygen sk) = some pk)
    (mirror : OnPath w h sk (config g) r T (a pk) 0 s) (paid : ∀ m, 1 ≤ usedAt h sk m)
    (le : credit ≤ 1)
    (fix : let b := lastView w (config g) r T a Q L s pk
           remainder w h sk (config g) r T pk g b → credit ≤ aux {b with otherBad := false}) :
    ind (succeeds a sk Q h w.coins) * credit ≤ dividend w r T a Q L s pk g aux := by
  by_cases z : succeeds a sk Q h w.coins
  · rw [ind_of z,one_mul]
    have win := played w h sk (config g) r T paid a Q L s pk mirror perm kg z
    have e := disjoin w h sk (config g) r T pk g _ win
    unfold dividend Stopped.weightOf
    split
    · exact le
    next no => exact fix (e.resolve_left no)
  rw [ind_of_not z,zero_mul]
  exact bot_le
#print axioms premium
end Local
end

variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
open Stopped Windows RateAudit Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey) (g : Game Answer)
variable (dec : BitVec 256 → Option Answer)
def saltSupply := tab (fun (_ : Message) => (config g).r0Dist)
def takeEV (f : Starts → DigTab → ℝ≥0∞) :=
  expectedValue (saltSupply g) (fun r => expectedValue (ST dec) (f r))

namespace Local
structure LocalTest (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (aux : View → ℝ≥0∞) (r : Starts) (T : DigTab) : Prop where
  kg : evalWithAnswerFn (G r T) (machinePrograms candidate .keygen sk) = some pk
  mirror : OnPath w (G r T) sk (config g) r T (a pk) 0 s
  paid : ∀ m, 1 ≤ usedAt (G r T) sk m
  fix : let b := lastView w (config g) r T a Q L s pk
        remainder w (G r T) sk (config g) r T pk g b → credit r T ≤ aux {b with otherBad := false}

def wonAt (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (r : Starts) (T : DigTab) :=
  ind (succeeds a sk Q (G r T) w.coins) * credit r T

variable (row : Row)
def assess (law : 𝒮[accDist (config g)] = 𝒮[decodeLaw dec]) (perm : permitted (Q-2) L)
    (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞)
    (aux : View → ℝ≥0∞) (small : ∀ c, aux c ≤ 1)
    (fixed : ∀ b e : List Answer, b.length = L → e.length = row.cap →
      Fixed g (opponent w a pk s).player (Q-2) L (observedCore aux) b e)
    (retry : Starts → DigTab → ℝ≥0∞)
    (factor : ∀ r ∈ support (saltSupply g), ∀ T ∈ support (ST dec),
      credit r T ≤ 1 ∧ (retry r T = 1 ∨ LocalTest w sk a Q L s pk g G credit aux r T)) :
    Comparison g (opponent w a pk s).player (Q-2) L row
      (takeEV g dec (wonAt w sk a Q G credit) - takeEV g dec retry) where
  aux := observedCore aux
  small _ _ _ := small _
  fixed := fixed
  cover := by
    refine le_trans ?_ (tables_le g (decodeLaw dec) (opponent w a pk s).player (Q-2) L row law aux small)
    rw [tsub_le_iff_right]
    change takeEV g dec (wonAt w sk a Q G credit) ≤
      takeEV g dec (fun r T => dividend w r T a Q L s pk g aux) + takeEV g dec retry
    unfold takeEV
    rw [←expectedValue_add]
    apply expectedValue_mono_of_support
    intro r hr
    rw [←expectedValue_add]
    apply expectedValue_mono_of_support
    intro T ht
    obtain ⟨le,ex|f⟩ := factor r hr T ht
    · rw [ex]
      exact le_trans (mul_le_one' (ind_le_one _) le) (le_add_left le_rfl)
    exact (premium w (G r T) sk r T a Q L s pk g aux (credit r T) perm f.kg f.mirror f.paid le f.fix).trans (le_add_right le_rfl)
#print axioms assess
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
