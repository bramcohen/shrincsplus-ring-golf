import Uniform2752NonceUpperWalk
import Uniform2752NonceUpperMatch

/-! Common upper packet selection. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM.UpperWalk
open ShrincsGolf OracleComp
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program
open Uniform2752.KeyTreeSep (QAll)
open Alias29.U2752.MaskClasses (inG G2752 hG)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
attribute [local semireducible] QAll
attribute [local irreducible] Bank.book allTrees
open scoped Classical
noncomputable section

theorem bank {q : Query} (h : common q) : q ∈ Bank.book := by
  apply Bank.included
  change inG (classifyQuery q) at h
  unfold classifyQuery at h
  split at h
  · exact False.elim h
  · split at h
    · exact False.elim h
    · exact not_not.mp (by assumption)

theorem traceEq (x y : Query → BitVec 256) (same : ∀ q, common q → x q = y q)
    {α : Type} (f : OracleComp HashSpec α) (h : QAll common f) :
    queryList x f = queryList y f := by
  induction f using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change common q ∧ ∀ a, QAll common (k a) at h
    change q :: queryList x (k (x q)) = q :: queryList y (k (y q))
    rw [same q h.1,ih _ (h.2 _)]

def packet (sk : SecretKey) (x : Query → BitVec 256) (q : Query) : Query :=
  match cls q with
  | none => q
  | some k => (allSched sk).tp k x

theorem packets {D : Finset Query} (hb : Bank.book ⊆ D)
    (sk : SecretKey) (p : P) (x y : Query → BitVec 256)
    (same : ∀ q ∈ D, Away p q → x q = y q) : packet sk x = packet sk y := by
  have e := traceEq x y (fun q h => same q (hb (bank h)) (by
    unfold Away
    rw [hG q h]
    simp)) (allTrees sk) (support sk)
  funext q
  unfold packet
  cases cls q with
  | none => rfl
  | some k =>
    change (allSched sk).tp k x = (allSched sk).tp k y
    rw [allSched_tp,allSched_tp]
    unfold kth
    rw [e]

#print axioms bank
#print axioms traceEq
#print axioms packets
end
end Uniform2752.Reader.PM.UpperWalk
