import Uniform2754ImagesKeptAggregate
import Alias29RetainFull
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

open Uniform2754.Calls
open Uniform2754.Calls.Hypertree (State)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (Stage Mark pick blocked)
open scoped Classical
attribute [local irreducible] Bank.book
set_option synthInstance.maxSize 35000


open Alias29.Images.Tree.Retain (Top cached erase)
open Alias29.Images.Tree (root seed128)
open Alias29.Shortage.Final (table)
open Uniform2754.Calls.Hypertree (topCalls)
attribute [local irreducible] root cached Bank.solve
def initial (v : Top) : Live Top :=
  ⟨Bank.mark (Bank.extractPair (v.1.pair.1.val,v.1.pair.2.val)),
    ⟨(),fun _ => ⟨(0,0,0,0),.owner⟩⟩,v⟩
def prep (sk : SecretKey) : Effect (Option (Live Top)) :=
  Option.map initial <$> cached sk
structure Service where
  key : SecretKey → Effect (Option PublicKey)
  localRun : SecretKey → Top → Answer → Place → Effect (Sig ⊕ Stage)
  check : Message → PublicKey → Sig → RawDigest → Effect Bool

def service (z : Service) : Body Top where
  key := z.key
  prepare := prep
  attempt sk s a p := Sum.map id (fun d => (d,s.mem)) <$> z.localRun sk s.mem a p
  check := z.check

variable (sk : SecretKey) (c : Bank.Context)
theorem prep_cost (h : Hash) : calls h (prep sk) = calls h (root sk) := by
  rw [prep,calls_map,←erase,calls_map]
theorem initialTag (v : Top) (found : evalWithAnswerFn (table c) (cached sk) = some v) :
    (initial v).tag = (model sk (table c)).mark := by
  have a := Bank.chosen sk c
  rw [←erase,evalWithAnswerFn_map,found] at a
  change _ = Bank.mark (Bank.picked (Bank.topOf sk (tape (table c))))
  rw [tape_eq,Bank.picked,a]
  rfl

theorem begins {s : Live Top} (p : evalWithAnswerFn (table c) (prep sk) = some s) :
    (evalWithAnswerFn (table c) (cached sk) = some s.mem ∧ s.tag = (model sk (table c)).mark)
    ∧ s.journal = Bank.start (env (table c)) (Bank.topOf sk (tape (table c))) := by
  rw [prep,evalWithAnswerFn_map,Option.map_eq_some_iff] at p
  obtain ⟨v,hv,rfl⟩ := p
  exact ⟨⟨hv,initialTag sk c v hv⟩,rfl⟩
#print axioms begins
#print axioms prep_cost

open Finset BigOperators
variable (z : Service)
def retryOf : Sig ⊕ Stage → Option Stage
  | .inl _ => none
  | .inr d => some d

structure Links (z : Service) (sk : SecretKey) (c : Bank.Context) : Prop where
  top : calls (table c) (root sk) ≤ topCalls (Bank.topOf sk c)
  localBound : ∀ v a p, evalWithAnswerFn (table c) (cached sk) = some v →
      pick (initial v).tag a = some p →
    let d := z.localRun sk v a p
    let h := table c
    let w := Bank.searchAttempt (seed128 sk) (env h) (model sk h) a p
               (Bank.rawSearch c) (Fixed.path p (trees sk h))
    calls h d ≤ w.calls ∧ w.retry = retryOf (evalWithAnswerFn h d)

def link (z : Service) (sk : SecretKey) (c : Bank.Context) (a : Links z sk c) : Ready (service z) sk (table c) where
  cost := by
    change calls _ (prep sk) ≤ _
    rw [prep_cost,tape_eq]
    exact a.top
  beginRun := fun _ => begins sk c
  toRealization := {
    valid := fun _ s => evalWithAnswerFn (table c) (cached sk) = some s.mem ∧
      s.tag = (model sk (table c)).mark
    mark := fun _ _ h => h.2
    attempt := by
      intro j s b p valid _ picked _
      have tag := initialTag sk c _ valid.1
      obtain ⟨bound,hout⟩ := a.localBound s.mem b p valid.1 (by rw [tag]; exact picked)
      dsimp only [service]
      rw [calls_map,evalWithAnswerFn_map,tape_eq]
      refine ⟨bound,?_⟩
      cases v : evalWithAnswerFn (table c) (z.localRun sk s.mem b p) with
      | inl q => rw [v] at hout; exact hout
      | inr q => rw [v] at hout; exact ⟨hout,valid⟩
  }
theorem tail_of_links (m : Message) (a : ∀ c, Links z sk c) :
    let p := 𝔼 c, if Alias29.Cycles.cutoff < paid (service z) sk m c then (1:ℝ) else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 :=
  paid_tail (service z) sk m (fun c => link z sk c (a c))
#print axioms tail_of_links

end
end Alias29.U2754.Images.Kept

