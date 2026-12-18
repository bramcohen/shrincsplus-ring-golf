import Alias29ColumnSync
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
structure Mirrors : Prop where
  framed : ∀ s j x m, w.frame j = some (x,m) → (w.fiber s x m (T (x,m))).1 = h j
  outside : ∀ s j, w.frame j = none → (w.other s j).1 = h j
  signed : ∀ s m, (w.signed s m (opening d r T m)).1 = answerAt h sk m

def billed (L : Log) (m : Message) (x : Salt) :=
  (⟨m,answerAt h sk m⟩ : (a : Message) × (SigningSpec candidate.sizes).Range a) ∈ L ∧
  chosen d r T m = some x

structure Escort (v : Submit) (L : Log) (c b : View) : Prop where
  tracked : ∀ m x, IsSignedAt b m x → IsSignedAt c m x ∨ billed h sk d r T L m x
  visible : ∀ g, T (w.salt v.signature,v.message) = some g →
    (w.salt v.signature,v.message,g) ∈ advSeen b ∨ IsSignedAt b v.message (w.salt v.signature)
  valid : TInv d r T b
variable {w h sk d r T} {v : Submit} {L : Log} {c b k : View}
theorem Escort.hash (a : Escort w h sk d r T v L k b)
    (e : ∀ m x, IsSignedAt k m x → IsSignedAt c m x) :
    Escort w h sk d r T v L c b :=
  ⟨fun m x i => (a.tracked _ _ i).imp_left (e m x),a.visible,a.valid⟩
theorem Escort.sign (a : Escort w h sk d r T v L k b) (m : Message)
    (e : ∀ m' x, IsSignedAt k m' x → IsSignedAt c m' x ∨ (m'=m ∧ chosen d r T m = some x)) :
    Escort w h sk d r T v (⟨m,answerAt h sk m⟩ :: L) c b := by
  refine ⟨?_,a.visible,a.valid⟩
  intro j x i
  rcases a.tracked j x i with f|⟨p,b⟩
  · rcases e j x f with g|⟨rfl,u⟩
    · exact Or.inl g
    exact Or.inr ⟨List.mem_cons_self,u⟩
  exact Or.inr ⟨List.mem_cons_of_mem _ p,b⟩
#print axioms Escort.sign
end
end Short2755.Primary.RootGame.Alias29.External.Projection
