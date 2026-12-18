import Uniform2754TransportBottomDriverLivePrefix
namespace Uniform2754.Compiler.Channel.Live
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig State Cache)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {b c f : CoreState} {s : State} (d : Dig) (r : Salt) (m : Message)

open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
variable {sz : Sizes} {D : Type} (c : Channel sz D) (x : D → Label)
    (decode : Query → Option (Salt × Message))
    (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L j : ℕ) (state : State) (F : State → List (RunState sz D) → ℝ≥0∞)

def path := EV d n L state (c.proj x decode t es rel).player (fun y =>
  F y (c.prefixOf x decode (fun z => digestAt y.core z.1 z.2) (signedAt y.core) n t es rel L))
def front (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (F : State → List (RunState sz D) → ℝ≥0∞) : State → List (RunState sz D) → ℝ≥0∞ :=
  fun y l => F y (((t,es),rel)::l)

theorem path_hash (q : Query) (k : BitVec 256 → Raw sz Bool) (e : decode q = some (r,m)) :
    path d c x decode (.ask q k) es rel (n+1) L state F =
      expectedValue (hqStep d r m state) fun p =>
        let a := (cached q es).getD (c.fiber es q (PublicRun.visible x rel) p.1)
        path d c x decode (k a) (.read q a :: es) rel n L p.2 (front (.ask q k) es rel F) := by
  unfold path EV
  rw [ask_proj]
  simp only [prefix_succ,step,e,frame_branch,run,expectedValue_bind,prefixAsk]
  apply congrEV
  intro p hp
  apply congrEV
  intro y hy
  have he := (run_later d _ _ _ hy).stored r m (read_step d r m hp).2
  rw [he]
  rfl
#print axioms path_hash

theorem path_other (q : Query) (k : BitVec 256 → Raw sz Bool) (e : decode q = none) :
    path d c x decode (.ask q k) es rel (n+1) L state F =
      expectedValue (otherStep d state) fun p =>
        let a := (cached q es).getD (c.other es q (PublicRun.visible x rel))
        path d c x decode (k a) (.read q a :: es) rel n L p (front (.ask q k) es rel F) := by
  unfold path EV
  rw [ask_proj]
  simp only [prefix_succ,step,e,ordinary_branch,run,expectedValue_bind,prefixAsk]
  rfl

theorem path_sign (k : Option (Signature sz) → Raw sz Bool) :
    path d c x decode (.sign m k) es rel (n+1) (L+1) state F =
      expectedValue (signStep d m state) fun p =>
        let y := fun i => rel i || c.grant es m i
        let a := c.payload es m (PublicRun.visible x y) p.1
        path d c x decode (k a) (.issue m a :: es) y n L p.2 (front (.sign m k) es rel F) := by
  unfold path EV
  rw [sign_proj]
  simp only [prefix_succ,step,sign_branch,run,expectedValue_bind]
  apply congrEV
  intro p hp
  apply congrEV
  intro y hy
  have he := (run_later d _ _ _ hy).issued m (sign_step d m hp).2
  rw [he]
  rfl
#print axioms path_sign
end
end Uniform2754.Compiler.Channel.Live
