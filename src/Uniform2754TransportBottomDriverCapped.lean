import Uniform2754TransportBottomDriverLater
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection
    (Trace Dig DigTab Starts frame opening askHash askSign askHash_ok askSign_ok)
open _root_.Alias29.TableRun
open _root_.Alias29.Digest (Answer)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
namespace Channel
variable {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab)
variable (x : D → Label)

def given (hash : Salt → Message → Option Answer) (sign : Message → Option (Salt × Answer)) :
    Service sz D where
  grant := c.grant
  sign es m v := c.payload es m v (sign m)
  answer es q v := match frame q with
    | none => c.other es q v
    | some z => c.fiber es q v (hash z.1 z.2)

abbrev Post (sz : Sizes) (D : Type) :=
  Raw sz Bool → History sz → (D → Bool) → ℕ → List (RunState sz D)

def capStep (p : Service sz D) (prev : Post sz D) (t : Raw sz Bool)
    (es : History sz) (rel : D → Bool) (L : ℕ) : List (RunState sz D) :=
  match t with
    | .done _ => []
    | .ask q k =>
      let a := (cached q es).getD (p.answer es q (PublicRun.visible x rel))
      ((.ask q k,es),rel) :: prev (k a) (.read q a :: es) rel L
    | .sign m k => match L with
      | 0 => []
      | l+1 =>
        let avail := fun i => rel i || p.grant es m i
        let a := p.sign es m (PublicRun.visible x avail)
        ((.sign m k,es),rel) :: prev (k a) (.issue m a :: es) avail l

def cap (p : Service sz D) (t : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (n L : ℕ) : List (RunState sz D) :=
  Nat.rec (motive:=fun _ => Post sz D) (fun _ _ _ _ => [])
    (fun _ prev => capStep x p prev) n t es rel L

theorem cap_succ (p : Service sz D) (t : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (n L : ℕ) :
    cap x p t es rel (n+1) L = capStep x p (fun u h v l => cap x p u h v n l) t es rel L := rfl

def restore (b : CoreState) := c.given (digestAt b) (signedAt b)

def ending (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (n L : ℕ) (b : CoreState) :=
  (erun d r T (c.project x t es rel).player n L b).1

end Channel
end
end Uniform2754.Compiler
