import Uniform2754TransportBottomDriverOuterServiceLocal
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
structure Replies (sz : Sizes) where
  read : History sz → Query → BitVec 256
  sign : History sz → Message → Option (Signature sz)
namespace Replies
variable (g : Replies sz)
def plain : Service sz Empty :=
  ⟨fun _ _ => Empty.elim, fun es m _ => g.sign es m, fun es q _ => g.read es q⟩
def driver (t : Raw sz Bool) : Run := ⟨sz,Empty,g.plain,t,Empty.elim⟩
end Replies

def locate (q : Query) : Place :=
  ⟨(locus (addr q)).val % (2^40), Nat.mod_lt _ (by decide)⟩
theorem located (m : Width) (p : Place) (q : Query) (h : selectedRegion (physicalLayout m p) q) :
    locate q = p := by
  apply Fin.ext
  change (locus (addr q)).val % (2^40) = p.val
  rw [owning m p q h]
  exact Nat.mod_eq_of_lt p.isLt
structure Row (sz : Sizes) where
  privateRead : History sz → Query → Option (BitVec 256)
  issue : History sz → Message → Option (Signature sz)
abbrev Panel (sz : Sizes) := Place → Option (Row sz)
abbrev Route (sz : Sizes) := History sz → Message → Option Place
def joined (fallback : Replies sz) (choice : Route sz) (parts : Panel sz) : Replies sz where
  read es q := ((parts (locate q)).bind (fun r => r.privateRead es q)).getD (fallback.read es q)
  sign es m := match (choice es m).bind parts with
    | some r => r.issue es m
    | none => fallback.sign es m
def omitRow (parts : Panel sz) (p : Place) := Function.update parts p none
variable (m : Width) (p : Place) (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (T : Table) (s : Service sz (Owner m × Coord)) (d : Tape n)
    (choice : Route sz) (fallback : Replies sz) (parts : Panel sz)
def localView (es : History sz) (offer : Option Message) :=
  let now := match offer with
    | none => publicSet s.grant es
    | some msg => closure (fun j => publicSet s.grant es j || s.grant es msg j)
  PublicRun.visible (original ((physicalLayout m p).build a u)) now
def portion : Row sz where
  privateRead es q :=
    let w := physicalLayout m p
    if selectedRegion w q then
      if h : es.length < n then
        some (resolver w a u (physicalDraw w a u T) (localView m p a u s es none)
          q (BitVec.ofFin (d ⟨es.length,h⟩)))
      else none
    else none
  issue es msg := s.sign es msg (localView m p a u s es (some msg))
def suppliedService : Service sz (Owner m × Coord) where
  grant := s.grant
  sign es msg v :=
    if choice es msg = some p then s.sign es msg v
    else (joined fallback choice (omitRow parts p)).sign es msg
  answer es q _ := (joined fallback choice (omitRow parts p)).read es q
def installed := install (physicalLayout m p) a u (physicalDraw (physicalLayout m p) a u T)
  (taped (suppliedService m p s choice fallback parts) (gate (physicalLayout m p)) d)
#print axioms installed
theorem sb {X Y : Type} (x : X) (f : X → Option Y) : (some x).bind f = f x := rfl
theorem nb {X Y : Type} (f : X → Option Y) : (none : Option X).bind f = none := rfl
variable (es : History sz)
theorem joined_read (included : parts p = some (portion m p a u T s d))
    (q : Query) (hlen : es.length < n) :
    (installed m p a u T s d choice fallback parts).answer es q (localView m p a u s es none) =
      (joined fallback choice parts).read es q := by
  rw [installed,local_reply _ _ _ _ _ _ _ _ _ hlen]
  by_cases here : locate q = p
  · simp only [suppliedService,joined,omitRow,here,Function.update_self,included,portion,
      dif_pos hlen,sb,nb]
    split <;> rfl
  have off := mt (located m p q) here
  simp only [if_neg off,suppliedService,joined,omitRow,Function.update_of_ne here]
theorem joined_sign (included : parts p = some (portion m p a u T s d)) (msg : Message) :
    (installed m p a u T s d choice fallback parts).sign es msg (localView m p a u s es (some msg)) =
      (joined fallback choice parts).sign es msg := by
  simp only [installed,install,taped,suppliedService,joined]
  cases h : choice es msg with
  | none => rfl
  | some k =>
    by_cases he : k = p
    · subst k; simp only [if_true,sb,included]; rfl
    simp only [Option.some.injEq,he,ite_false,sb,omitRow,Function.update_of_ne he]
#print axioms joined_read
#print axioms joined_sign
end Services
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra)
    (s : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
def grantView (g : Grants sz K) (state : Session sz) (x : K × Coord → Label) :=
  PublicRun.visible x (match state.1 with
    | .sign msg _ => closure (fun j => publicSet g state.2 j || g state.2 msg j)
    | _ => publicSet g state.2)
theorem revealed (i : ℕ) :
    let b : Run := ⟨sz,K × Coord,install w a u draw s,t,x⟩
    b.view i = grantView s.grant (b.state i) x := by
  let r := (install w a u draw s).machine t
  change PublicRun.visible x (r.merge (r.run x i)) = grantView s.grant (r.run x i).1 x
  have hv : (r.run x i).2 = publicSet s.grant (r.run x i).1.2 := released w a u draw s t x i
  unfold PublicRun.merge grantView
  rw [hv]
  generalize (r.run x i).1 = state
  rcases state with ⟨b,es⟩
  cases b with
  | done | ask => simp only [r,Service.machine,Service.offer,Bool.or_false]
  | sign msg k =>
    apply congrArg (PublicRun.visible x)
    funext j
    simp only [r,Service.machine,Service.offer,install]
    cases e : publicSet s.grant es j with
    | false => rfl
    | true =>
      exact (enlarges (fun i => publicSet s.grant es i || s.grant es msg i) j
        (by simp [e])).symm
#print axioms revealed
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
