import Uniform2754TransportBottomDriverOuterPositionEffective
namespace Uniform2754.Compiler.Tape
noncomputable section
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
open Uniform2754.Calls.Wire (widen)
theorem outside (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (v : View (K × Coord)) (q : Query) (ans : BitVec 256)
    (out : ¬ selectedRegion w q) : resolver w a u draw v q ans = ans := by
  unfold resolver
  split
  · rename_i h
    obtain ⟨o,seen,mid,miss,eq⟩ := h
    exact (out ⟨o,mid,_,_,w.read o,eq.symm,rfl⟩).elim
  rfl
theorem owning (m : Width) (p : Place) (q : Query)
    (h : selectedRegion (physicalLayout m p) q) : locus (addr q) = widen p := by
  obtain ⟨o,_,hit⟩ := h
  unfold locus
  rw [same_place _ _ _ hit]
  cases o <;> rfl
theorem separate (m k : Width) (p s : Place) (q : Query)
    (h : selectedRegion (physicalLayout m p) q)
    (j : selectedRegion (physicalLayout k s) q) : p = s := by
  have e := congrArg Fin.val ((owning m p q h).symm.trans (owning k s q j))
  exact Fin.ext e
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (d : Tape n)
    (es : History sz) (q : Query) (v : View (K × Coord)) (s : Service sz (K × Coord))
theorem local_reply (hj : es.length < n) :
    (install w a u draw (taped s (gate w) d)).answer es q v =
    if selectedRegion w q then resolver w a u draw v q (BitVec.ofFin (d ⟨es.length,hj⟩))
      else s.answer es q v := by
  by_cases h : selectedRegion w q
  · simp only [install,taped,gate,dif_pos hj,if_pos h,decide_eq_true h,ite_true]
  simp only [install,taped,gate,dif_pos hj,if_neg h,decide_eq_false h,Bool.false_eq_true,ite_false]
  exact outside _ _ _ _ _ _ _ h
end Services
end Joint
end Outer
end
noncomputable section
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
end Services
end Joint
end Outer
end
noncomputable section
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
variable (m : Width) (p : Place) (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (T : Table) (s : Service sz (Owner m × Coord)) (d : Tape n)
    (choice : Route sz) (fallback : Replies sz) (parts : Panel sz)
def actual (t : Raw sz Bool) : Run :=
  ⟨sz, Owner m × Coord, installed m p a u T s d choice fallback parts, t,
    original ((physicalLayout m p).build a u)⟩
theorem stepAt (included : parts p = some (portion m p a u T s d)) (state : Session sz)
    (hlen : state.2.length < n) (e : View Empty) :
    Run.compatible (installed m p a u T s d choice fallback parts)
      (joined fallback choice parts).plain state
      (grantView s.grant state (original ((physicalLayout m p).build a u))) e := by
  rcases state with ⟨b,es⟩
  cases b with
  | done => trivial
  | ask q k =>
    intro _
    exact joined_read m p a u T s d choice fallback parts es included q hlen
  | sign msg k =>
    exact joined_sign m p a u T s d choice fallback parts es included msg
theorem matched (included : parts p = some (portion m p a u T s d)) (t : Raw sz Bool) :
    Run.Meets (actual m p a u T s d choice fallback parts t)
      ((joined fallback choice parts).driver t) n := by
  let w := physicalLayout m p
  let x := original (w.build a u)
  let g := installed m p a u T s d choice fallback parts
  refine ⟨sz, Owner m × Coord,Empty,g,(joined fallback choice parts).plain,t,x,Empty.elim,rfl,rfl,?_⟩
  intro i hi l r _
  have hlen : (l.state i).2.length < n := lt_of_le_of_lt (current g t x i).1 hi
  have eq : l.view i = grantView s.grant (l.state i) x :=
    revealed w a u (physicalDraw w a u T) (taped (suppliedService m p s choice fallback parts)
      (gate w) d) t x i
  rw [eq]
  exact stepAt m p a u T s d choice fallback parts included (l.state i) hlen _
end Services
end Joint
end Outer
end
noncomputable section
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
structure Common (sz : Sizes) where
  pg : Programs sz
  adv : Adversary sz
  tp : Coins
  pk : PublicKey
  choice : Route sz
  fallback : Replies sz
def Common.tree (c : Common sz) := compile c.pg c.adv c.tp c.pk
structure Spec (sz : Sizes) where
  m : Width
  key : Menu.Answer
  policy : Bottom.EnvironmentData → Calls.Request
  fuel : ℕ
  again : List (Owner m)
  visits : ∀ p : Place, List (Visit (physicalLayout m p))
  src : Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) → Service sz (Owner m × Coord)
variable (c : Common sz) (s : Spec sz) (p : Place)
def core : Config :=
  ⟨s.m,p,s.key,s.policy,s.fuel,s.again,s.visits p,sz,c.pg,c.tp,c.adv,
    fun e o f => (s.src e o f,c.pk)⟩
def mounted (parts : Panel sz) : Config :=
  {core c s p with setup := fun e o f =>
    (suppliedService s.m p (s.src e o f) c.choice c.fallback parts,c.pk)}
variable (T : Table) (d : Tape n)
def readout (y : (core c s p).Outcome) (h : (core c s p).actual T s.fuel y) :=
  let b := core c s p
  portion s.m p (b.menus T y h) (b.study T y h) T (b.cfg T y h).1 d
def entry := if h : ∃ y, (core c s p).actual T s.fuel y then
    some (readout c s p T d h.choose h.choose_spec)
  else none
theorem recorded (y : (core c s p).Outcome) (h : (core c s p).actual T s.fuel y) :
    entry c s p T d = some (readout c s p T d y h) := by
  have r : ∃ y, (core c s p).actual T s.fuel y := ⟨y,h⟩
  rw [entry,dif_pos r]
  have e := Option.some.inj (h.1.symm.trans r.choose_spec.1)
  subst y
  rfl
theorem serves (parts : Panel sz) (incl : parts p = entry c s p T d)
    (y : (mounted c s p parts).Outcome)
    (h : (mounted c s p parts).actual T (mounted c s p parts).fuel y) :
    Run.Meets (Adaptive.machineView d (mounted c s p parts) T y h)
      ((joined c.fallback c.choice parts).driver c.tree) n := by
  let b := core c s p
  exact matched s.m p (b.menus T y h) (b.study T y h) T (b.cfg T y h).1 d
    c.choice c.fallback parts (incl.trans (recorded c s p T d y h)) c.tree
end Services
end Joint
end Outer
end
noncomputable section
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
theorem dropped (p : Place) (x y : Panel sz) (h : ∀ q, q ≠ p → x q = y q) :
    omitRow x p = omitRow y p := by
  funext q
  by_cases e : q = p
  · subst q; simp only [omitRow,Function.update_self]
  simp only [omitRow,Function.update_of_ne e,h q e]
variable (c : Common sz) (ss : Place → Spec sz) (d : Tape n)
def assemble (r : Place → Table) : Panel sz := fun p => entry c (ss p) p (r p) d
def family (p : Place) (r : Place → Table) := mounted c (ss p) p (assemble c ss d r)
def bits (p : Place) := (core c (ss p) p).good
theorem fitting (p : Place) (r : Place → Table) :
    (family c ss d p r).good = bits c ss p := by rfl
theorem freeze (p : Place) (r : Place → Table) (b : Table) :
    Adaptive.frozen (family c ss d) b p r = family c ss d p r := by
  have h : omitRow (assemble c ss d (Function.update r p b)) p = omitRow (assemble c ss d r) p := by
    apply dropped
    intro q hq
    simp only [assemble,Function.update_of_ne hq]
  simp only [Adaptive.frozen,family,mounted,suppliedService,h]
def commonRun (r : Place → Table) :=
  (joined c.fallback c.choice (assemble c ss d r)).driver c.tree
theorem supplied (r : Place → Table) (b : Table) (p : Place) :
    let cfg := Adaptive.frozen (family c ss d) b p r
    ∀ y h, Run.Meets (Adaptive.machineView d cfg (r p) y h) (commonRun c ss d r) n := by
  rw [freeze]
  exact serves c (ss p) p (r p) d _ rfl
theorem global_rate (b : Table) (k : Place → Prop) :
    let g := family c ss d
    let ok := bits c ss
    let S := fiber (vector ok) k
    (∑ r ∈ S, Adaptive.loss ok g b d r) / S.card ≤
      (∑ r ∈ S, ∑ i, Adaptive.price ok g b d r i) / S.card := by
  refine Adaptive.from_calls (bits c ss) (family c ss d) b d k (fitting c ss d) ?_ ?_
  · intro r _
    exact ⟨commonRun c ss d r,fun p _ => supplied c ss d r b p⟩
  intro r p q h
  exact h
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
