import Uniform2754TransportBottomDriverOuterServiceOpen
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (V : Table)
structure Coupled : Prop where
  fixed : ∀ k, (∀ i, (assignment c ss U n).key d i ≠ some k) → V k = U k
  copied : ∀ i k, (assignment c ss U n).key d i = some k → V k = d i
theorem Coupled.preserved (g : Coupled c ss U d V) : kept c ss U V n :=
  fun k h => g.fixed k (h d)
theorem copied_row (coupled : Coupled c ss U d V) (p : Place)
    (y : (row c ss U d p).Outcome) (h : (row c ss U d p).actual U (ss p).fuel y) :
    let z := row c ss U d p
    let a := z.menus U y h
    let u := z.study U y h
    let b := z.cfg U y h
    Installed z.layout a u (physicalDraw z.layout a u U) b.1
      (compile z.pg z.adv z.tp b.2) d V := by
  intro z a u b i k key
  let w := z.layout
  let dr := physicalDraw w a u U
  let pg := compile z.pg z.adv z.tp b.2
  let s := walk w a u dr b.1 pg (gate w) d i.val
  change atStep w a u (gate w) (vacant w a u) s = some k at key
  unfold atStep at key
  cases e : observation w a u (gate w) s with
  | none => rw [e] at key; contradiction
  | some q =>
    rw [e,sb] at key
    obtain ⟨one,vac⟩ := (eligible_iff _ _ _).mp key
    obtain ⟨ask,used⟩ := observed _ _ _ _ q e

    have meet : Run.Meets (Adaptive.machineView d z U y h) (answers c ss d U) n :=
      serves c (ss p) p U d (panel c ss U d) rfl y h
    have hp : (answers c ss d U).peek i.val = some q := (Run.peek_eq meet i).symm.trans ask
    apply coupled.copied i k
    change ((answers c ss d U).peek i.val).bind (slot c ss U) = some k
    rw [hp,sb,slot_iff]
    exact ⟨one,p,y,h,used,vac⟩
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
variable {sz : Sizes} {n : ℕ} {m : Width} {p : Place}
    {A : Type} {K : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A) (U V : Table)
    (H : Hash)
theorem answered (safe : AgreesOff (physicalLayout m p) U (patch U V p) a u)
    (ht : (physicalLayout m p).FromTable a u U)
    (q : Query) (consistent : ∀ k : Menu.Transport.Cell, addr q = k.val → H q = BitVec.ofFin (V k))
    (r : Owner m × Coord → Bool) (hr : Forward r)
    (clear : let w := physicalLayout m p; Clears w a u (original (w.build a u)) q r)
    (other : BitVec 256)
    (unseen : let w := physicalLayout m p; (∀ o, ¬Matches w a u (original (w.build a u)) q o) → other = H q) :
    let w := physicalLayout m p
    resolver w a u (physicalDraw w a u U) (PublicRun.visible (original (w.build a u)) r) q other = H q := by
  intro w
  rw [resolver,available_eq]
  split
  · rename_i e
    have seen := e.choose_spec
    have cl : ∀ j, chosen a j = e.choose → r j = true := by
      intro j hj
      rw [← hj] at seen
      exact hr j (w.clear_inputs a u r j seen.2.1 seen.2.2.1)
    rw [recognized_iff] at seen
    have sv := w.saved_answer a u U ht seen.1
    have he := safe _ (fun h => h.2 _ (.inl ⟨e.choose,seen.1,rfl⟩) rfl)
    rw [patch,if_pos (owner_eq (key_local m a u e.choose))] at he
    rw [stored,supplied_eq w a u r _ cl,physicalDraw,←sv,Layout.answer,fill_eq]
    rw [consistent ((w.build a u).cell (original (w.build a u)) (w.read e.choose)) seen.2.2.2.symm,he]
  · rename_i none
    exact unseen (fun o ho => none ⟨o,clear o ho⟩)
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} {m : Width} {p : Place}
    {A : Type} (a : Owner m → Accepted) (u : Setup (Owner m) A) (U : Table)
    (s : Service sz (Owner m × Coord)) (d : Tape n)
    (choice : Route sz) (fallback : Replies sz) (parts : Panel sz)
theorem reproduced (included : parts p = some (portion m p a u U s d)) (t : Raw sz Bool)
    (j : ℕ) (hj : j ≤ n) :
    (actual m p a u U s d choice fallback parts t).state j =
    ((joined fallback choice parts).driver t).state j := by
  let w := physicalLayout m p
  let x := original (w.build a u)
  let g := installed m p a u U s d choice fallback parts
  let l := actual m p a u U s d choice fallback parts t
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [Run.next,Run.next,←ih (by omega)]
    apply Run.next_eq
    have hlen : (l.state i).2.length < n := lt_of_le_of_lt (current g t x i).1 hj
    have eq : l.view i = grantView s.grant (l.state i) x :=
      revealed w a u (physicalDraw w a u U) (taped (suppliedService m p s choice fallback parts)
        (gate w) d) t x i
    unfold l at eq
    rw [eq]
    exact stepAt m p a u U s d choice fallback parts included _ hlen _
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
variable {n : ℕ} (z : Config) (U : Table) (d : Tape n) (y : z.Outcome)
    (h : z.actual U z.fuel y)
theorem clear_at (quiet : ¬1 ≤ z.guesses d U) (i : Fin n) (q : Query)
    (cont : BitVec 256 → Raw z.sz Bool) (es : History z.sz) :
    let w := z.layout
    let a := z.menus U y h
    let u := z.study U y h
    let x := original (w.build a u)
    let drv := Adaptive.machineView d z U y h
    drv.state i.val = (.ask q cont,es) →
    Clears w a u x q (publicSet (z.cfg U y h).1.grant es) := by
  intro w a u x drv e
  let f := z.cfg U y h
  let draw := physicalDraw w a u U
  let t := compile z.pg z.adv z.tp f.2
  let act := z.tests d U y h draw i
  have hv : (act.view x).1 = publicSet f.1.grant es := by
    have he : (act.view x).1 = publicSet f.1.grant (drv.state i.val).2 :=
      released w a u draw (taped f.1 (gate w) d) t x i.val
    rw [he,e]
  have ha : (act.view x).2 = addr q := by
    change request (drv.state i.val) = addr q
    rw [e]
    rfl
  intro o ho
  rw [recognized_iff]
  refine ⟨ho.1,ho.2.1,?_,ho.2.2.symm⟩
  cases ht : w.firstMissing a u (publicSet f.1.grant es) (w.read o) with
  | none => rfl
  | some j =>
    exfalso
    apply quiet
    rw [z.guess_eq d U y h]
    have clash : Action.Clash w act a u x := ⟨o,ho.1,ha.trans ho.2.2,by rw [hv,ht];rfl⟩
    exact Action.single w (w.build a u).excluded (dummy z.m) (z.tests d U y h draw) _ i
      (Action.clash_hit w (dummy z.m) _ a u _ (admitted _) clash)
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem recreate (p : Place) (y : (row c ss U d p).Outcome)
    (h : (row c ss U d p).actual U (ss p).fuel y) (j : ℕ) (hj : j ≤ n) :
    (Adaptive.machineView d (row c ss U d p) U y h).state j = snapshot c ss U d j := by
  let z := core c (ss p) p
  exact reproduced (p:=p) (z.menus U y h) (z.study U y h) U (z.cfg U y h).1 d
    c.choice c.fallback (panel c ss U d) (recorded c (ss p) p U d y h) c.tree j hj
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

/-- Only active selected reads use the service table. OutsideOK covers the rest. -/
def MenuConsistent (H : Hash) (V : Table) : Prop :=
  ∀ p, actualMask c ss V p → ∀ q, selectedRegion (physicalLayout (ss p).m p) q →
    ∀ k : Menu.Transport.Cell, addr q = k.val → H q = BitVec.ofFin (V k)

variable (V : Table) (H : Hash) (cp : Coupled c ss U d V) (ok : MenuConsistent c ss H V)
  (i : Fin n) (q : Query) (t : BitVec 256 → Raw sz Bool) (es : History sz)
  (eq : snapshot c ss U d i.val = (.ask q t,es)) (fresh : cached q es = none)
include cp ok eq fresh
theorem on_menu (p : Place) (y : (row c ss U d p).Outcome)
    (h : (row c ss U d p).actual U (ss p).fuel y)
    (use : selectedRegion (physicalLayout (ss p).m p) q)
    (quiet : ¬1 ≤ (row c ss U d p).guesses d U) :
    (response c ss U d).read es q = H q := by
  let z := core c (ss p) p
  let a := z.menus U y h
  let u := z.study U y h
  let s := (z.cfg U y h).1
  have clear := clear_at (row c ss U d p) U d y h quiet i q t es
    ((recreate c ss U d p y h i.val i.isLt.le).trans eq)
  have now : es.length = i.val := by
    have e : Compiler.Tape.Active (snapshot c ss U d i.val).1 → (snapshot c ss U d i.val).2.length = i.val :=
      (current (response c ss U d).plain c.tree Empty.elim i.val).2
    rw [eq] at e
    exact e trivial

  have lt : es.length < n := now.symm ▸ i.isLt
  have atTime : (⟨es.length,lt⟩ : Fin n) = i := Fin.ext now
  have e : panel c ss U d p = some (portion (ss p).m p a u U s d) := recorded c (ss p) p U d y h
  simp only [response,joined,located _ _ _ use,e,sb,portion,if_pos use,dif_pos lt,atTime,Option.getD_some]
  have safe := patch_safe c ss U V (Coupled.preserved c ss U d V cp) p y h
  have ht : z.layout.FromTable a u U := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  -- `active` is passed as a tactic block: elaborating a hypothesis of type
  -- `actualMask c ss V p` as a term makes `whnf` enumerate the finset of tables.
  have agree := ok p (by
    rw [patch_mask c ss U V (Coupled.preserved c ss U d V cp)]
    simp only [actualMask,bits,Config.good,successes,mem_filter,mem_univ,true_and]
    exact ⟨y,h⟩) q use
  apply answered a u U V H safe ht q agree _ (public_forward s.grant es) clear
  intro _ off
  obtain ⟨k,hk,hv⟩ := empty_key z.layout a u q use off
  have key : (assignment c ss U n).key d i = some k := by
    change tick c ss U d (slot c ss U) i = some k
    rw [tick,eq]
    simp only [Run.askAt,fresh,if_true,sb]
    exact (slot_iff c ss U q k).mpr ⟨hk,p,y,h,use,hv⟩
  have addrEq : addr q = k.val := by
    unfold one at hk
    split at hk
    · exact congrArg Fin.val (Option.some.inj hk)
    contradiction
  rw [agree k addrEq,cp.copied i k key]
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

def inside (q : Query) : Prop :=
  ∃ p, (∃ y, (core c (ss p) p).actual U (ss p).fuel y) ∧ selectedRegion (physicalLayout (ss p).m p) q
theorem fallback_read (es : History sz) (q : Query) (out : ¬inside c ss U q) :
    (response c ss U d).read es q = c.fallback.read es q := by
  simp only [response,joined,panel,assemble,entry]
  split
  · rename_i h
    have off : ¬selectedRegion (physicalLayout (ss (locate q)).m (locate q)) q :=
      fun e => out ⟨_,h,e⟩
    simp only [sb,readout,portion,if_neg off]
    rfl
  rfl
def quiet (b : Table) := loss c ss d b U ≠ 1
theorem quiet_row (b : Table) (calm : quiet c ss U d b) (p : Place) (y : (row c ss U d p).Outcome)
    (h : (row c ss U d p).actual U (ss p).fuel y) :
    ¬1 ≤ (row c ss U d p).guesses d U := by
  intro paid
  apply calm
  rw [loss,Adaptive.loss,if_pos]
  refine ⟨p,?_,?_⟩
  · simp only [bits,Config.good,successes,mem_filter,mem_univ,true_and]
    exact ⟨y,h⟩
  rw [freeze]
  exact paid

theorem reads (b : Table) (calm : quiet c ss U d b) (V : Table) (H : Hash)
    (cp : Coupled c ss U d V) (ok : MenuConsistent c ss H V)
    (i : Fin n) (q : Query) (t : BitVec 256 → Raw sz Bool) (es : History sz)
    (eq : snapshot c ss U d i.val = (.ask q t,es)) (fresh : cached q es = none)
    (outside : ¬inside c ss U q → c.fallback.read es q = H q) :
    (response c ss U d).read es q = H q := by
  by_cases e : inside c ss U q
  · obtain ⟨p,⟨y,h⟩,use⟩ := e
    exact on_menu c ss U d V H cp ok i q t es eq fresh p y h use (quiet_row c ss U d b calm p y h)
  exact (fallback_read c ss U d es q e).trans (outside e)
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
variable {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (H : Hash)
    (z : Replies sz) (s : Session sz)
theorem aligned (saved : ∀ q v, cached q s.2 = some v → v = H q)
    (read : ∀ q t es, s = (.ask q t,es) → cached q es = none → z.read es q = H q)
    (sign : ∀ m t es, s = (.sign m t,es) → z.sign es m = evalWithAnswerFn H (pg .sign (sk,m)))
    (x : View Empty) :
    z.plain.next s x = honest pg sk H s := by
  rcases s with ⟨p,es⟩
  cases p with
  | done => rfl
  | sign m t =>
    simp only [Service.next,Replies.plain,honest,sign m t es rfl]
  | ask q t =>
    have e : (cached q es).getD (z.read es q) = H q := by
      cases h : cached q es with
      | some v => exact saved q v h
      | none => exact read q t es rfl h
    simp only [Service.next,Replies.plain,honest,e]
end Services
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (sk : SecretKey) (H : Hash)
def played (j : ℕ) := (Compiler.real c.pg sk H (response c ss U d).plain c.tree j).1
structure OutsideOK : Prop where
  read : ∀ (i : Fin n), snapshot c ss U d i.val = played c ss U d sk H i.val →
    ∀ q t es, snapshot c ss U d i.val = (.ask q t,es) → cached q es = none →
      ¬inside c ss U q → c.fallback.read es q = H q
  sign : ∀ (i : Fin n), snapshot c ss U d i.val = played c ss U d sk H i.val →
    ∀ m t es, snapshot c ss U d i.val = (.sign m t,es) →
      (response c ss U d).sign es m = evalWithAnswerFn H (c.pg .sign (sk,m))
theorem play_next (j : ℕ) :
    played c ss U d sk H (j+1) = honest c.pg sk H (played c ss U d sk H j) := by
  unfold played Compiler.real
  rw [Compiler.walk_step]
  rfl
theorem replay_all (b V : Table) (cp : Coupled c ss U d V) (ok : MenuConsistent c ss H V)
    (calm : quiet c ss U d b) (ext : OutsideOK c ss U d sk H) (j : ℕ) (le : j ≤ n) :
    snapshot c ss U d j = played c ss U d sk H j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := ih (by omega)
    rw [play_next,←e]
    apply aligned c.pg sk H (response c ss U d) (snapshot c ss U d j) _ _ _ ((answers c ss d U).view j)
    · rw [e]
      exact cache_true c.pg sk H (response c ss U d).plain c.tree j
    · intro q t es h fresh
      exact reads c ss U d b calm V H cp ok ⟨j,le⟩ q t es h fresh (ext.read ⟨j,le⟩ e q t es h fresh)
    exact ext.sign ⟨j,le⟩ e
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
