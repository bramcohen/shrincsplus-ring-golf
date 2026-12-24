import Uniform2754TransportBottomDriverOuterServiceClear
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
#print axioms on_menu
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
#print axioms reads
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
