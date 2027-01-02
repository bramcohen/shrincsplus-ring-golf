import Uniform2752NonceVisibleTests
import Uniform2752NonceVisibleDirect
import Uniform2752CoupledSchema

/-! See ReaderTapeReplacement2752.md. -/
namespace Uniform2754.Compiler.Tape.ReaderService.VisibleDesk
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed
open Channel Channel.Live
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

variable {sz : Sizes} {B I : Type} {n : ℕ}

namespace Copy

def withTape (c : Copy sz B n) (d : Tp n) : Copy sz B n :=
  { c with tape := d }

def ruleAt (c : Copy sz B n) (es : History sz) (q : Query) : Option Wd :=
  c.ordinary.rule es q emptyView

theorem run_before_tape (c : Copy sz B n) (d : Tp n) (j : ℕ)
    (same : ∀ i : Fin n, i.val < j → c.tape i = d i) :
    c.path j = (c.withTape d).path j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pre := ih (fun i hi => same i (Nat.lt_succ_of_lt hi))
    change (c.source.machine c.tree).step Desk.labels (c.path j) =
      ((c.withTape d).source.machine c.tree).step Desk.labels ((c.withTape d).path j)
    rw [pre]
    have len := len_le (c.withTape d).source c.tree Desk.labels j
    obtain ⟨g,s,a⟩ := uses_schema (n := n) c.ordinary c.tape d
      ((c.withTape d).path j).1.2 (fun i hi => same i (by omega))
    exact step_agree c.tree Desk.labels _ _ _ g s a

theorem fresh_with_fallback (c : Copy sz B n) {es : History sz} {q : Query}
    (fresh : c.Fresh es q) (w : Wd) :
    ∃ d : Tp n, (c.withTape d).Fresh es q ∧ tapeAt d es = w := by
  obtain ⟨miss,j,lt,k,rel,run⟩ := fresh
  have alive : live (c.path j) := by
    rw [run]
    intro b stopped
    contradiction
  have len : es.length = j := by
    simpa only [run] using len_eq c.source c.tree Desk.labels j alive
  let d := Function.update c.tape ⟨j,lt⟩ w
  have before := c.run_before_tape d j fun i hi => by
    have different : i ≠ (⟨j,lt⟩ : Fin n) := fun e =>
      (Nat.ne_of_lt hi) (congrArg Fin.val e)
    simp only [d, Function.update_of_ne different]
  have hlen : es.length < n := by omega
  have index : (⟨es.length,hlen⟩ : Fin n) = ⟨j,lt⟩ := Fin.ext len
  refine ⟨d,⟨miss,j,lt,k,rel,before.symm.trans run⟩,?_⟩
  simp only [tapeAt, dif_pos hlen, index, d, Function.update_self]

end Copy

def AllTapes (C : I → Copy sz B n) : Prop :=
  ∀ i d, ∃ j, C j = (C i).withTape d

theorem allTapes_full (C : I → Copy sz B n) :
    AllTapes (fun z : I × Tp n => (C z.1).withTape z.2) := by
  rintro ⟨i,_⟩ d
  exact ⟨(i,d),rfl⟩

def OptionalWordAt (C : I → Copy sz B n) (b : B) (E : List (Entry sz))
    (q : Query) (a : Option Wd) : Prop :=
  frame q = none ∧ q ≠ padding ∧ ∃ i es, (C i).Fresh es q ∧
    (C i).tag = b ∧ (C i).entries es = E ∧ (C i).ruleAt es q = a

private theorem wordAt_of_optional (C : I → Copy sz B n) (full : AllTapes C)
    {b : B} {E : List (Entry sz)} {q : Query} {a : Option Wd}
    (seen : OptionalWordAt C b E q a) (w : Wd) : WordAt C b E q w (a.getD w) := by
  obtain ⟨fr,np,i,es,hit,tag,entries,rfl⟩ := seen
  obtain ⟨d,fresh,tape⟩ := (C i).fresh_with_fallback hit w
  obtain ⟨j,same⟩ := full i d
  refine ⟨fr,np,j,es,?_,?_,?_,?_,?_⟩
  · rw [same]
    exact fresh
  · rw [same]
    exact tag
  · rw [same]
    exact entries
  · rw [same]
    exact tape
  · rw [same]
    change ((C i).ruleAt es q).getD (tapeAt d es) = ((C i).ruleAt es q).getD w
    rw [tape]

private theorem getD_two {a b : Option Wd} (z : a.getD 0 = b.getD 0)
    (o : a.getD 1 = b.getD 1) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some w => exact ((by decide : (0 : Wd) ≠ 1) (z.trans o.symm)).elim
  | some v =>
    cases b with
    | none => exact ((by decide : (0 : Wd) ≠ 1) (z.symm.trans o)).elim
    | some w => exact congrArg some (show v = w from z)

theorem words_of_optional (C : I → Copy sz B n)
    (b : B) (E : List (Entry sz)) (q : Query)
    (unique : UniqueAt (OptionalWordAt C b E q)) : Compatible (WordAt C b E q) := by
  obtain ⟨a,works⟩ := (unique_iff _ none).mp unique
  apply (compatible_iff _).mpr
  refine ⟨a,?_⟩
  rintro d y ⟨fr,np,i,es,fresh,tag,entries,tape,answer⟩
  have eq := works ((C i).ruleAt es q) ⟨fr,np,i,es,fresh,tag,entries,rfl⟩
  rw [eq, ← tape]
  exact answer

theorem words_iff_optional (C : I → Copy sz B n) (full : AllTapes C)
    (b : B) (E : List (Entry sz)) (q : Query) :
    Compatible (WordAt C b E q) ↔ UniqueAt (OptionalWordAt C b E q) := by
  constructor
  · intro compatible
    obtain ⟨a,works⟩ := (compatible_iff _).mp compatible
    have agrees (r : Option Wd) (seen : OptionalWordAt C b E q r) : a = r :=
      getD_two (works 0 _ (wordAt_of_optional C full seen 0))
        (works 1 _ (wordAt_of_optional C full seen 1))
    intro r s hr hs
    exact (agrees r hr).symm.trans (agrees s hs)
  · exact words_of_optional C b E q

#print axioms Copy.run_before_tape
#print axioms Copy.fresh_with_fallback
#print axioms allTapes_full
#print axioms words_of_optional
#print axioms words_iff_optional
end
end Uniform2754.Compiler.Tape.ReaderService.VisibleDesk

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open CappedWriter (size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (Bank)
open ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D] {B I : Type} {Q : ℕ}

theorem paidCopiesAllTapes (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (xs : I → PaidCopy (Member F T a D R) B (Q - 6)) :
    AllTapes (fun z : I × Tp (Q - 6) => paidCopy d hb Q { xs z.1 with suffix := z.2 }) := by
  rintro ⟨i,_⟩ tape
  exact ⟨(i,tape),rfl⟩

#print axioms paidCopiesAllTapes
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
