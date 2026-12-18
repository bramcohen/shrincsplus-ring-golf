import Uniform2754TransportBottomDriverReadout
import Alias29ColumnCache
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

abbrev Status := MState Salt Answer
inductive Ahead : Status → Status → Prop
  | same (x) : Ahead x x
  | new (x) : Ahead .untouched x
  | early (x g k) : Ahead (.hidden x) (.earlyHit x g k)
  | late (x g k) : Ahead (.hidden x) (.signedEarly x g k)
  | issue (x g) : Ahead (.hidden x) (.signedFresh x g)
  | upgrade (x g k) : Ahead (.earlyHit x g k) (.signedEarly x g k)
theorem Ahead.trans {x y z : Status} (a : Ahead x y) (b : Ahead y z) : Ahead x z := by
  cases a with
  | same => exact b
  | new => exact .new _
  | early => cases b <;> constructor
  | late | issue | upgrade => cases b <;> constructor
theorem Ahead.fixed {x y : Status} (a : Ahead x y) (h : x ≠ .untouched) :
    y ≠ .untouched ∧ y.hon = x.hon := by
  cases a <;> simp_all only [MState.hon, ne_eq, not_false_eq_true, and_self, true_and,
    reduceCtorEq, not_true_eq_false]
structure Later (b c : CoreState) : Prop where
  mst : ∀ m, Ahead (b.mst m) (c.mst m)
  cache : ∀ x g, b.cache x = some g → c.cache x = some g
theorem Later.refl (b : CoreState) : Later b b := ⟨fun _ => .same _,fun _ _ h => h⟩
theorem Later.trans (a : Later b c) (d : Later c f) : Later b f :=
  ⟨fun m => (a.mst m).trans (d.mst m),fun x g h => d.cache x g (a.cache x g h)⟩

def Stored (b : CoreState) (r : Salt) (m : Message) (a : Option Answer) : Prop :=
  (b.mst m ≠ .untouched ∧ (b.mst m).hon ≠ some r ∧ b.cache (r,m) = some a) ∨
  (∃ g, (b.mst m).hon = some r ∧ (b.mst m).dig = some g ∧ a = some g)
def Issued (b : CoreState) (m : Message) (a : Option (Salt × Answer)) : Prop :=
  (b.mst m = .noHon ∧ a = none) ∨
  ∃ x g, (b.mst m = .signedFresh x g ∨ ∃ k, b.mst m = .signedEarly x g k) ∧ a = some (x,g)
theorem Later.stored (t : Later b f) {a} (h : Stored b r m a) :
    digestAt f r m = a := by
  unfold digestAt
  rcases h with ⟨e,u,j⟩ | ⟨g,i,j,rfl⟩
  · rw [(t.mst m).fixed e |>.2, if_neg u,t.cache _ _ j]; rfl
  have eq : (f.mst m).hon = some r ∧ (f.mst m).dig = some g := by
    generalize hb : b.mst m = y at i j
    have z := t.mst m
    rw [hb] at z
    generalize f.mst m = w at z ⊢
    cases z <;> simp_all only [MState.hon,MState.dig,reduceCtorEq,and_self]
  rw [if_pos eq.1,eq.2]
#print axioms Later.stored
end
end Uniform2754.Compiler.Channel.Live
