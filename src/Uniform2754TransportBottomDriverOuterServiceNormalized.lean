import Uniform2754TransportBottomDriverOuterServiceActual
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
variable {P X V : Type} [DecidableEq (X → V)] [DecidableEq P] [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
    (sel : X → P) (S : Finset (X → V)) (hs : Stable sel S)
    (mask : (X → V) → P → Prop) (ok : P → Finset (X → V))
    (coupled : ∀ r : P → X → V, (∀ p, r p ∈ S) → mask (diagonal sel r) = vector ok r)
    (k : P → Prop)
def sliceGood := S.filter (fun U => mask U = k)
include hs coupled
theorem maskRaw (f : (X → V) → ℚ) :
    ((replicas (P:=P) S).card:ℚ) * (∑ U ∈ sliceGood S mask k, f U) =
    (S.card:ℚ) * ∑ r ∈ band S ok k, f (diagonal sel r) := by
  rw [sliceGood,sum_filter,reassemble sel S hs (fun U => if mask U = k then f U else 0)]
  apply congrArg (fun x : ℚ => (S.card:ℚ) * x)
  rw [replicas,sum_filter,band,sum_filter,fiber,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : ∀ p, r p ∈ S
  · rw [if_pos h,coupled r h]
    by_cases hv : vector ok r = k <;> simp only [if_pos h,hv,if_true,if_false]
  simp only [if_neg h,ite_self]
theorem physicalMean (ne : S.Nonempty) (f : (X → V) → ℚ) :
    (∑ U ∈ sliceGood S mask k, f U) / (sliceGood S mask k).card =
      (∑ r ∈ band S ok k, f (diagonal sel r)) /
        (band S ok k).card := by
  have hp : (0:ℚ) < (replicas (P:=P) S).card := Nat.cast_pos.mpr (card_pos.mpr
    ⟨fun _ => ne.choose,by simp only [replicas,mem_filter,mem_univ,true_and]; exact fun _ => ne.choose_spec⟩)
  have hu : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have eq := maskRaw sel S hs mask ok coupled k (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  rw [←mul_div_mul_left _ _ hp.ne',maskRaw sel S hs mask ok coupled k,eq,mul_div_mul_left _ _ hu.ne']
#print axioms physicalMean
end Services
namespace Services
variable {sz : Sizes} (R : Table) (c : Common sz) (ss : Place → Spec sz) (k : Place → Prop)
def accepted := sliceGood (surroundings R) (actualMask c ss) k
def rows := band (surroundings R) (bits c ss) k
set_option backward.isDefEq.respectTransparency true
theorem physical (f : Table → ℚ) :
    (∑ U ∈ accepted R c ss k, f U) / (accepted R c ss k).card =
      (∑ r ∈ rows R c ss k, f (diagonal owner r)) / (rows R c ss k).card := by
  unfold accepted rows
  refine physicalMean (P:=Place) (X:=Cell) (V:=Menu.Answer) owner (surroundings R) ?_ (actualMask c ss) (bits c ss) ?_ k ?_ f
  · intro T hT r hr
    simp only [surroundings_mem] at hT
    simp only [replicas,mem_filter,mem_univ,true_and,surroundings_mem] at hr
    simp only [mem_product,replicas,mem_filter,mem_univ,true_and,surroundings_mem,transpose,diagonal]
    constructor
    · intro k hk
      exact hr (owner k) k hk
    intro p k hk
    split
    · exact hT k hk
    exact hr p k hk
  · intro r hr
    simp only [surroundings_mem] at hr
    exact mask_eq R r hr c ss
  refine ⟨R,?_⟩
  simp only [surroundings_mem]
  intros; trivial
#print axioms physical
end Services
namespace Services
open Search
private theorem winners_equal (l r : Winner)
    (eq : l.toAttempt.final = r.toAttempt.final)
    (same : l.chains = r.chains) (sel : l.selected = r.selected) :
    l.accepted = r.accepted := by
  have ext (x y : Accepted) (t : x.top = y.top) (lo : x.low = y.low)
      (ch : x.chosen = y.chosen) (q : x.quarters = y.quarters) (h : x.halves = y.halves) :
      x = y := by
    cases x; cases y
    congr 1
  exact ext _ _ (congrArg State.top eq) (congrArg State.low eq) sel
    (congrArg Chains.q same) (congrArg Chains.h same)


variable {U T : Table} {p : Place} {m : Width} {sk : Menu.Answer}
    {policy : Bottom.EnvironmentData → Calls.Request} {fuel : ℕ} {y : Cursor (Owner m) (Book m)}
theorem menus_same (eq : agreesAt p U T) (ext : ∀ k, ¬LocalKey k → U k = T k)
    (u : Success m p sk policy U fuel y) (v : Success m p sk policy T fuel y) :
    menusAt m p sk policy U fuel y u = menusAt m p sk policy T fuel y v := by
  let w := physicalLayout m p
  funext k
  apply winners_equal
  · exact (w.projected (Bottom.base sk U) U _ u.run k).trans
      (w.projected (Bottom.base sk T) T _ v.run k).symm
  · have hc : w.chains U (Bottom.base sk U) k = w.chains T (Bottom.base sk T) k := by
      rw [Bottom.base_eq sk U T ext]
      exact chain_eq eq m _ k
    exact hc
  · exact congrArg (fun e => Bottom.Active.pick m p e y.state k) (known_evidence policy U T ext)
#print axioms menus_same
end Services
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {U T : Table} {p : Place}
theorem reflexive (a : K → Accepted) : MatchSlots a a :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ _ => rfl⟩
theorem key_local (m : Width) (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (o : Output (Owner m)) :
    let w := physicalLayout m p
    let t := w.build a u
    positionOf (t.cell (original t) (w.read o)) (Uniform2754.Calls.Wire.widen p) := by
  intro w t
  cases o <;> refine .inl ⟨_,rfl,rfl⟩
theorem resolver_equal {B : Type} (m : Width) (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (v : Setup (Owner m) B) (eq : agreesAt p U T)
    (view : View (Owner m × Coord)) (q : Query) (ans : BitVec 256) :
    let w := physicalLayout m p
    resolver w a u (physicalDraw w a u U) view q ans =
      resolver w a v (physicalDraw w a v T) view q ans := by
  intro w
  rw [resolve_same w a a u v (reflexive a) (physicalDraw w a u U)]
  unfold resolver
  split
  · rename_i h
    have hr := h.choose_spec
    have key : (w.build a u).cell (original (w.build a u)) (w.read h.choose) =
        (w.build a v).cell (original (w.build a v)) (w.read h.choose) :=
      Fin.ext (mid_keys w a a u v (reflexive a) _ _ hr.1 hr.2.1)
    unfold stored physicalDraw
    rw [eq _ (key_local m a u h.choose),key]
  rfl
#print axioms resolver_equal
end Services

end Joint
end Outer
end
end Uniform2754.Compiler.Tape
