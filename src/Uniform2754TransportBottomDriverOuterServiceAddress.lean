import Uniform2754TransportBottomDriverOuterServiceRestrict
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
open Uniform2754.Calls
def positionOf (k : Cell) (p : Position) : Prop :=
  (∃ r : Wire.Ring, r.packet = k.val ∧ r.p = p) ∨
    (∃ r : Wire.Root, r.packet = k.val ∧ r.p = p)
theorem unique {k : Cell} {p q : Position} (u : positionOf k p) (v : positionOf k q) :
    p = q := by
  rcases u with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩ <;> rcases v with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
  · exact congrArg Wire.Ring.p (Wire.Ring.unique (hr.trans hs.symm))
  · exact (Wire.separate r s (hr.trans hs.symm)).elim
  · exact (Wire.separate s r (hs.trans hr.symm)).elim
  exact congrArg Wire.Root.p (Wire.Root.unique (hr.trans hs.symm))
def owner (k : Cell) : Place :=
  if h : ∃ p, positionOf k (Wire.widen p) then h.choose else 0
theorem owner_eq {k : Cell} {p : Place} (u : positionOf k (Wire.widen p)) : owner k = p := by
  have h : ∃ p, positionOf k (Wire.widen p) := ⟨p,u⟩
  rw [owner,dif_pos h]
  have he := congrArg Fin.val (unique h.choose_spec u)
  exact Fin.ext he
def readAll (r : Place → Table) (k : Cell) := r (owner k) k
def agreesAt (p : Place) (U T : Table) :=
  ∀ k, positionOf k (Wire.widen p) → U k = T k
theorem read_local (r : Place → Table) (p : Place) :
    agreesAt p (readAll r) (r p) := by
  intro k h
  rw [readAll,owner_eq h]
theorem shared {R : Table} {r : Place → Table}
    (h : ∀ p, r p ∈ surroundings R) (p : Place) :
    ∀ k, ¬LocalKey k → readAll r k = r p k := by
  intro k hk
  simp only [surroundings_mem] at h
  exact (h (owner k) k hk).trans (h p k hk).symm
#print axioms read_local
#print axioms shared
theorem loaded {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (R b : Table) (k : Place → Prop) :
    let g := family c ss d
    let ok := bits c ss
    let S := band (surroundings R) ok k
    (∑ r ∈ S, Adaptive.loss ok g b d r) / S.card ≤
      (∑ r ∈ S, ∑ i, Adaptive.price ok g b d r i) / S.card := by
  refine Adaptive.exterior (bits c ss) (family c ss d) b d R k (fitting c ss d) ?_ ?_
  · intro r _
    exact ⟨_,Adaptive.synchronized (bits c ss) (family c ss d) b d r (Run.history (commonRun c ss d r) n)
      (fun p _ y h => Run.same (supplied c ss d r b p y h))⟩
  intro r p q h
  exact h
#print axioms loaded
end Services
namespace Services
open Uniform2754.Calls
variable {U T : Table} {p : Place} (loc : agreesAt p U T) (m : Width) (b : Base)
include loc
theorem raw_eq (r : Wire.Ring) (h : r.p = Wire.widen p) : raw U r = raw T r :=
  congrArg Menu.label (loc ⟨r.packet,r.bound⟩ (.inl ⟨r,rfl,h⟩))
theorem root_eq (r : Wire.Root) (h : r.p = Wire.widen p) :
    truncate (Menu.label (U ⟨r.packet,r.bound⟩)) = truncate (Menu.label (T ⟨r.packet,r.bound⟩)) :=
  congrArg (fun z => truncate (Menu.label z)) (loc ⟨r.packet,r.bound⟩ (.inr ⟨r,rfl,h⟩))
theorem steps_eq (j i) :
    steps U (Wire.widen p) j i = steps T (Wire.widen p) j i := by
  funext d v
  unfold steps
  split
  · exact raw_eq loc _ rfl
  rfl
theorem q_eq (k : Owner m) (r s : Bool) :
    (physicalLayout m p).qchain U b k r s = (physicalLayout m p).qchain T b k r s := by
  unfold qchain
  simp only [physicalLayout,steps_eq loc]
  apply congrArg (fun f => Chain.mk f _)
  funext i
  exact raw_eq loc _ rfl
theorem h_eq (k : Owner m) (r : Bool) :
    (physicalLayout m p).hchain U b k r = (physicalLayout m p).hchain T b k r := by
  unfold hchain
  simp only [q_eq loc]
  simp only [physicalLayout,steps_eq loc]
  apply congrArg (fun f => Chain.mk f _)
  funext i
  exact raw_eq loc _ rfl
theorem chain_eq (k : Owner m) :
    (physicalLayout m p).chains U b k = (physicalLayout m p).chains T b k := by
  unfold chains
  rw [show (physicalLayout m p).qchain U b k = (physicalLayout m p).qchain T b k from
      funext fun r => funext fun s => q_eq loc m b k r s,
      show (physicalLayout m p).hchain U b k = (physicalLayout m p).hchain T b k from funext fun r => h_eq loc m b k r]
theorem del_eq (k : Owner m) (v : Menu.Half × Menu.Half) :
    (physicalLayout m p).delivered b U k v = (physicalLayout m p).delivered b T k v := by
  unfold delivered
  simp only [h_eq loc]
  exact root_eq loc _ rfl
theorem ret_eq (k : Owner m) (e : Search.Event) :
    (physicalLayout m p).returned b U k e = (physicalLayout m p).returned b T k e := by
  cases e <;> simp only [returned,del_eq loc]
#print axioms ret_eq
end Services
namespace Services
variable {P X V : Type} [DecidableEq P] (select : X → P)
def diagonal (r : P → X → V) (x : X) := r (select x) x
def transpose (z : (X → V) × (P → X → V)) : (X → V) × (P → X → V) :=
  (diagonal select z.2,fun p x => if select x = p then z.1 x else z.2 p x)
theorem inverse : Function.Involutive (transpose (V:=V) select) := by
  rintro ⟨T,r⟩
  apply Prod.ext
  · funext x; simp only [transpose,diagonal,if_true]
  funext p x
  by_cases e : select x = p <;> simp only [transpose,diagonal,e,if_true,if_false]
variable [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
def replicas (S : Finset (X → V)) : Finset (P → X → V) :=
  univ.filter fun r => ∀ p, r p ∈ S
def Stable (S : Finset (X → V)) : Prop :=
  ∀ T ∈ S, ∀ r ∈ replicas (P:=P) S,
    transpose select (T,r) ∈ S ×ˢ (replicas S)
theorem reassemble (S : Finset (X → V)) (stable : Stable select S)
    (f : (X → V) → ℚ) :
    ((replicas (P:=P) S).card:ℚ) * (∑ T ∈ S, f T) =
      (S.card:ℚ) * (∑ r ∈ replicas S, f (diagonal select r)) := by
  let B := S ×ˢ (replicas (P:=P) S)
  have mem (z) (hz : z ∈ B) : transpose select z ∈ B :=
    stable z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2
  have eq : (∑ z ∈ B, f z.1) = ∑ z ∈ B, f (diagonal select z.2) := by
    refine sum_bij (fun z _ => transpose select z) mem (fun _ _ _ _ h => (inverse select).injective h)
      (fun z h => ⟨_,mem z h,inverse select z⟩) ?_
    intro z _
    exact congrArg (fun v : (X → V) × (P → X → V) => f v.1) (inverse select z).symm
  unfold B at eq
  simpa only [sum_product,sum_const,nsmul_eq_mul,←mul_sum] using eq
#print axioms reassemble
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
