import Uniform2754TransportBottomDriverOuterServiceAddress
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
variable (R : Table)
theorem stable : Stable owner (surroundings R) := by
  intro T hT r hr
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
variable (r : Place → Table) (h : ∀ p k, ¬LocalKey k → r p k = R k)
    (m : Width) (p : Place) (sk : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
include h in
theorem actual_iff (y : Cursor (Owner m) (Book m)) :
    Success m p sk policy (readAll r) fuel y ↔ Success m p sk policy (r p) fuel y := by
  have ext (k) (hk : ¬LocalKey k) : readAll r k = r p k :=
    (h (owner k) k hk).trans (h p k hk).symm
  have pre := known_evidence policy (readAll r) (r p) ext
  have up := Bottom.known_upper (readAll r) (r p) ext
  have pol : policy (Bottom.preassigned (readAll r)) = policy (Bottom.preassigned (r p)) :=
    Bottom.known_use policy (readAll r) (r p) ext
  have base := Bottom.base_eq sk (readAll r) (r p) ext
  unfold Success
  rw [pre,up,pol,base]
  rw [(physicalLayout m p).drive_ext (Bottom.base sk (r p)) (Bottom.base sk (r p)) (r p)
    (control m p (evidence policy (r p))) (readAll r) (chain_eq (read_local r p) m _)
    (ret_eq (read_local r p) m _)]
#print axioms actual_iff
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz)
def actualMask (U : Table) (i : Place) : Prop := U ∈ bits c ss i
include h in
theorem mask_eq : actualMask c ss (readAll r) = vector (bits c ss) r := by
  funext i
  apply propext
  simp only [actualMask,vector,bits,Config.good,core,successes,mem_filter,mem_univ,true_and]
  exact exists_congr (fun y => actual_iff R r h _ i _ _ _ y)
#print axioms mask_eq
end Services
namespace Services
variable {P X V : Type} [DecidableEq P] [DecidableEq X] [Fintype P] [Fintype X] [Fintype V]
    (sel : X → P) (S : Finset (X → V)) (hs : Stable sel S)
    (mask : (X → V) → P → Prop) (ok : P → Finset (X → V))
    (coupled : ∀ r : P → X → V, (∀ p, r p ∈ S) → mask (diagonal sel r) = vector ok r)
    (k : P → Prop)
def sliceOf := S.filter (fun U => mask U = k)
include hs coupled
theorem masked (f : (X → V) → ℚ) :
    ((replicas (P:=P) S).card:ℚ) * (∑ U ∈ sliceOf S mask k, f U) =
    (S.card:ℚ) * ∑ r ∈ band S ok k, f (diagonal sel r) := by
  rw [sliceOf,sum_filter,reassemble sel S hs (fun U => if mask U = k then f U else 0)]
  apply congrArg (fun x : ℚ => (S.card:ℚ) * x)
  rw [replicas,sum_filter,band,sum_filter,fiber,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases h : ∀ p, r p ∈ S
  · rw [if_pos h,coupled r h]
    by_cases hv : vector ok r = k <;> simp only [if_pos h,hv,if_true,if_false]
  simp only [if_neg h,ite_self]
theorem normalized (ne : S.Nonempty) (f : (X → V) → ℚ) :
    (∑ U ∈ sliceOf S mask k, f U) / (sliceOf S mask k).card =
      (∑ r ∈ band S ok k, f (diagonal sel r)) /
        (band S ok k).card := by
  have hp : (0:ℚ) < (replicas (P:=P) S).card := Nat.cast_pos.mpr (card_pos.mpr
    ⟨fun _ => ne.choose,mem_filter.mpr ⟨mem_univ _,fun _ => ne.choose_spec⟩⟩)
  have hu : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have eq := masked sel S hs mask ok coupled k (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  rw [←mul_div_mul_left _ _ hp.ne',masked sel S hs mask ok coupled k,eq,mul_div_mul_left _ _ hu.ne']
#print axioms normalized
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
