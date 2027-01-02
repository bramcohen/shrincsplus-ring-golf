import Uniform2754TransportBottomDriverOuterPositionTick
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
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
open Uniform2754.Calls.Wire (widen)
def site : Read Unit → Position
  | .quarter p _ _ | .half p _ _ _ | .unary p _ _ _ _ | .owner p _ _ _ => p
def locus (n : ℕ) := site (place (RequestView.parse n))
theorem positioned (m : Width) (p : Place) (E : Owner m × Coord → Finset Label)
    (r : Owner m × Coord → Bool) (n : ℕ)
    (h : ((physicalLayout m p).firstOperand E r n).isSome) :
    locus n = widen p := by
  obtain ⟨o,_,eq⟩ := points (physicalLayout m p) E r (RequestView.parse n) h
  unfold locus
  rw [eq]
  cases o <;> rfl
variable {Q : ℕ} (z : Charge Q)
def targets (T : Table) (out : Cursor (Owner z.m) (Book z.m))
    (h : Success z.m z.pos z.key z.policy T z.fuel out)
    (draw : Output (Owner z.m) → Label → Extra) :=
  let w := physicalLayout z.m z.pos
  let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
  let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
  let t := w.build a u
  let cfg := z.setup (evidence z.policy T) out t.excluded
  let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
  let p := fun i : Fin (Q-2) => run.action i.val
  fun i => ((p i).view (original t)).2

def target (T : Table) : Fin (Q-2) → ℕ :=
  if r : ∃ out, Success z.m z.pos z.key z.policy T z.fuel out then
    let w := physicalLayout z.m z.pos
    let a := menusAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec
    let u := studyAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec z.again z.fs
    targets z T r.choose r.choose_spec (physicalDraw w a u T)
  else fun _ => 2^512


theorem paying_at (T : Table) (i : Fin (Q-2)) (h : paying z T i) :
    locus (target z T i) = widen z.pos := by
  unfold paying at h
  unfold target
  split at h
  · rename_i hp
    rw [dif_pos hp]
    unfold ticks Action.live at h
    exact positioned z.m z.pos _ _ _ h
  contradiction
#print axioms paying_at
end Joint
end Outer
end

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
section
variable {P : Type} [Fintype P] {n : ℕ}
theorem one_per_tick (fee : ℚ) (active : P → Fin n → Prop)
    (unique : ∀ p q i, active p i → active q i → p = q) (price : Fin n → ℚ)
    (free : ∀ i, 0 ≤ price i) (paid : ∀ p i, active p i → fee ≤ price i) :
    (∑ p, ∑ i, if active p i then fee else 0) ≤ ∑ i, price i := by
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  by_cases hp : ∃ p, active p i
  · obtain ⟨p,hp⟩ := hp
    rw [sum_eq_single p,if_pos hp]
    · exact paid p i hp
    · intro q _ ne
      exact if_neg (fun h => ne (unique q p i h hp))
    simp
  push Not at hp
  simp only [if_neg (hp _),sum_const_zero]
  exact free i
variable [DecidableEq P] {Q : ℕ} (ok : P → Finset Table) (z : P → (P → Table) → Charge Q)
    (blank : Table) (r : P → Table)
def owes (p : P) (i : Fin (Q-2)) :=
  r p ∈ ok p ∧ paying (fixed z blank p r) (r p) i
theorem local_tally (p : P) :
    localBill ok z blank p r = ∑ i, if owes ok z blank r p i then Probe.ceiling else 0 := by
  unfold localBill
  by_cases h : r p ∈ ok p
  · rw [if_pos h,tally]
    simp only [owes,h,true_and]
  simp [owes,h]
def Coherent : Prop :=
  ∀ p q i, owes ok z blank r p i → owes ok z blank r q i →
    target (fixed z blank p r) (r p) i = target (fixed z blank q r) (r q) i
theorem unique_tick
    (distinct : Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : Coherent ok z blank r)
    (p q : P) (i : Fin (Q-2)) (hp : owes ok z blank r p i) (hq : owes ok z blank r q i) :
    p = q := by
  have h := (paying_at _ _ _ hp.2).symm.trans
    ((congrArg locus (agree p q i hp hq)).trans (paying_at _ _ _ hq.2))
  apply distinct
  have he := congrArg Fin.val h
  exact Fin.ext he
#print axioms unique_tick
theorem position_bound (k : P → Prop) (aligned : Aligned ok z)
    (event : (P → Table) → ℚ) (price : (P → Table) → Fin (Q-2) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, localCost ok z blank p r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r)
    (free : ∀ r i, 0 ≤ price r i)
    (paid : ∀ r p i, owes ok z blank r p i → Probe.ceiling ≤ price r i) :
    (counting (P → Table)).ev (only ok k event) ≤
      (counting (P → Table)).ev (only ok k fun r => ∑ i, price r i) := by
  refine simultaneous ok z blank k aligned _ _ cover ?_
  intro r h
  simp only [local_tally]
  exact one_per_tick Probe.ceiling _ (unique_tick ok z blank r (distinct r) (agree r h)) _ (free r) (paid r)
end

variable {P : Type} [Fintype P] [DecidableEq P] {Q : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Charge Q) (blank : Table)
def selected (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
    (r : P → Table) (i : Fin (Q-2)) : Action.Pair :=
  if ∃ p, owes ok z blank r p i then Action.middlePair else fallback r i
def scheduled (r : P → Table) (i : Fin (Q-2)) : ℚ :=
  if ∃ p, owes ok z blank r p i then Probe.ceiling else 0
variable (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
def foreignRent (r : P → Table) (i : Fin (Q-2)) : ℚ :=
  if ∃ p, owes ok z blank r p i then 0 else (fallback r i).input
theorem splitPrice (r : P → Table) (i : Fin (Q-2)) :
    scheduled ok z blank r i + foreignRent ok z blank fallback r i =
      (selected ok z blank fallback r i).input := by
  unfold scheduled foreignRent selected
  split <;> simp [Action.middlePair]
theorem splitCaps (r : P → Table) (i : Fin (Q-2)) :
    scheduled ok z blank r i + foreignRent ok z blank fallback r i ≤ Menu.f ∧
    scheduled ok z blank r i + foreignRent ok z blank fallback r i +
      (selected ok z blank fallback r i).output ≤ Menu.c := by
  rw [splitPrice]
  exact ⟨Action.Pair.cap _,Action.Pair.joint _⟩
theorem paid (k : P → Prop) (aligned : Aligned ok z)
    (event : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, localCost ok z blank p r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r) :
    (counting (P → Table)).ev (only ok k event) ≤
      (counting (P → Table)).ev (only ok k fun r => ∑ i, scheduled ok z blank r i) := by
  apply position_bound ok z blank k aligned event _ cover distinct agree
  · intro r i
    unfold scheduled
    split
    · exact Action.middlePair.ni
    exact le_rfl
  intro r p i hi
  rw [scheduled,if_pos (show ∃ p, owes ok z blank r p i from ⟨p,hi⟩)]
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
