import Uniform2754TransportBottomDriverOuterSlicePrice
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
section
section
section
variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [Nonempty A]
def exchangeRow (p : P) (z : (P → A) × A) : (P → A) × A :=
  (Function.update z.1 p z.2, z.1 p)
theorem twice (p : P) : Function.Involutive (exchangeRow (A:=A) p) := by
  rintro ⟨r,t⟩
  simp [exchangeRow]
def exchange (p : P) : ((P → A) × A) ≃ ((P → A) × A) :=
  ⟨exchangeRow p,exchangeRow p,twice p,twice p⟩
theorem refresh_row (p : P) (f : (P → A) → ℚ) :
    (counting (P → A)).ev f =
      (counting (P → A)).ev fun r => (counting A).ev fun t => f (Function.update r p t) := by
  let μ := together (counting (P → A)) (counting A)
  have law : μ = counting ((P → A) × A) := by
    unfold μ together counting
    congr 1
    funext z
    simp [Fintype.card_prod,mul_comm]
  have inv : μ.ev (fun z => f z.1) = μ.ev (fun z => f ((exchange p z).1)) := by
    rw [law,counting_ev,counting_ev]
    exact congrArg (fun v : ℚ => v / (Fintype.card ((P → A) × A):ℚ))
      (Equiv.sum_comp (exchange p) (fun z => f z.1)).symm
  unfold μ at inv
  rw [together_ev,together_ev] at inv
  simp only [RootGame.const] at inv
  exact inv
end

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [Nonempty A]
variable (ok : P → Finset A)
def vector (r : P → A) : P → Prop := fun p => r p ∈ ok p
def only (k : P → Prop) (f : (P → A) → ℚ) (r : P → A) :=
  if vector ok r = k then f r else 0
theorem step (p : P) (r : P → A) (t : A) (h : t ∈ ok p) :
    vector ok (Function.update r p t) = Function.update (vector ok r) p True := by
  funext i
  by_cases z : i = p
  · subst i; simp [vector,h]
  simp [vector,z]
theorem debit (k : P → Prop) (p : P) (cost bill : (P → A) → ℚ)
    (idle : ∀ r, r p ∉ ok p → cost r ≤ bill r)
    (active : ∀ r, (∑ t ∈ ok p, cost (Function.update r p t)) ≤
      ∑ t ∈ ok p, bill (Function.update r p t)) :
    (counting (P → A)).ev (only ok k cost) ≤ (counting (P → A)).ev (only ok k bill) := by
  rw [refresh_row p,refresh_row p (only ok k bill)]
  apply RootGame.mono
  intro r
  rw [counting_ev,counting_ev]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [←sum_add_sum_compl (ok p),←sum_add_sum_compl (ok p) (fun t => only ok k bill (Function.update r p t))]
  apply add_le_add
  · have spec (f : (P → A) → ℚ) :
        (∑ t ∈ ok p, only ok k f (Function.update r p t)) =
          if Function.update (vector ok r) p True = k then ∑ t ∈ ok p, f (Function.update r p t) else 0 := by
      by_cases h : Function.update (vector ok r) p True = k
      · rw [if_pos h]
        apply sum_congr rfl
        intro t ht
        simp only [only,step ok p r t ht,if_pos h]
      · rw [if_neg h]
        apply sum_eq_zero
        intro t ht
        simp only [only,step ok p r t ht,if_neg h]
    rw [spec,spec]
    split
    · exact active r
    exact le_rfl
  · apply sum_le_sum
    intro t ht
    unfold only
    split
    · apply idle; simpa using (mem_compl.mp ht)
    exact le_rfl
end

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [Nonempty A]
variable (ok : P → Finset A)
theorem aggregate (k : P → Prop) (cost bill : P → (P → A) → ℚ)
    (idle : ∀ p r, r p ∉ ok p → cost p r ≤ bill p r)
    (active : ∀ p r, (∑ t ∈ ok p, cost p (Function.update r p t)) ≤
      ∑ t ∈ ok p, bill p (Function.update r p t))
    (event total : (P → A) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, cost p r)
    (bound : ∀ r, vector ok r = k → (∑ p, bill p r) ≤ total r) :
    (counting (P → A)).ev (only ok k event) ≤ (counting (P → A)).ev (only ok k total) := by
  have commute (f : P → (P → A) → ℚ) :
      (counting (P → A)).ev (only ok k fun r => ∑ p, f p r) =
        ∑ p, (counting (P → A)).ev (only ok k (f p)) := by
    simp only [Law.ev]
    rw [sum_comm (s:=univ (α:=P))]
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [only,h,mul_sum]
  refine le_trans (b:=(counting (P → A)).ev (only ok k (fun r => ∑ p, cost p r))) (RootGame.mono _ ?_) ?_
  · intro r
    unfold only
    split
    · exact cover _ ‹_›
    exact le_rfl
  rw [commute]
  refine (sum_le_sum (fun p _ => debit ok k p (cost p) (bill p) (idle p) (active p))).trans ?_
  rw [←commute]
  apply RootGame.mono
  intro r
  unfold only
  split
  · exact bound _ ‹_›
  exact le_rfl
end

section
section
variable {P E : Type} [DecidableEq P] [Fintype P] [Fintype E]
    (ok : P → Finset Table) (p : P) (r : P → Table)
def maskAt (T : Table) := vector ok (Function.update r p T)
def won := Function.update (vector ok r) p True
theorem success_iff (T : Table) : maskAt ok p r T = won ok p r ↔ T ∈ ok p := by
  constructor
  · intro h
    have hp := congrFun h p
    simpa only [maskAt,won,vector,Function.update_self,eq_iff_iff,iff_true] using hp
  exact step ok p r T
variable (μ : Law E) (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData x Q y)
theorem covers (k : P → Prop) (cost : (P → Table) → ℚ)
    (miss : ∀ y, y p ∉ ok p → cost y ≤ 0)
    (same : ∀ e, (x e).z.good = ok p)
    (pos : ∀ T ∈ ok p, cost (Function.update r p T) ≤ (draws μ x).ev (fun i => (a i).reward T)) :
    Covers μ x Q a (maskAt ok p r) k (fun T => cost (Function.update r p T)) := by
  by_cases h : k = won ok p r
  · subst k
    right
    constructor
    · intro e T
      rw [success_iff,←same e]
      simp only [Config.good,successes,mem_filter,mem_univ,true_and]
    · intro T ht
      simp only [fiber,mem_filter,mem_univ,true_and] at ht
      exact pos T ((success_iff ok p r T).mp ht)
  left
  intro T ht
  simp only [fiber,mem_filter,mem_univ,true_and] at ht
  apply miss
  rw [Function.update_self]
  intro hs
  exact h (ht.symm.trans ((success_iff ok p r T).mpr hs))
end

variable {P : Type} [DecidableEq P] [Fintype P] {Q : ℕ}
    (ok : P → Finset Table) (z : P → (P → Table) → Charge Q)
    (blank : Table)
def fixed (p : P) (r : P → Table) := z p (Function.update r p blank)
def localCost (p : P) (r : P → Table) :=
  if r p ∈ ok p then (fixed z blank p r).f (r p) else 0
def localBill (p : P) (r : P → Table) :=
  if r p ∈ ok p then (fixed z blank p r).bill (r p) else 0
def Aligned : Prop := ∀ p r, let d := z p r
  successes d.m d.pos d.key d.policy d.fuel = ok p

theorem simultaneous (k : P → Prop) (aligned : Aligned ok z)
    (event total : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, localCost ok z blank p r)
    (bound : ∀ r, vector ok r = k → (∑ p, localBill ok z blank p r) ≤ total r) :
    (counting (P → Table)).ev (only ok k event) ≤ (counting (P → Table)).ev (only ok k total) := by
  refine aggregate ok k (localCost ok z blank) (localBill ok z blank) ?_ ?_ event total cover bound
  · intro p r h
    simp only [localCost,localBill,if_neg h,le_refl]
  intro p r
  have h := (fixed z blank p r).dynamic
  have good : let d := fixed z blank p r
              successes d.m d.pos d.key d.policy d.fuel = ok p := aligned p _
  dsimp only at good
  rw [good] at h
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · apply sum_congr rfl
    intro T ht
    simp only [localCost,fixed,Function.update_self,Function.update_idem,if_pos ht]
  · apply sum_congr rfl
    intro T ht
    simp only [localBill,fixed,Function.update_self,Function.update_idem,if_pos ht]
end

variable {Q : ℕ} (z : Charge Q)

def ticks (T : Table) (out : Cursor (Owner z.m) (Book z.m))
    (h : Success z.m z.pos z.key z.policy T z.fuel out)
    (draw : Output (Owner z.m) → Label → Extra) :=
  let w := physicalLayout z.m z.pos
  let a := menusAt z.m z.pos z.key z.policy T z.fuel out h
  let u := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
  let t := w.build a u
  let cfg := z.setup (evidence z.policy T) out t.excluded
  let run := (install w a u draw cfg.1).machine (compile z.pg z.adv z.tp cfg.2)
  let p := fun i : Fin (Q-2) => run.action i.val
  fun i => Action.live w t.excluded (p i) (original t)

def paying (T : Table) : Fin (Q-2) → Prop :=
  if r : ∃ out, Success z.m z.pos z.key z.policy T z.fuel out then
    let w := physicalLayout z.m z.pos
    let a := menusAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec
    let u := studyAt z.m z.pos z.key z.policy T z.fuel r.choose r.choose_spec z.again z.fs
    ticks z T r.choose r.choose_spec (physicalDraw w a u T)
  else fun _ => False

theorem tally (T : Table) :
    z.bill T = ∑ i, if paying z T i then Probe.ceiling else 0 := by
  unfold Charge.bill paying
  split
  · unfold Charge.expense ticks Action.bill Action.rent Probe.rent
    apply sum_congr rfl
    intro i _
    congr 1
  simp
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
