import Uniform2754TransportBottomDriverOuterPositionUnique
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
variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [Nonempty A]
theorem conditional (ok : P → Finset A) (k : P → Prop) (u v : (P → A) → ℚ)
    (h : (counting (P → A)).ev (only ok k u) ≤ (counting (P → A)).ev (only ok k v)) :
    (∑ r ∈ fiber (vector ok) k, u r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, v r) / (fiber (vector ok) k).card := by
  have eq (f : (P → A) → ℚ) : (counting (P → A)).ev (only ok k f) =
      (∑ r ∈ fiber (vector ok) k, f r) / Fintype.card (P → A) := by
    rw [counting_ev]
    simp only [fiber,sum_filter,only]
    congr 1
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [h]
  rw [eq,eq] at h
  exact div_le_div_of_nonneg_right
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp h) (Nat.cast_nonneg _)
section
variable {Q : ℕ} (ok : P → Finset Table) (z : P → (P → Table) → Charge Q)
    (blank : Table) (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
def jointBill (rest : (P → Table) → ℚ) (r : P → Table) :=
  (∑ i, (selected ok z blank fallback r i).input) + rest r
theorem billed (k : P → Prop) (aligned : Aligned ok z)

    (event rest : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ (∑ p, localCost ok z blank p r) +
      (∑ i, foreignRent ok z blank fallback r i) + rest r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r) :
    (∑ r ∈ fiber (vector ok) k, event r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, jointBill ok z blank fallback rest r) / (fiber (vector ok) k).card := by
  let extra := fun r => (∑ i, foreignRent ok z blank fallback r i) + rest r
  have b := paid ok z blank k aligned (fun r => event r - extra r)
    (fun r h => sub_le_iff_le_add.mpr (by simpa only [extra,add_assoc] using cover r h)) distinct agree
  apply conditional
  have eq (f : (P → Table) → ℚ) :
      (counting (P → Table)).ev (only ok k (fun r => f r - extra r)) =
        (counting (P → Table)).ev (only ok k f) - (counting (P → Table)).ev (only ok k extra) := by
    simp only [Law.ev,←sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [only,h,mul_sub]
  rw [eq] at b
  refine (sub_le_iff_le_add.mp b).trans_eq ?_
  rw [←RootGame.add]
  apply congrArg (counting (P → Table)).ev
  funext r
  by_cases h : vector ok r = k
  · simp only [only,h,if_true,extra,jointBill,←splitPrice,sum_add_distrib,add_assoc]
  simp [only,h]
end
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
variable {P : Type} [Fintype P] [DecidableEq P] {Q : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Charge Q) (blank : Table)
def failure (d : Charge Q) (T : Table) :=
  Lost d.m d.pos d.key d.policy d.fuel d.again d.fs d.pg d.tp d.adv Q d.setup d.sk d.oracle T
def binary (d : Charge Q) : Charge Q := { d with
  f T := if failure d T then 1 else 0
  one T := by split <;> decide
  lost T h := by
    split at h
    · assumption
    exact (lt_irrefl _ h).elim
}
def anyLoss (r : P → Table) : Prop := ∃ p, r p ∈ ok p ∧ failure (fixed z blank p r) (r p)
def batch (p : P) (r : P → Table) := binary (z p r)
theorem loss_covered (r : P → Table) :
    (if anyLoss ok z blank r then (1:ℚ) else 0) ≤
      ∑ p, localCost ok (batch z) blank p r := by
  have nn (p : P) : 0 ≤ localCost ok (batch z) blank p r := by
    simp only [localCost,fixed,batch,binary]
    split
    · split <;> decide
    exact le_rfl
  split
  · rename_i h
    obtain ⟨p,hp,fail⟩ := h
    refine le_trans ?_ (single_le_sum (f:=fun p => localCost ok (batch z) blank p r) (fun p _ => nn p) (mem_univ p))
    simp only [localCost,if_pos hp]
    change 1 ≤ if failure (fixed z blank p r) (r p) then (1:ℚ) else 0
    rw [if_pos fail]
  exact sum_nonneg (fun p _ => nn p)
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
variable {P : Type} [Fintype P] [DecidableEq P] {Q : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Charge Q) (blank : Table)
theorem union_billed (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
    (k : P → Prop) (aligned : Aligned ok z)
    (event rest : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤
      (if anyLoss ok z blank r then (1:ℚ) else 0) + (∑ i, foreignRent ok z blank fallback r i) + rest r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r) :
    (∑ r ∈ fiber (vector ok) k, event r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, jointBill ok z blank fallback rest r) / (fiber (vector ok) k).card := by
  refine billed ok (batch z) blank fallback k aligned event rest ?_ distinct agree
  intro r h
  exact (cover r h).trans (add_le_add (add_le_add (loss_covered ok z blank r) le_rfl) le_rfl)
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
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)
def frozen (p : P) (r : P → Table) := z p (Function.update r p blank)
def amount (p : P) (r : P → Table) :=
  if r p ∈ ok p then (frozen z blank p r).guesses d (r p) else 0
def rent (p : P) (r : P → Table) :=
  if r p ∈ ok p then (frozen z blank p r).expense d (r p) else 0
def Contains (p : P) (r : P → Table) : Prop :=
  r p ∈ ok p ∧ 1 ≤ (frozen z blank p r).guesses d (r p)
def loss (r : P → Table) : ℚ := if ∃ p, Contains ok z blank d p r then 1 else 0
theorem atMost (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p) :
    (counting (P → Table)).ev (only ok k (loss ok z blank d)) ≤
      (counting (P → Table)).ev (only ok k fun r => ∑ p, rent ok z blank d p r) := by
  refine aggregate ok k (amount ok z blank d) (rent ok z blank d) ?_ ?_ _ _ ?_ (fun _ _ => le_rfl)
  · intro p r h
    simp only [amount,rent,if_neg h,le_refl]
  · intro p r
    have h := (frozen z blank p r).adapt d
    have good : (frozen z blank p r).good = ok p := aligned p _
    rw [good] at h
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · apply sum_congr rfl
      intro T ht
      simp only [amount,frozen,Function.update_self,Function.update_idem,if_pos ht]
    · apply sum_congr rfl
      intro T ht
      simp only [rent,frozen,Function.update_self,Function.update_idem,if_pos ht]
  intro r _
  have nn (p : P) : 0 ≤ amount ok z blank d p r := by
    unfold amount
    split
    · rename_i hp
      have good : (frozen z blank p r).good = ok p := aligned p _
      rw [←good] at hp
      simp only [Config.good,successes,mem_filter,mem_univ,true_and] at hp
      obtain ⟨out,h⟩ := hp
      rw [Config.guess_eq _ _ _ out h]
      exact Action.positive _ _ _ _ _
    exact le_rfl
  unfold loss
  split
  · rename_i h
    obtain ⟨p,hp,fail⟩ := h
    refine le_trans ?_ (single_le_sum (f:=fun p => amount ok z blank d p r) (fun p _ => nn p) (mem_univ p))
    rw [amount,if_pos hp]
    exact fail
  exact sum_nonneg (fun p _ => nn p)
end Adaptive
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
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

variable (c : Config) (T : Table) (i : Fin n)
def probe (a : ℕ) : Prop :=
  ∃ y, ∃ h : c.actual T c.fuel y,
    let w := c.layout
    let m := c.menus T y h
    let u := c.study T y h
    let t := w.build m u
    let act := c.tests d T y h (physicalDraw w m u T) i
    Action.live w t.excluded act (original t) ∧ (act.view (original t)).2 = a
theorem belongs (a : ℕ) (h : probe d c T i a) : locus a = Uniform2754.Calls.Wire.widen c.pos := by
  obtain ⟨y,g,live,eq⟩ := h
  rw [←eq]
  exact positioned c.m c.pos _ _ _ live
theorem atPrice (price : Fin n → ℚ) (nn : ∀ i, 0 ≤ price i)
    (paid : ∀ i a, probe d c T i a → Probe.ceiling ≤ price i) :
    c.expense d T ≤ ∑ i, price i := by
  unfold Config.expense Config.get
  split
  · rename_i h
    apply sum_le_sum
    intro j _
    unfold Action.rent Probe.rent
    split
    · rename_i act
      exact paid j _ ⟨h.choose,h.choose_spec,act,rfl⟩
    exact nn j
  exact sum_nonneg (fun j _ => nn j)
def debit (p : P) (r : P → Table) (i : Fin n) : Prop :=
  r p ∈ ok p ∧ ∃ a, probe d (frozen z blank p r) (r p) i a
def SameTrace (r : P → Table) (trace : Fin n → ℕ) : Prop :=
  ∀ p, r p ∈ ok p → ∀ i a, probe d (frozen z blank p r) (r p) i a → a = trace i
theorem unique (r : P → Table) (trace : Fin n → ℕ) (same : SameTrace ok z blank d r trace)
    (distinct : Function.Injective fun p => (frozen z blank p r).pos)
    (p q : P) (j : Fin n) (hp : debit ok z blank d p r j) (hq : debit ok z blank d q r j) :
    p = q := by
  obtain ⟨fp,a,ha⟩ := hp
  obtain ⟨fq,b,hb⟩ := hq
  have eq := (same p fp j a ha).trans (same q fq j b hb).symm
  have h := (belongs _ _ _ _ _ ha).symm.trans ((congrArg locus eq).trans (belongs _ _ _ _ _ hb))
  have he := congrArg Fin.val h
  exact distinct (Fin.ext he)
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
