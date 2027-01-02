import Uniform2754TransportBottomDriverOuterPositionUnion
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
namespace Adaptive
section
section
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
end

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
end

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

def price (r : P → Table) (i : Fin n) :=
  if ∃ p, debit ok z blank d p r i then Probe.ceiling else 0
theorem togetherAt (r : P → Table) (trace : Fin n → ℕ) (same : SameTrace ok z blank d r trace)
    (distinct : Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ p, rent ok z blank d p r) ≤ ∑ i, price ok z blank d r i := by
  have nn : 0 ≤ Probe.ceiling := Action.middlePair.ni
  refine le_trans ?_ (one_per_tick Probe.ceiling (fun p i => debit ok z blank d p r i)
    (unique ok z blank d r trace same distinct) (price ok z blank d r) ?_ ?_)
  · apply sum_le_sum
    intro p _
    rw [rent]
    split
    · rename_i live
      apply atPrice
      · intro i; split; exact nn; exact le_rfl
      intro i a e
      rw [if_pos (show debit ok z blank d p r i from ⟨live,a,e⟩)]
    exact sum_nonneg (fun i _ => by split; exact nn; exact le_rfl)
  · intro i; unfold price; split; exact nn; exact le_rfl
  intro p i h
  rw [price,if_pos (show ∃ p, debit ok z blank d p r i from ⟨p,h⟩)]
theorem adaptive_mean (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (traces : ∀ r, vector ok r = k → ∃ trace, SameTrace ok z blank d r trace)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    (∑ r ∈ fiber (vector ok) k, loss ok z blank d r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, ∑ i, price ok z blank d r i) / (fiber (vector ok) k).card := by
  refine conditional ok k (loss ok z blank d) (fun r => ∑ i, price ok z blank d r i) ?_
  refine (atMost ok z blank d k aligned).trans ?_
  apply RootGame.mono
  intro r
  unfold only
  split
  · rename_i h
    obtain ⟨trace,same⟩ := traces r h
    exact togetherAt ok z blank d r trace same (distinct r)
  exact le_rfl
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
