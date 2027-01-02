import Uniform2754TransportRebaseRun
import Uniform2754TransportQueueSiteBaseHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
section
section
def Earlier (k : Cell) : Prop := ∀ b i, quarterCell b i ≠ k

def External {A : Type} (f : Table → A) : Prop :=
  ∀ T U, (∀ k, Earlier k → T k = U k) → f T = f U

theorem earlier_byte {k : Cell} (h : k.val % 256 ≠ 231) : Earlier k := by
  intro b i e
  subst k
  apply h
  simp only [quarterCell,Wire.Ring.packet]
  omega

theorem earlier_row {k : Cell} (h : 2 ≤ (k.val / 2^90) % 64) : Earlier k := by
  intro b i e
  subst k
  simp only [quarterCell,Wire.Ring.packet,Wire.Ring.serial,Wire.quarter] at h
  change 2 ≤ ((231 + i.1.val * 2^8 + ((7+1) * 2^8 + i.2.1.val * 2^14 +
    1 * 2^26 + i.2.2.val * 2^32) * 2^64 +
    (encode (b i.1 i.2.1 true)).val * 2^254 +
    (encode (b i.1 i.2.1 false)).val * 2^383) / 2^90) % 64 at h
  omega

theorem preserved {A : Type} {f : Table → A} (hf : External f) (b c : Base) (T : Table) :
    f (changeBase b c T) = f T := by
  apply hf
  intro k hk
  exact congrArg T (switch_other b c hk)

variable (f g : Table → Base) (hf : External f) (hg : External g)

include hf hg in
theorem double : Function.Involutive (fun T => changeBase (f T) (g T) T) := by
  intro T
  dsimp only
  rw [preserved hf,preserved hg]
  exact (changeBase (f T) (g T)).left_inv T

def exchange (hf : External f) (hg : External g) : Table ≃ Table :=
  (double f g hf hg).toPerm

variable {K A : Type} [DecidableEq K] (w : Layout K)
include hf hg in
theorem exchange_run (T : Table) (d : Driver K A) (n : ℕ) (cur : Cursor K A) :
    w.drive (g (exchange f g hf hg T)) (exchange f g hf hg T) d n cur =
      w.drive (f T) T d n cur := by
  change w.drive (g (changeBase (f T) (g T) T)) (changeBase (f T) (g T) T) d n cur = _
  rw [preserved hg]
  exact w.rebase_drive _ _ _ _ _ _

#print axioms exchange_run
#print axioms earlier_row
end

inductive Input (A : Type) where
  | done (v : A)
  | query (key : Cell) (early : Earlier key) (next : Answer → Input A)

namespace Input
variable {B : Type}
def eval (T : Table) : Input B → B
  | .done v => v
  | .query k _ follow => eval T (follow (T k))

theorem external (u : Input B) : External (fun T => eval T u) := by
  intro T U same
  induction u with
  | done => rfl
  | query k h follow ih =>
    simp only [eval,same k h,ih]
end Input

variable {K A B : Type} [DecidableEq K] (w : Layout K)
  (f g : Table → Base) (hf : External f) (hg : External g)
  (pre : Table → B) (hp : External pre)
  (d : B → Driver K A) (n : B → ℕ) (cur : B → Cursor K A)

def sample (T : Table) := (pre T,w.drive (f T) T (d (pre T)) (n (pre T)) (cur (pre T)))

include hf hg hp in
theorem exchanged (T : Table) :
    w.sample g pre d n cur (exchange f g hf hg T) = w.sample f pre d n cur T := by
  have h : pre (exchange f g hf hg T) = pre T := preserved hp (f T) (g T) T
  unfold sample
  rw [h,w.exchange_run f g hf hg]

include hf hg hp in
theorem same_mass (weight : B × Option (Cursor K A) → ℚ) :
    (∑ T, weight (w.sample f pre d n cur T)) =
    (∑ T, weight (w.sample g pre d n cur T)) := by
  apply Fintype.sum_equiv (exchange f g hf hg)
  intro T
  rw [w.exchanged f g hf hg pre hp]

theorem fixed_input (u : Input Base) (b : Base) (p : Input B)
    (weight : B × Option (Cursor K A) → ℚ) :
    (∑ T, weight (w.sample (fun t => Input.eval t u) (fun t => Input.eval t p) d n cur T)) =
    (∑ T, weight (w.sample (fun _ => b) (fun t => Input.eval t p) d n cur T)) :=
  w.same_mass _ _ u.external (fun _ _ _ => rfl) _ p.external d n cur weight

#print axioms fixed_input
end

/-- The private table region includes both ring rows and the owner-root calls. -/
def LocalKey (k : Cell) :=
  (∃ r : Wire.Ring, r.packet = k.val) ∨ (∃ r : Wire.Root, r.packet = k.val)

def MeasurableOn {K V : Type} (D : K → Prop) (s : Finset (K → V)) :=
  ∀ x y, (∀ k, D k → x k = y k) → (x ∈ s ↔ y ∈ s)

section Count
variable {K V : Type} [Fintype K] [DecidableEq K] [Fintype V]
def splice (D : K → Prop) (x y : K → V) := fun k => if D k then x k else y k

theorem partition_card [DecidableEq (K → V)] (D : K → Prop) (s t : Finset (K → V))
    (hs : MeasurableOn D s) (ht : MeasurableOn (fun k => ¬D k) t) :
    s.card * t.card = (s ∩ t).card * Fintype.card (K → V) := by
  let flip := fun p : (K → V) × (K → V) => (splice D p.1 p.2,splice D p.2 p.1)
  have inv : Function.Involutive flip := by
    intro p
    apply Prod.ext <;> funext k <;> by_cases h : D k <;> simp [flip,splice,h]
  have eq (p : (K → V) × (K → V)) :
      p ∈ s ×ˢ t ↔ flip p ∈ (s ∩ t) ×ˢ (univ : Finset (K → V)) := by
    simp only [mem_product,mem_inter,mem_univ,and_true]
    exact and_congr (hs _ _ (fun k h => (if_pos h).symm))
      (ht _ _ (fun k h => (if_neg h).symm))
  rw [← card_product,← card_univ,←card_product]
  refine card_bij (fun p _ => flip p) (fun p h => (eq p).mp h)
    (fun _ _ _ _ e => inv.injective e) ?_
  intro p hp
  exact ⟨flip p,(eq _).mpr (by rwa [inv p]),inv p⟩
end Count

theorem cell_local {D I S : Type} (t : Prefix D I S) (x) (r) :
    LocalKey (t.cell x r) := by
  unfold LocalKey
  cases r <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

variable {K S : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a : K → Accepted)
    (u : Setup K S)

omit [Fintype K] [DecidableEq K] in
theorem part_local (x) : MeasurableOn LocalKey (w.part a u x) := by
  intro T U h
  have e (r) : w.reducedAt a u x T r = w.reducedAt a u x U r :=
    congrArg label (h _ (cell_local _ _ _))
  simp only [part,mem_filter,mem_univ,observes,e]

theorem event_local : MeasurableOn LocalKey (w.event a u) := by
  intro T U h
  simp only [event,mem_biUnion,w.part_local a u _ T U h]

#print axioms partition_card
#print axioms event_local
end
end Uniform2754.Menu.Transport.QueueSite.Layout
