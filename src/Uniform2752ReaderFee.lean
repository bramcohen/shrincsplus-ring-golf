import Uniform2752ReaderEmpty
import Uniform2752ReaderIncidence
import Uniform2752ReaderProposal
import Uniform2752ReaderSeedFee

section
/-! Exact discarded-bit injections for ordinary, owner, guard and
linked-tip output tests. Only the quotient of the reduced limb is
retained. The other coordinates are independent of its residue. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def projection (n d : ℕ) (w : Answer) : ℕ :=
  w.val % 2^n + (w.val / 2^128 % 2^64 % d) * 2^n

def FitsRow (j : Fin 14) (p : Answer → Prop) : Prop :=
  ((univ.filter p).card : ℚ) ≤ 2^256 * physicalCap j

theorem FitsRow.subset {j : Fin 14} {p q : Answer → Prop}
    (h : FitsRow j p) (sub : ∀ w, q w → p w) : FitsRow j q :=
  (Nat.cast_le.mpr (card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ w, sub w (mem_filter.mp hw).2⟩))).trans h

theorem FitsRow.empty (j : Fin 14) : FitsRow j (fun _ => False) := by
  have nn : ∀ i : Fin 14, 0 ≤ physicalCap i := by decide +kernel
  unfold FitsRow
  simp only [filter_false, card_empty, Nat.cast_zero]
  exact mul_nonneg (by positivity) (nn j)

theorem FitsRow.inject {Y : Type} [Fintype Y] {j : Fin 14}
    (p : Answer → Prop) (f : Answer → Y)
    (inj : ∀ x y, p x → p y → f x = f y → x = y)
    (size : (Fintype.card Y : ℚ) ≤ 2^256 * physicalCap j) : FitsRow j p := by
  have h := Finset.card_le_card_of_injOn (s := univ.filter p) (t := univ) f
    (fun _ _ => mem_univ _) (fun x hx y hy => inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [card_univ] at h
  exact (Nat.cast_le.mpr h).trans size

theorem ordinary_fits (y : ℕ) : FitsRow 2 (fun w => projection 121 131 w = y) := by
  let f : Answer → Fin (2^64) × Fin 128 × Fin ((2^64+130)/131) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^121 % 128, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 131, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem owner_fits (y : ℕ) : FitsRow 3 (fun w => projection 120 131 w = y) := by
  let f : Answer → Fin (2^64) × Fin 256 × Fin ((2^64+130)/131) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^120 % 256, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 131, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem doubleTip_fits (y : ℕ) : FitsRow 12 (fun w => projection 119 131 w = y) := by
  let f : Answer → Fin (2^64) × Fin 512 × Fin ((2^64+130)/131) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^119 % 512, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 131, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem guardWord_fits (y : ℕ) : FitsRow 7 (fun w => projection 121 135 w = y) := by
  let f : Answer → Fin (2^64) × Fin 128 × Fin ((2^64+134)/135) := fun w =>
    (⟨w.val / 2^192, by have := w.isLt; omega⟩,
     ⟨w.val / 2^121 % 128, by omega⟩,
     ⟨w.val / 2^128 % 2^64 / 135, by omega⟩)
  refine FitsRow.inject _ f ?_ ?_
  · intro x z hx hz e
    simp only [projection, f, Prod.mk.injEq, Fin.mk.injEq] at hx hz e
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

end
end Uniform2754.Compiler.Tape.ReaderService
end

section
/-! The judge retains its carry and selected rank through all 128070
admissible copies. The key test retains a public-key residue and leaves
the sum digit unrestricted. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

def judgeMark (rank carry ct nx : ℕ) (w : Answer) : Prop :=
  ∃ t : Fin 128070, w.val % 2^144 = rank + (carry + t.val * ct) * nx

theorem judge_fits (rank carry ct nx : ℕ) : FitsRow 5 (judgeMark rank carry ct nx) := by
  let p := judgeMark rank carry ct nx
  let copy (w : Answer) : Fin 128070 := if h : p w then h.choose else 0
  have read (w : Answer) (h : p w) :
      w.val % 2^144 = rank + (carry + (copy w).val * ct) * nx := by
    rw [show copy w = h.choose from dif_pos h]
    exact h.choose_spec
  let f (w : Answer) : Fin (2^112) × Fin 128070 :=
    (⟨w.val / 2^144, by have := w.isLt; omega⟩, copy w)
  refine FitsRow.inject _ f ?_ ?_
  · intro x y hx hy eq
    have hi := congrArg (fun a => a.1.val) eq
    have lo := read x hx
    rw [show copy x = copy y from congrArg Prod.snd eq, ← read y hy] at lo
    change x.val / 2^144 = y.val / 2^144 at hi
    apply Fin.ext
    omega
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

def keyMark (pk : ℕ) (w : Answer) : Prop := w.val % (2^128 / 5) = pk / 5

theorem key_fits (pk : ℕ) : FitsRow 13 (keyMark pk) := by
  let f (w : Answer) : Fin (5*2^128+6) :=
    ⟨w.val / (2^128 / 5), by have := w.isLt; omega⟩
  refine FitsRow.inject _ f ?_ ?_
  · intro x y hx hy e
    simp only [keyMark, f, Fin.mk.injEq] at hx hy e
    apply Fin.ext
    omega
  · rw [Fintype.card_fin]
    decide +kernel

end
end Uniform2754.Compiler.Tape.ReaderService
end

section
/-! The physical table of bids for first nonseed unframed reads.
An absent target suppresses only the mark. Input activity gates only
the middle, deep, and quarter fees. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem FitsRow.raise {j k : Fin 14} {p : Answer → Prop}
    (h : FitsRow j p) (e : physicalCap j ≤ physicalCap k) : FitsRow k p :=
  le_trans h (mul_le_mul_of_nonneg_left e (by positivity))

structure DrawTarget where
  rank : ℕ
  carry : ℕ
  ct : ℕ
  nx : ℕ

inductive Action where
  | skip
  | middle (live : Bool) (target : Option ℕ)
  | ordinary (live : Bool) (target : Option ℕ)
  | owner (target : Option ℕ)
  | join (target : Option ℕ)
  | judge (target : Option DrawTarget)
  | guard (live : Bool) (target : Option ℕ)
  | belowGuard (live : Bool) (target : Option ℕ)
  | chain (target : Option ℕ)
  | start (target : Option ℕ)
  | save
  | doubleTip (target : Option ℕ)
  | key (pk : ℕ)

namespace Action

def projected (n d : ℕ) (target : Option ℕ) (w : Answer) : Prop :=
  target = some (projection n d w)

def draw (target : Option DrawTarget) (w : Answer) : Prop :=
  match target with
  | none => False
  | some x => judgeMark x.rank x.carry x.ct x.nx w

def bid : Action → Bid
  | .skip => silentBid 0
  | .middle l y => ⟨1, l, projected 121 131 y⟩
  | .ordinary l y => ⟨2, l, projected 121 131 y⟩
  | .owner y => ⟨3, true, projected 120 131 y⟩
  | .join y => ⟨4, true, projected 120 131 y⟩
  | .judge y => ⟨5, true, draw y⟩
  | .guard l y => ⟨7, l, projected 121 135 y⟩
  | .belowGuard l y => ⟨8, l, projected 121 131 y⟩
  | .chain y => ⟨9, true, projected 121 131 y⟩
  | .start y => ⟨10, true, projected 121 131 y⟩
  | .save => silentBid 11
  | .doubleTip y => ⟨12, true, projected 119 131 y⟩
  | .key pk => ⟨13, true, keyMark pk⟩

private theorem projected_fits {n d : ℕ} {j : Fin 14}
    (h : ∀ y, FitsRow j (fun w => projection n d w = y)) (t : Option ℕ) :
    FitsRow j (projected n d t) := by
  cases t with
  | none => exact (FitsRow.empty j).subset (by simp [projected])
  | some y => exact (h y).subset fun _ e => (Option.some.inj e).symm

theorem fits (a : Action) : FitsRow a.bid.row a.bid.target := by
  cases a with
  | skip => exact FitsRow.empty 0
  | middle _ y => exact (projected_fits ordinary_fits y).raise (k := 1) (by decide +kernel)
  | ordinary _ y => exact projected_fits ordinary_fits y
  | owner y => exact projected_fits owner_fits y
  | join y => exact (projected_fits owner_fits y).raise (k := 4) (by decide +kernel)
  | judge y =>
    cases y with
    | none => exact FitsRow.empty 5
    | some x => exact judge_fits x.rank x.carry x.ct x.nx
  | guard _ y => exact projected_fits guardWord_fits y
  | belowGuard _ y => exact (projected_fits ordinary_fits y).raise (k := 8) (by decide +kernel)
  | chain y => exact (projected_fits ordinary_fits y).raise (k := 9) (by decide +kernel)
  | start y => exact (projected_fits ordinary_fits y).raise (k := 10) (by decide +kernel)
  | save => exact FitsRow.empty 11
  | doubleTip y => exact projected_fits doubleTip_fits y
  | key pk => exact key_fits pk

theorem guarded_mark (a : Action) : (guarded a.bid).mark = a.bid.target :=
  a.bid.guard a.fits

end Action
end
end Uniform2754.Compiler.Tape.ReaderService
end

section
/-! Quote an action from the decoded log. The cap follows for every
possible snapshot, even away from the physical trajectory. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}

def Priced (c : Proposal sz K) : Prop :=
  ∀ es rel r, FitsRow (c es rel r).row (c es rel r).target

theorem Priced.seed {c : Proposal sz K} (h : Priced c) : Priced (seedBid c) := by
  intro es rel r
  unfold seedBid
  split
  · exact FitsRow.empty 6
  · exact h _ _ _

theorem Priced.all {c : Proposal sz K} (h : Priced c) (j : Query) (s : Snapshot sz K) :
    FitsRow (proposed j c s).row (proposed j c s).target := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact FitsRow.empty 11
  cases t with
  | done | sign => exact FitsRow.empty 0
  | ask r k =>
    rw [proposed]
    split_ifs
    · exact FitsRow.empty 0
    · exact FitsRow.empty 6
    · exact FitsRow.empty 0
    · exact h _ _ _

namespace Desk
variable (p : Desk sz) (chooseAction : List (Entry sz) → Query → Action)

def withActions : Desk sz := {p with bid := fun es r => (chooseAction es r).bid}

theorem same_panel : (p.withActions chooseAction).panel = p.panel := rfl

theorem priced : Priced (p.withActions chooseAction).quote := by
  intro es rel r
  exact (chooseAction (es.map unpackEntry) r).fits

theorem read_action (o : Message → Lookup) (b : BitVec 256)
    (es : History sz) (rel : Empty × Coord → Bool)
    (r : Query) (form : ¬ Form r) (pad : r ≠ padding)
    (plain : frame r = none) (fresh : cached r es = none)
    (k : BitVec 256 → Raw (enlarged sz) Bool) :
    proposed padding (seedBid (p.withActions chooseAction).quote)
        (some ((Raw.ask r k, history o b es), rel)) =
      (chooseAction (es.map (annotate o)) r).bid := by
  rw [other_bid o b _ es rel r form pad plain fresh k]
  simp only [quote, unpack_record, withActions]

end Desk
end
end Uniform2754.Compiler.Tape.ReaderService
end

section
/-! Pointwise service budget from ReaderPath §3. The padding test
precedes cache lookup, so even repeated suffix padding earns its fee. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Finset Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Outer.Joint.ExtMeterB.Seed (First J)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame

def Bid.lowFee (b : Bid) : ℚ :=
  if b.row = 2 ∨ b.row = 7 ∨ b.row = 8 then b.rate.fee else 0

def Bid.highFee (b : Bid) : ℚ :=
  if b.row = 9 ∨ b.row = 10 then b.rate.fee else 0

def Bid.middleLive (b : Bid) : Bool := b.active && b.row == 1

def middlePrice : ℚ := (1 + 1/2^60) * Uniform2754.Menu.Transport.Probe.ceiling

private theorem table_budget : ∀ j : Fin 14, ∀ l : Bool,
    let b : Bid := ⟨j,l,fun _ => False⟩
    b.lowFee + (if b.middleLive then middlePrice else 0) + b.highFee ≤ b.rate.fee := by
  decide +kernel

variable {sz : ShrincsGolf.Sizes} {K : Type} {n : ℕ}

def IsPad : Snapshot sz K → Prop
  | some ((.ask r _, _), _) => r = padding
  | _ => False

theorem pad_only (s : Snapshot sz K) (h : IsPad s) (c : Proposal sz K) :
    ¬ First s ∧ proposed padding c s = silentBid 6 := by
  rcases s with _ | ⟨⟨t, es⟩, rel⟩
  · exact False.elim h
  cases t with
  | done | sign => exact False.elim h
  | ask r k =>
    change r = padding at h
    subst r
    exact ⟨fun hs => seed_ne_padding hs.1 rfl, by simp [proposed, padding_unframed]⟩

def countAt (p : Fin n → Prop) : ℕ := (univ.filter p).card

theorem count_price (p : Fin n → Prop) (x : ℚ) :
    x * (countAt p : ℚ) = ∑ i, if p i then x else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

def pathFee (v : Fin n → Snapshot sz K) (b : Fin n → Bid) : ℚ :=
  floorQ * (J v : ℚ) + (∑ i, (b i).lowFee) +
    middlePrice * countAt (fun i => (b i).middleLive) +
    (∑ i, (b i).highFee) + floorQ * countAt (fun i => IsPad (v i))

theorem path_budget (v : Fin n → Snapshot sz K) (b : Fin n → Bid)
    (seed : ∀ i, First (v i) → b i = silentBid 6)
    (pad : ∀ i, IsPad (v i) → b i = silentBid 6) :
    pathFee v b ≤ ∑ i, (b i).rate.fee := by
  unfold pathFee
  rw [show J v = countAt (fun i => First (v i)) from rfl,
    count_price, count_price, count_price]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : IsPad (v i)
  · rw [if_pos h, if_neg (pad_only (v i) h (fun _ _ _ => silentBid 0)).1, pad i h]
    rw [if_neg (show (silentBid 6).middleLive ≠ true by decide +kernel)]
    change (0:ℚ) + 0 + 0 + 0 + floorQ ≤ floorQ
    simp
  rw [if_neg h, add_zero]
  by_cases f : First (v i)
  · rw [if_pos f, seed i f]
    rw [if_neg (show (silentBid 6).middleLive ≠ true by decide +kernel)]
    change floorQ + 0 + 0 + 0 ≤ floorQ
    simp
  rw [if_neg f, zero_add]
  have htab : (b i).lowFee + (if (b i).middleLive then middlePrice else 0) +
      (b i).highFee ≤ (b i).rate.fee := table_budget (b i).row (b i).active
  by_cases l : (b i).middleLive = true
  · rw [if_pos l] at htab ⊢
    exact htab
  · rw [if_neg l] at htab ⊢
    exact htab

end
end Uniform2754.Compiler.Tape.ReaderService
end
