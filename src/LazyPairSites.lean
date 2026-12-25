import LazyPairScan
import Uniform2752ShortCost

/-! Two applications of the first-pass scan. The shortage estimate uses
fixed address sets, in any order. The cost estimate uses a fixed split of
fresh draws at the modulus-17 join above two short children. -/

open Finset BigOperators ShrincsGolfCandidate.Match
open Uniform2752.JoinTails

namespace Uniform2752.LazyPair

variable {a k N : ℕ} {i : Fin 3} {d : Fin 8}

/-- Enumerate the two fixed address sets once each. -/
structure Order (x : Fixed i d a) where
  size : ℕ
  addr : Tape size (Fin a)
  left : Function.Injective addr.1
  right : Function.Injective addr.2
  left_set : univ.image addr.1 = x.left
  right_set : univ.image addr.2 = x.right

/-- Keep the address with its answer. Comparisons of buffered entries
only use the stored answers. -/
def entries (p : Tape N (Fin a)) (ω : Fin a → Fin k) :=
  labels (fun j => (j, ω j)) p

/-- Position counting agrees with counting address pairs when each child
enumerates its set without repetition. The answers themselves can repeat. -/
theorem address_count {R : Type} [DecidableEq R] (f : Fin k → R)
    (p : Tape N (Fin a)) (l : Function.Injective p.1) (r : Function.Injective p.2)
    (ω : Fin a → Fin k) :
    let q := labels (fun x => f x.2) (entries p ω)
    Pair.cntP N q.1 q.2 = cntS f (univ.image p.1) (univ.image p.2) ω := by
  intro q
  unfold Pair.cntP cntS
  refine card_bij (fun z _ => (p.1 z.1, p.2 z.2)) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _)⟩, (mem_filter.mp hz).2.2⟩
  · intro z _ y _ eq
    exact Prod.ext (l (congrArg Prod.fst eq)) (r (congrArg Prod.snd eq))
  · rintro ⟨x,y⟩ h
    obtain ⟨mem, eq⟩ := mem_filter.mp h
    obtain ⟨⟨u, _, rfl⟩, ⟨v, _, rfl⟩⟩ :=
      And.intro (mem_image.mp (mem_product.mp mem).1) (mem_image.mp (mem_product.mp mem).2)
    exact ⟨(u,v), mem_filter.mpr ⟨mem_univ _, ⟨u.isLt, v.isLt⟩, eq⟩, rfl⟩

variable {x : Fixed i d a}

def Order.run (o : Order x) (ω : Fin a → Fin k) (t : ℕ) :=
  scan (fun v => v.2.val % (moduli i).get d) (entries o.addr ω) t

theorem Order.output_length (o : Order x) (ω : Fin a → Fin k) (t : ℕ) :
    ((o.run ω t).output t).length =
      min t (cntS (fun v : Fin k => v.val % (moduli i).get d) x.left x.right ω) := by
  unfold run
  rw [LazyPair.output_length, address_count (fun v : Fin k => v.val % (moduli i).get d)
    o.addr o.left o.right ω, o.left_set, o.right_set]

/-- A shortage in the ordered scan is exactly the event charged by
the lower-tree certificate. -/
theorem Order.short_iff (o : Order x) (ω : Fin a → Fin k) :
    let t := (widths i).get d.castSucc
    ((o.run ω t).output t).length < t ↔ x.short ω := by
  intro t
  rw [o.output_length, min_lt_iff]
  exact or_iff_right (lt_irrefl _)

/-- The order can even depend on the answers for this shortage estimate.
The sets must stay fixed. The cost estimate below needs fresh draws in
a specified order. -/
theorem any_short_le (sites : Finset Site) (xs : (j : sites) → Fixed i j.val.1 a)
    (order : (j : sites) → (Fin a → Fin k) → Order (xs j)) (hk : 2^119 ≤ k) :
    pr (fun ω : Fin a → Fin k => ∃ j : sites,
      let t := (widths i).get j.val.1.castSucc
      (((order j ω).run ω t).output t).length < t) ≤ 1 / 2 ^ (exponent i - 8) := by
  refine (pr_mono ?_).trans (Fixed.any_short_le sites xs hk)
  rintro ω ⟨j, short⟩
  exact ⟨j, ((order j ω).short_iff ω).mp short⟩

open ShortCost ShrincsGolfCandidate.Match.Shp

/-- The same 81 + 81 address split as `ShortCost.split`. -/
def ht1Order : LazyPair.Tape 162 (Fin 162) :=
  (fun j => finSumFinEquiv (m := 81) (n := 81) (Sum.inl (j : Fin 81)),
   fun j => finSumFinEquiv (m := 81) (n := 81) (Sum.inr (j : Fin 81)))

def ht1 (ω : ShortCost.Tape k) (t : ℕ) :=
  scan (fun v => (⟨v.2.val % 17, Nat.mod_lt _ (by decide)⟩ : Fin 17)) (entries ht1Order ω) t

theorem ht1_reads (ω : ShortCost.Tape k) (t : ℕ) :
    (ht1 ω t).reads = Pair.used 162 t (ShortCost.labels ω) := by
  unfold ht1
  rw [reads_eq]
  apply congrArg (Pair.used 162 t)
  rfl

/-- Each child is charged for exactly the entries in its final buffer,
including the extra left read on an odd stop. This covers a short output
as well as a successful join. -/
theorem ht1_cost {A V : Type} [Nonempty A] [Fintype A] [DecidableEq A]
    [Fintype V] [DecidableEq V] (π : V → A) (res : ∀ b, A → Fin (2^b))
    (left right : Orc A V child) (gl : Goodn π res child left)
    (gr : Goodn π res child right) {t : ℕ} (hk : 2^119 ≤ k)
    (ht : t ≤ (widths 1).get 6) :
    𝔼 ω : ShortCost.Tape k, rate ^ (let a := ht1 ω t
      a.reads + lzy π res child a.left.length left + lzy π res child a.right.length right) ≤
      rate ^ 159 := by
  refine le_of_eq_of_le ?_ (raw_full_bound π res left right gl gr hk ht)
  refine expect_congr rfl fun ω _ => ?_
  have h : (ht1 ω t).left.length = ((ht1 ω t).reads + 1)/2 ∧
      (ht1 ω t).right.length = (ht1 ω t).reads/2 := by
    unfold ht1
    exact demands _ _ _
  simp only [h.1, h.2, ht1_reads]

#print axioms address_count
#print axioms Order.output_length
#print axioms Order.short_iff
#print axioms any_short_le
#print axioms ht1_reads
#print axioms ht1_cost

end Uniform2752.LazyPair
