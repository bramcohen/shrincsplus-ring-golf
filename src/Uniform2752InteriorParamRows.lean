import Uniform2752InteriorParamDraw
import Uniform2752InteriorParamStrings

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1200000

section
variable {k : Fin 3} {q n : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    {Y : Type}

def splitDraw (F : Family k q) (c : Case) (u : Program.Trace State 11)
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y)
    (z : ∀ i, B i) (x : Y) (a : Bucket q) (r : Ticket) :=
  ∑ t ∈ (members F c u).filter (fun t => code t a r = z ∧ F.mass t a r ≠ 0)
      with pair t a r = x, F.mass t a r

theorem split_exact (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y) (S : Finset Y)
    (into : ∀ t ∈ members F c u, ∀ a r, F.mass t a r ≠ 0 → pair t a r ∈ S)
    (z : ∀ i, B i) (a : Bucket q) (r : Ticket) :
    parts F c u code z a r = ∑ x ∈ S, splitDraw F c u code pair z x a r := by
  unfold splitDraw parts
  have maps : ∀ t ∈ (members F c u).filter (fun t => code t a r = z ∧ F.mass t a r ≠ 0),
      pair t a r ∈ S := fun t ht => into t (mem_filter.mp ht).1 a r (mem_filter.mp ht).2.2
  rw [sum_fiberwise_of_maps_to maps (fun t => F.mass t a r)]
  symm
  apply sum_subset
  · intro t ht
    obtain ⟨mem,eq,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,eq⟩
  · intro t ht out
    exact Classical.byContradiction fun ne => out (mem_filter.mpr
      ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,ne⟩)

def choices (q c : ℕ) (guards : Finset Y) :=
  powersetCard c (univ : Finset (Fin q)) ×ˢ guards

theorem outerCost_sum (live : supported F c u) (n : ℕ) (guards : Finset Y)
    (guardWeight : Y → ℚ) (G : ℕ → ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (endCap : ∑ y ∈ guards, guardWeight y ≤ terminal G (vert u.1 u.2 (Fin.last 11)))
    (L : ℚ) (pos : 0 ≤ L) :
    (∑ x ∈ choices q u.1.2.2.1.val guards,
      ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * guardWeight x.2 * L) ≤
      ((program n q G w).init u.1 * (program n q G w).guard
        (vert u.1 u.2 (Fin.last 11))) * L := by
  obtain ⟨x,hx,_⟩ := live
  have init : u.1 = start u.1.2.2.1 := by
    rw [← (mem_filter.mp hx).2]
    rfl
  unfold choices
  rw [← sum_mul,sum_product]
  have startBill : (program n q G w).init u.1 =
      ∑ _ ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)),
        ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) := by
    change initial n q u.1 = _
    rw [initial,if_pos init]
    simp [Boundary.binomial,card_powersetCard]
  rw [startBill]
  apply mul_le_mul_of_nonneg_right _ pos
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left endCap (by positivity)
end

variable {k : Fin 3} {q n : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    {Y : Type} {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}

theorem TokenSlice.weaken {f : Draw q} {a b : ℚ} (s : TokenSlice k f a) (le : a ≤ b) :
    TokenSlice k f b := by
  cases s with
  | ofRecords D fallback p g common cap nn cover positive h b0 geom hit budget price =>
    exact .ofRecords D fallback p g common cap nn cover positive h b0 geom hit budget (price.trans le)

structure StringData (F : Family k q) (c : Case) (u : Program.Trace State 11)
    (n : ℕ) (G : ℕ → ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (B : Fin 11 → Type) [∀ i, Fintype (B i)] (Y : Type) where
  law : ∀ i, StringLaw (B i)
  fit : ∀ i, (law i).price ≤ rowWeight u (program n q G w) i
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  pair : Desc k q → Bucket q → Ticket → Finset (Fin q) × Y
  guards : Finset Y
  weight : Y → ℚ
  guardCap : ∑ y ∈ guards, weight y ≤ terminal G (vert u.1 u.2 (Fin.last 11))
  into : ∀ t ∈ members F c u, ∀ a r, F.mass t a r ≠ 0 →
    pair t a r ∈ choices q u.1.2.2.1.val guards
  price : ∀ z : ∀ i, B i, ∀ x ∈ choices q u.1.2.2.1.val guards,
    ∃ cost, TokenSlice k (splitDraw F c u code pair z x) cost ∧
      cost ≤ ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * weight x.2 * ∏ i, (law i).weight (z i)

def StringData.rows (d : StringData F c u n G w B Y) (live : supported F c u) :
    TokenRows F c (program n q G w) u B (Finset (Fin q) × Y) where
  code := d.code
  w i := (d.law i).weight
  pos i := (d.law i).pos
  localBound i := (d.law i).bound.trans (d.fit i)
  active _ := choices q u.1.2.2.1.val d.guards
  draw := splitDraw F c u d.code d.pair
  cost z x := ((n-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * d.weight x.2 * ∏ i, (d.law i).weight (z i)
  cover z a r := (split_exact d.code d.pair _ d.into z a r).le
  records z x hx := by
    obtain ⟨_,s,le⟩ := d.price z x hx
    exact s.weaken le
  outerCost z := outerCost_sum live n d.guards d.weight G w d.guardCap _
    (prod_nonneg fun i _ => (d.law i).pos (z i))

theorem rowsAtStrings
    (data : ∀ v : Program.Trace State 11, supported F c v →
      ∃ (A : Fin 11 → Type) (_ : ∀ i, Fintype (A i)) (Z : Type),
        Nonempty (StringData F c v n G w A Z)) :
    RowsAt F c (program n q G w) := by
  intro v live
  obtain ⟨A,fin,Z,⟨d⟩⟩ := data v live
  exact ⟨A,fin,Finset (Fin q) × Z,⟨d.rows live⟩⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
