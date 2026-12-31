import Uniform2752RetainedPaths

/-! RetainedContact2752 §§7–9. Assign each covered draw before
averaging. For the price comparison group by the entire path, not
merely the final flag or survivor count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
open Finset Contacts Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

abbrev Draw (q : ℕ) := Bucket q × Ticket
variable {q j : ℕ} {k : Fin 3}

def unit (x : Draw q) (E : Draw q → Prop) :=
  Masks.ind (E x) / Fintype.card Ticket / Fintype.card (Bucket q)

theorem average (E : Draw q → Prop) :
    prob q (fun a r => E (a,r)) = ∑ x : Draw q, unit x E := by
  rw [Fintype.sum_prod_type]
  simp only [prob,avg,unit,sum_div]

theorem split_flag (E : Draw q → Prop) (tag : Draw q → Bool) (supported : Bool → Prop)
    (valid : ∀ x, E x → supported (tag x)) :
    prob q (fun a r => E (a,r)) =
      ∑ b : Bool, if supported b then prob q (fun a r => E (a,r) ∧ tag (a,r) = b) else 0 := by
  have eq (b : Bool) : (if supported b then
      prob q (fun a r => E (a,r) ∧ tag (a,r) = b) else 0) =
      ∑ x : Draw q, if tag x = b then unit x E else 0 := by
    by_cases hb : supported b
    · rw [if_pos hb,average (fun x => E x ∧ tag x = b)]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : tag x = b <;> simp [unit,Masks.ind,h]
    · rw [if_neg hb]
      symm
      refine sum_eq_zero fun x _ => ?_
      split
      · rename_i h
        have he : ¬ E x := fun hx => hb (h ▸ valid x hx)
        simp [unit,Masks.ind,he]
      · rfl
  simp_rw [eq]
  rw [average E,sum_comm]
  simp

structure Ledger (j : ℕ) where
  I : Type
  [fi : Fintype I]
  t : I → Trial j
  weight : I → ℚ
  nn : ∀ i, 0 ≤ weight i

attribute [instance] Ledger.fi

structure Assignment (E : Draw q → Prop) (L : Ledger j) where
  mass : Draw q → L.I → ℚ
  give : ∀ x, unit x E ≤ ∑ i, mass x i
  receive : ∀ i, ∑ x, mass x i ≤ L.weight i * (L.t i).bill

theorem Assignment.cover {E : Draw q → Prop} {L : Ledger j} (a : Assignment E L) :
    prob q (fun s r => E (s,r)) ≤ ∑ i, L.weight i * (L.t i).bill := by
  rw [average E]
  refine (sum_le_sum fun x _ => a.give x).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => a.receive i

structure Pricing (L : Ledger j) where
  S : Type
  A : Type
  [fs : Fintype S]
  [fa : Fintype A]
  ts : List (Paths.Step S A)
  v : PairVec S
  w : PairVec S
  v0 : 0 ≤ v
  w0 : 0 ≤ w
  route : L.I → Paths.Full ts
  valid : ∀ i, Paths.selected ts (route i)
  charge : ∀ p ∈ univ.image route,
    ∑ i with route i = p, L.weight i * mixture (L.t i).v j (L.t i).price ≤
      Paths.cost v w ts p

attribute [instance] Pricing.fs Pricing.fa

variable {L : Ledger j}

structure Rounding (p : Pricing L) (cap : ℚ) where
  up : ℚ
  down : ℚ
  upper : Paths.total true p.v p.w p.ts ≤ up
  lower : down ≤ Paths.total false p.v p.w p.ts
  numeric : up - down ≤ cap

def assemble {cap : ℚ} {E : Draw q → Prop} (a : Assignment E L)
    (p : Pricing L) (r : Rounding p cap) :
    Branch j (prob q (fun s t => E (s,t))) cap where
  I := L.I
  t := L.t
  weight := L.weight
  nn := L.nn
  cover := a.cover
  outer := Paths.total true p.v p.w p.ts
  inner := Paths.total false p.v p.w p.ts
  expansion := Paths.preimages p.v p.w p.v0 p.w0 p.ts p.route _ p.valid p.charge
  up := r.up
  down := r.down
  upper := r.upper
  lower := r.lower
  numeric := r.numeric

def occurred (k : Fin 3) (q e j : ℕ) (x : Draw q) :=
  deepAt j k q x.1 x.2 ∧ atPeak k false (extra k q) e x.1 x.2

def account {J : Finset ℕ}
    (supported : ℕ → Bool → Prop) (tag : ℕ → ℕ → Draw q → Bool)
    (cap : ℕ → ℕ → Bool → ℚ)
    (valid : ∀ e ∈ endpoints false (extra k q), ∀ j ∈ J, ∀ x,
      occurred k q e j x → supported j (tag e j x))
    (book : ∀ e ∈ endpoints false (extra k q), ∀ j ∈ J, ∀ b, supported j b →
      Σ L : Ledger j, Assignment (fun x => occurred k q e j x ∧ tag e j x = b) L ×
        (Σ p : Pricing L, Rounding p (cap e j b))) : Band k q J where
  supported := supported
  value e j b := prob q (fun a r => occurred k q e j (a,r) ∧ tag e j (a,r) = b)
  cap := cap
  split e he j hj := (split_flag (occurred k q e j) (tag e j) (supported j)
    (valid e he j hj)).le
  quoted e he j hj b hb := by
    obtain ⟨_,a,p,r⟩ := book e he j hj b hb
    exact assemble (q := q) (E := fun x => occurred k q e j x ∧ tag e j x = b) a p r

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained
