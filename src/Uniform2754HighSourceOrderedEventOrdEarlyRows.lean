import Uniform2754HighSourceOrderedEventOrdEarlyAddress

/-! The price and flag constraints on a retained occurrence. The
parent index is needed only for direct-root priority. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

structure Row where
  t : ℕ
  parent : Site
  child : Site
  used : Bool
  left : Bool
  right : Bool

namespace Row
def pin (a : Row) : Pin := (a.t+1,a.child)
def price (E : Field) (a : Row) : ℝ := if a.used then E a.t a.child else 1
def marks (A : Finset Pin) (a : Row) : List Pin :=
  if a.used ∧ a.pin ∈ A then [a.pin] else []
def ok (R : ℕ → Slice) (A : Finset Pin) (a : Row) : Prop :=
  (a.used = true ↔ a.left = true ∨ a.right = true ∨ (a.pin ∈ A ∧ a.used = true)) ∧
  (a.used = true → a.pin ∈ A → (gates R A).legal a.t a.parent a.child)

def models (R : ℕ → Slice) (E : Field) (A : Finset Pin) (l : List Row) (w : Choice) : Prop :=
  (∀ a ∈ l, ok R A a) ∧ (l.map (price E)).prod = w.cost ∧ l.flatMap (marks A) = w.pins

variable {R : ℕ → Slice} {E : Field} {A W : Finset Pin} {t n : ℕ} {x c : Site}

theorem merge {l r : List Row} {u v : Choice} (hl : models R E A l u) (hr : models R E A r v) :
    models R E A (l ++ r) (both u v) := by
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hl.1 a) (hr.1 a), ?_, ?_⟩
  · rw [List.map_append, List.prod_append, hl.2.1, hr.2.1]; rfl
  · rw [List.flatMap_append, hl.2.2, hr.2.2]; rfl

def sub : Shape → Bool → Shape
  | off, _ => off
  | on l _, false => l
  | on _ r, true => r

def rows (R : ℕ → Slice) (W : Finset Pin) : ℕ → ℕ → Site → Site → Shape → List Row
  | 0, _, _, _, _ => []
  | n+1, t, x, c, z =>
    if retained R W (n+1) t c then
      ⟨t,x,c,z.active [],z.active [false],z.active [true]⟩ ::
      (rows R W n (t+1) c (step c false) (sub z false) ++
       rows R W n (t+1) c (step c true) (sub z true))
    else []

theorem extend {l : List Row} {w : Choice} {a : Row}
    (ha : ok R A a) (hl : models R E A l w) :
    models R E A (a::l) (both ⟨marks A a, price E a⟩ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ha
    exact hl.1 y h
  · rw [List.map_cons,List.prod_cons,hl.2.1]; rfl
  · rw [List.flatMap_cons,hl.2.2]; rfl

theorem off_rows (n t : ℕ) (x c : Site) :
    models R E A (rows R W n t x c off) idle := by
  induction n generalizing t x c with
  | zero => simp [rows, models, idle]
  | succ n ih =>
    rw [rows]
    split
    · have h := merge (ih (t+1) c (step c false)) (ih (t+1) c (step c true))
      let a : Row := ⟨t,x,c,false,false,false⟩
      have ho : ok R A a := by simp [ok,a]
      have hk := extend ho h
      simpa only [sub,Shape.active,marks,a,price, false_and, Bool.false_eq_true, if_false,
        idle,both,List.nil_append,mul_one] using hk
    · simp [models,idle]

theorem used_iff (z : Shape) : z.active [] = true ↔ z ≠ off := by
  cases z <;> simp [Shape.active]

theorem rows_visit (ha : A ⊆ W) {z : Shape} (hz : z ∈ trees n)
    (hc : (visit R E A z t x c).cost ≠ 0) :
    models R E A (rows R W n t x c z) (visit R E A z t x c) := by
  induction n generalizing t x c z with
  | zero =>
    have he : z = off := by simpa [trees] using hz
    subst z
    exact off_rows _ _ _ _
  | succ n ih =>
    cases z with
    | off => exact off_rows _ _ _ _
    | on l r =>
      have hret := retained_of_cost ha hz hc (by simp)
      obtain ⟨hl,hr⟩ := on_mem.mp hz
      obtain ⟨hn,hv,hcl,hcr⟩ := visit_valid hc
      let a : Row := ⟨t,x,c,true,l.active [],r.active []⟩
      have ho : ok R A a := by
        by_cases h : (t+1,c) ∈ A
        · rw [if_pos h] at hv
          simp [ok,a,pin,h,hv]
        rw [if_neg h] at hv
        simp only [ok,a,pin,true_iff,used_iff]
        exact ⟨by tauto, fun _ hm => False.elim (h hm)⟩
      have ht := extend ho (merge (ih hl hcl) (ih hr hcr))
      rw [rows, if_pos hret, visit]
      rw [if_pos (And.intro hn hv)]
      simpa only [sub,Shape.active,marks,a,price,pin,true_and,if_true] using ht

#print axioms rows_visit

end Row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
