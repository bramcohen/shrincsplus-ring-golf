import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorFoldLaw
import Uniform2752InteriorHistoryProgram

open scoped Classical
set_option autoImplicit false

/-! An exact regrouping of whole trace fibers. History indices may
depend on the original draw. All upper bounds are taken after that
regrouping, so different permitted labelings never cost a supremum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
noncomputable section
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {q : ℕ} (F : Family k q) (c : Case) (u : Program.Trace State 11)
    {Ω : Type} [Fintype Ω]

def members := (F.toPaths.members selected c).filter fun x => trace c x = u

def parts (code : Desc k q → Bucket q → Ticket → Ω) (z : Ω) (a : Bucket q) (r : Ticket) :=
  ∑ x ∈ members F c u with code x a r = z, F.mass x a r

def portion (code : Desc k q → Bucket q → Ticket → Ω) (z : Ω) :=
  avg (fun a => avg (parts F c u code z a)) * ((16 * 2^k.val : ℚ)^q * 2^200)

theorem sum_parts (code : Desc k q → Bucket q → Ticket → Ω) (a : Bucket q) (r : Ticket) :
    ∑ z, parts F c u code z a r = ∑ x ∈ members F c u, F.mass x a r :=
  sum_fiberwise_of_maps_to (fun x _ => mem_univ (code x a r)) (fun x => F.mass x a r)

theorem sum_portions (code : Desc k q → Bucket q → Ticket → Ω) :
    ∑ z, portion F c u code z = ∑ x ∈ members F c u, fee F x := by
  unfold portion fee price
  rw [← sum_mul,← sum_mul]
  congr 1
  rw [← avg_fsum,← avg_fsum]
  refine congrArg avg (funext fun a => ?_)
  rw [← avg_fsum,← avg_fsum]
  exact congrArg avg (funext fun r => sum_parts F c u code a r)

variable {B : Fin 11 → Type} [∀ i, Fintype (B i)]

def rowWeight (g : Program State) (i : Fin 11) :=
  g.w i.val (vert u.1 u.2 i.castSucc) (u.2 i)

theorem block_product (g : Program State) (w : ∀ i, B i → ℚ)
    (pos : ∀ i t, 0 ≤ w i t)
    (localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i) :
    (∑ z : ∀ i, B i, ∏ i, w i (z i)) ≤ pathW g.w 0 u.1 u.2 := by
  rw [← Fintype.prod_sum]
  simp only [pathW,Nat.zero_add]
  exact prod_le_prod (fun i _ => sum_nonneg (fun t _ => pos i t)) (fun i _ => localBound i)

/-- Sum over initial labels, guard orders and all histories associated
with a fixed tuple of block choices before using the product bound. -/
theorem fiber_payment (g : Program State)
    (code : Desc k q → Bucket q → Ticket → Ω) (block : Ω → ∀ i, B i)
    (w : ∀ i, B i → ℚ) (pos : ∀ i t, 0 ≤ w i t)
    (localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i)
    (external : 0 ≤ g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11)))
    (grouped : ∀ z, ∑ j with block j = z, portion F c u code j ≤
      (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i)) :
    (∑ x ∈ members F c u, fee F x) ≤ g.product u := by
  rw [← sum_portions F c u code,
    ← sum_fiberwise_of_maps_to (fun j _ => mem_univ (block j))]
  refine (sum_le_sum fun z _ => grouped z).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (block_product u g w pos localBound) external).trans_eq
    (by unfold Program.product; ring)

#print axioms sum_parts
#print axioms sum_portions
#print axioms block_product
#print axioms fiber_payment
end

/-! Carrying survivors requires only fibrewise injectivity of the
suffix code, even when the indexing order depends on the prefix. -/
noncomputable section
open Finset Bands
set_option maxHeartbeats 800000


variable {X Y Z : Type} [Fintype Y]

theorem carry (S : Finset X) (first : X → Y) (rest : X → Z)
    (T : Y → Finset Z) (w : Y → ℚ) (v : Y → Z → ℚ) (cost : X → ℚ) (V : ℚ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, first x = first y → rest x = rest y → x = y)
    (mem : ∀ x ∈ S, rest x ∈ T (first x))
    (pos : ∀ y, 0 ≤ w y) (nn : ∀ y, ∀ z ∈ T y, 0 ≤ v y z)
    (step : ∀ x ∈ S, cost x ≤ w (first x) * v (first x) (rest x))
    (suffix : ∀ y, ∑ z ∈ T y, v y z ≤ V) :
    ∑ x ∈ S, cost x ≤ (∑ y, w y) * V := by
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (first x)) cost,sum_mul]
  refine sum_le_sum fun y _ => ?_
  let F := S.filter fun x => first x = y
  have unique : Set.InjOn rest F := by
    intro a ha b hb eq
    exact inj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  have sub : F.image rest ⊆ T y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← (mem_filter.mp hx).2]
    exact mem x (mem_filter.mp hx).1
  have bound := (sum_le_sum_of_subset_of_nonneg sub
    (fun z hz _ => nn y z hz)).trans (suffix y)
  rw [sum_image unique] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (pos y))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨inS,e⟩ := mem_filter.mp hx
  simpa only [e] using step x inS

#print axioms carry
end

/-! The scaled schedule comparison for a single selected case. -/
noncomputable section
open Finset Bands
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur Bands.Boundary
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open _root_.Alias29.Digest (Ticket)

variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case} {f : Kernel}

def Blocks (F : Family k q) (c : Case) (g : Program State) : Prop :=
  ∀ u : Program.Trace State 11,
    ∃ (Ω : Type) (_ : Fintype Ω) (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i))
      (code : Desc k q → Bucket q → Ticket → Ω) (block : Ω → ∀ i, B i)
      (w : ∀ i, B i → ℚ),
      (∀ i t, 0 ≤ w i t) ∧
      (∀ i, ∑ t, w i t ≤ rowWeight u g i) ∧
      (∀ z, ∑ j with block j = z, portion F c u code j ≤
        (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i))

variable {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}

theorem Blocks.full {n : ℕ} (h : Blocks F c (program n q G w))
    (pos : ∀ a b, 0 ≤ G a b) : FullPayment F c (program n q G w) := by
  intro u
  obtain ⟨Ω,fo,B,fb,code,block,t,ht,localBound,grouped⟩ := h u
  refine fiber_payment F c u _ code block t ht localBound ?_ grouped
  apply mul_nonneg
  · simp only [program,initial]
    split <;> positivity
  · simp only [program,terminal]
    split
    · exact mul_nonneg (pos _ _) (by positivity)
    · exact le_rfl

def handoff : ℚ := 257 / 256

/-- The reserve test also forces the reserve to vanish at H = 0. -/
theorem share_bound {α : Type} (S : Finset α) (N d t : α → ℕ) {H R : ℕ}
    (pos : ∀ s ∈ S, 0 < d s)
    (piece : ∀ s ∈ S, 65535 * N s ≤ t s * d s * H)
    (shares : ∑ s ∈ S, t s ≤ 65790) (reserve : 65792 * R ≤ H) :
    (∑ s ∈ S, (N s : ℚ) / d s) + R ≤ handoff * H := by
  have cap : (∑ s ∈ S, (N s : ℚ) / d s) ≤ 65790 * (H : ℚ) / 65535 := by
    have sum : (∑ s ∈ S, (t s : ℚ)) ≤ 65790 := by exact_mod_cast shares
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right sum (Nat.cast_nonneg H)) (by norm_num))
    rw [sum_mul,sum_div]
    refine sum_le_sum fun s hs => ?_
    have den : (0 : ℚ) < d s := by exact_mod_cast pos s hs
    rw [div_le_div_iff₀ den (by norm_num),mul_comm _ (65535 : ℚ),mul_right_comm (t s : ℚ)]
    exact_mod_cast piece s hs
  have extra : 65792 * (R : ℚ) ≤ H := by exact_mod_cast reserve
  unfold handoff
  linarith only [cap,extra]

theorem mode_bound {α : Type} (S : Finset α) (w cost upper : α → ℚ)
    (nn : ∀ a ∈ S, 0 ≤ w a) (cap : ∀ a ∈ S, cost a ≤ handoff * upper a) :
    ∑ a ∈ S, w a * cost a ≤ handoff * ∑ a ∈ S, w a * upper a := by
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_left_comm handoff]
  exact mul_le_mul_of_nonneg_left (cap a ha) (nn a ha)

#print axioms share_bound
#print axioms mode_bound

theorem schedule_bound {p : Inputs} {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ}
    (i : Fin 11) (n : ℕ) (h : Ends n q p G) (hq : q ≤ 28) (pos : ∀ a b, 0 ≤ G a b)
    (fit : EntryFit p.den p.blocks phys) (mix : MixFit p.front p.blocks H)
    (w0 : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (blocks : Blocks F c (program n q G w))
    (first : ∀ s, PhysicalDate phys H p (scaled (program n q G w) i handoff) addr i.val s)
    (other : ∀ b, b < 11 → b ≠ i.val → ∀ s, PhysicalDate phys H p (program n q G w) addr b s)
    (recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial)
    (ev : p.roundedValue = some (f k q c (previous k q c))) :
    avg (fun b => avg (F.toPaths.sched selected c b)) ≤ handoff * kernelCost f k q c := by
  have hr : 0 < handoff := by norm_num [handoff]
  refine scaled_bound i handoff (program n q G w) hr rfl (blocks.full pos) h.blocks
    (program_checked (w := (scaled (program n q G w) i handoff).w) h hq (pos 0 0) fit mix ?_ ?_)
    recur ev
  · intro b s x hb
    change 0 ≤ w b s x / (if b = i.val then handoff else 1)
    exact div_nonneg (w0 b s x hb) (by split <;> first | exact hr.le | exact zero_le_one)
  · intro b hb s
    by_cases e : b = i.val
    · subst b
      exact first s
    · exact scaled_other e (other b hb e s)

#print axioms Blocks.full
#print axioms schedule_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
