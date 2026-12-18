import Uniform2754OrdinaryHistoryProbePickBandsLine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


open PhysicalRanks

def tested (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :=
  avg fun z => Masks.ind (Paths.offerAt b.val (r.atom 1) z ≤ testRank b.val a x)

def lineWeight (v : Status) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :=
  Masks.ind (gate v A D r) *
    (unitFee v r * (if r.wide then n else 1)) * tested b a x r

def maskProduct (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (n : ℚ) (F : ℕ → ℚ) :=
  avg fun a => ∑ x : Masks.Mask,orientation m x *
    evaluateLine F (∏ j,line (g j) u b.val
      (lineWeight (g j) (j∈S) (j∈layer b.val 2 g) n b a x))

def cut (g : H → Status) (b : Fin 11) (S : Finset H) (r : H → Run) :=
  Masks.ind (∀ j,gate (g j) (j∈S) (j∈layer b.val 2 g) (r j))

theorem lineSum (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (n : ℚ) (F : ℕ → ℚ) :
    maskProduct g u b m S n F =
      ∑ r ∈ Wide.available u b.val g,
        cut g b S r * tariff g r n * History2754.coeff b (Choice.plain ∘ r) m *
          F (live (moved b.val g r)).card := by
  unfold maskProduct
  simp_rw [←evaluateProduct,mul_sum]
  conv_lhs =>
    arg 1
    ext a
    rw [sum_comm]
  have dist {A B : Type} [Fintype A] (s : Finset B) (f : A → B → ℚ) :
      avg (fun a => ∑ i ∈ s,f a i) = ∑ i ∈ s,avg (fun a => f a i) := by
    unfold avg
    rw [sum_comm,sum_div]
  rw [dist]
  refine sum_congr rfl fun r _ => ?_
  rw [History2754.coeff,←avgTimes,←avgRight]
  apply congrArg avg
  funext a
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [cut,Masks.allProduct,tariff,lineWeight,prod_mul_distrib,tested,
    Function.comp_apply,Choice.run]
  ring

theorem sliceEq (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (F : ℕ → ℚ) :
    slice g u b m S F = (maskProduct g u b m S 0 F + maskProduct g u b m S 2 F)/2 := by
  rw [lineSum,lineSum,←sum_add_distrib,sum_div,slice,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [cut,gateEq sub,whenPaid,unitTransition]
  by_cases e : entered g r = S
  · by_cases v : allowed g b.val r
    · simp only [Masks.ind,e,v,and_self,if_true]
      ring
    simp [Masks.ind,e,v]
  simp [Masks.ind,e]

#print axioms sliceEq
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem testedDark (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) :
    tested b a x .dark = 1 := by
  have : Nonempty (Fin (radix b.val)) := ⟨a⟩
  have ok (z : Fin (radix b.val)) :
      Paths.offerAt b.val (Run.dark.atom 1) z ≤ testRank b.val a x := by
    intro i
    have neq : 4 ≠ i.val := by omega
    simp [Paths.offerAt,Run.atom,Paths.select,neq]
  simp only [tested,Masks.ind,if_pos (ok _),avgConst]

def row (v : Status) (u : ℕ) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) :=
  line v u b.val (lineWeight v A D n b a x)

theorem idleLine (v : Status) (off : v.live=false) (u : ℕ) (D : Prop)
    (n : ℚ) (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) :
    row v u False D n b a x = 1 := by
  have dark : Run.dark ∈ (Paired.menu v u b.val).toFinset := by
    simp [Paired.menu,off]
  unfold row line
  rw [sum_eq_single_of_mem .dark dark]
  · simp [lineWeight,gate,Masks.ind,testedDark,unitFee,Run.wide,still,off]
  intro r _ ne
  simp [lineWeight,gate,Masks.ind,ne,off]

theorem rowEq (v w : Status) (eq : v.live=w.live) (u : ℕ) (A D E : Prop)
    (same : A → (D ↔ E)) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) :
    row v u A D n b a x = row w u A E n b a x := by
  have t (r : Run) : gate v A D r ↔ gate w A E r := by
    unfold gate
    rw [eq]
    by_cases h : A
    · rw [same h]
    simp [h]
  simp only [row,line,Paired.menu,eq,lineWeight,t,unitFee,still]
  rfl

#print axioms idleLine
#print axioms rowEq
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
