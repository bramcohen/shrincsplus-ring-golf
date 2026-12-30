import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndIntervalFill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

private def intervalRow (n c : ℕ) : List ℤ :=
  let d := 1070755200000^(78-n)
  ((lookup candidate78 c).take (n+1-c)).map fun x => Int.ofNat (x/d)

def agreesAt (n : ℕ) (out : Values) : Prop :=
  ∀ c h, (c,h) ∈ leftToCheck n →
    (1020*32400^2:ℤ)^(78-n) * out c h = (get (lookup candidate78 c) h : ℤ)

private def compare (n : ℕ) (out : Values) :=
  (List.range 6).all fun c => (List.range (n+1-c)).all fun h =>
    decide ((1020*32400^2:ℤ)^(78-n) * out c h = (get (lookup candidate78 c) h : ℤ))

private theorem compare_ok {n : ℕ} {out : Values} (e : compare n out = true)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ n) :
    (1020*32400^2:ℤ)^(78-n) * out c h = (get (lookup candidate78 c) h : ℤ) :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp e c (List.mem_range.mpr hc)) h (List.mem_range.mpr (by omega)))

private theorem doneAt {n m : ℕ} {out : Values} (e : compare n out = true) (hm : m ≤ n)
    (c h : ℕ) (mem : (c,h) ∈ leftToCheck m) :
    (1020*32400^2:ℤ)^(78-n) * out c h = (get (lookup candidate78 c) h : ℤ) := by
  have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp mem).1
  exact compare_ok e c h (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).1)
    (hmem.2.2.2.trans hm)

private def output28_0 : List ℤ := eval% intervalRow 28 0
private def output28_1 : List ℤ := eval% intervalRow 28 1
private def output28_2 : List ℤ := eval% intervalRow 28 2
private def output28_3 : List ℤ := eval% intervalRow 28 3
private def output28_4 : List ℤ := eval% intervalRow 28 4
private def output28_5 : List ℤ := eval% intervalRow 28 5
def out28 : Values := fun c h =>
  (([output28_0,output28_1,output28_2,output28_3,output28_4,output28_5][c]?).getD [])[h]?.getD 0
private theorem checked28 : compare 28 out28 = true := by decide +kernel

private def output34_0 : List ℤ := eval% intervalRow 34 0
private def output34_1 : List ℤ := eval% intervalRow 34 1
private def output34_2 : List ℤ := eval% intervalRow 34 2
private def output34_3 : List ℤ := eval% intervalRow 34 3
private def output34_4 : List ℤ := eval% intervalRow 34 4
private def output34_5 : List ℤ := eval% intervalRow 34 5
def out34 : Values := fun c h =>
  (([output34_0,output34_1,output34_2,output34_3,output34_4,output34_5][c]?).getD [])[h]?.getD 0
private theorem checked34 : compare 34 out34 = true := by decide +kernel


theorem agrees34 : agrees 34 out34 := doneAt checked34 (by decide : 34 ≤ 34)
theorem agrees28 : agrees 28 out34 := doneAt checked34 (by decide : 28 ≤ 34)
theorem agreesAt28 : agreesAt 28 out28 := doneAt checked28 (by decide : 28 ≤ 28)

variable {wL wE : ℕ} {L : Cap.Grid}

theorem final34 (d : Deployment 34 wL wE demand L out34) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) :=
  deployBoth d agrees34

theorem final28 (d : Deployment 28 wL wE (fun c h => (c,h) ∈ leftToCheck 28) L out28)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  refine fillD2 ?_ c h hc hh
  intro i j mem
  have bound : i+j ≤ 28 := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.2.2
  exact (deploy_scaled d (by decide) i j bound mem).trans (agreesAt28 i j mem)

#print axioms compare_ok
#print axioms doneAt
#print axioms checked28
#print axioms checked34
#print axioms agrees34
#print axioms agrees28
#print axioms agreesAt28
#print axioms final34
#print axioms final28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
