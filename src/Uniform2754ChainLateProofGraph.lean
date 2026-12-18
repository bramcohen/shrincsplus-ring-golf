import Uniform2754ChainLateProofDecode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

structure Node where
  l : ℤ
  r : ℤ
  keys : ℕ
  price : ℕ

def next (a : Node) (i : ℕ) := (a.keys >>> (13*i)) % 8192
def child (h : ℕ) (a : Node) (i : ℕ) := R h i (tile h a.r i).2

def check (h : ℕ) (f : ℕ → Node) (j : ℕ) : Bool :=
  let a := f j
  (List.range h).all (fun i =>
    if Cover.legal h a.l a.r i then
      let q := next a i
      decide (q < j ∧ (f q).l = a.r ∧ (f q).r = child h a i)
    else true) &&
  decide (a.price = (if a.r = size h then 1 else 0) + radix *
    ((List.range h).map (fun i => if Cover.legal h a.l a.r i then
      (f (next a i)).price % radix^30 else 0)).sum)

theorem sound {h N : ℕ} {f : ℕ → Node} (hh : h ≤ 11)
    (ok : ∀ j : Fin N, check h f j.val = true) (j : ℕ) (hj : j < N) :
    (f j).price = packed h (f j).l (f j).r 31 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have u := ok ⟨j,hj⟩
    change check h f j = true at u
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at u
    rw [u.2,join _ _ _ hh,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    refine congrArg (fun x : ℕ => (if (f j).r = size h then 1 else 0) + radix * x) ?_
    apply sum_congr rfl
    intro i hi
    by_cases e : Cover.legal h (f j).l (f j).r i
    · have v := u.1 i (mem_range.mp hi)
      simp only [e,if_true,decide_eq_true_eq] at v
      simp only [if_pos e,ih _ v.1 (lt_trans v.1 hj),v.2.1,v.2.2,child]
    simp [e]
#print axioms sound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
