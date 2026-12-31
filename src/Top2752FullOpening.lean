import Top2752LostBound
import Top2752Open

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf merkleNodeOf_toNat InMerkle)
set_option autoImplicit false
set_option maxRecDepth 8000

/-! ### Value bounds and HT3 leaf openings for `fullPass` -/

theorem fullPass_picked (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (fullPass T) = some (a, b)) :
    a.val.toNat < 131 * 2 ^ 120 ∧ b.val.toNat < 131 * 2 ^ 120 ∧
      a.val.toNat % 2 ^ 120 % 2 ^ 19 = b.val.toNat % 2 ^ 120 % 2 ^ 19 := by
  obtain ⟨va, vb, ag⟩ := fullPass_valid h T e
  have sa := (route_small h T _ a [] va).1
  have sb := (route_small h T _ b [] vb).1
  have m : modulus 1 = 2 ^ 19 := rfl
  unfold agree at ag
  rw [m] at ag
  exact ⟨sa, sb, beq_iff_eq.mp ag⟩

theorem open3_fullPass_ok (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (fullPass T) = some (a, b)) (lf : Nat) (hlf : lf < 412) :
    ∃ n v, (open3 (a, b) lf).leaf = some (heapOf lf, n, v) ∧
      n < 5 ∧ v = merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default))) ∧
      rebuild h v (open3 (a, b) lf).steps = (open3 (a, b) lf).top ∧
      (open3 (a, b) lf).top.toNat % 2 ^ 120 % 2 ^ 19 =
        (open3 (a, b) lf).topSib.toNat % 2 ^ 120 % 2 ^ 19 ∧
      (open3 (a, b) lf).steps.map ClimbStep.j = ancestors (heapOf lf) ∧
      (∀ s ∈ (open3 (a, b) lf).steps,
        s.cur.toNat % 2 ^ 120 % modulus s.j = s.sib.toNat % 2 ^ 120 % modulus s.j ∧
        InMerkle s.cur ∧ InMerkle s.sib) ∧
      InMerkle (open3 (a, b) lf).top ∧ InMerkle (open3 (a, b) lf).topSib := by
  obtain ⟨va, vb, ag⟩ := fullPass_valid h T e
  obtain ⟨hr, hleaf, _⟩ := heap_routes ⟨lf, hlf⟩
  have m : modulus 1 = 2 ^ 19 := rfl
  have agr : a.val.toNat % 2 ^ 120 % 2 ^ 19 = b.val.toNat % 2 ^ 120 % 2 ^ 19 := by
    unfold agree at ag; rw [m] at ag; exact beq_iff_eq.mp ag
  have key : ∀ (S : Shape) (c : Tree), Tree.Valid h T S c →
      S.route (rest lf) = some (ancestors (heapOf lf), heapOf lf) →
      ∃ n v, (c.route (rest lf)).2 = some (heapOf lf, n, v) ∧
        n < 5 ∧ v = merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default))) ∧
        rebuild h v (c.route (rest lf)).1 = c.val ∧
        (c.route (rest lf)).1.map ClimbStep.j = ancestors (heapOf lf) ∧
        ∀ s ∈ (c.route (rest lf)).1,
          s.cur.toNat % 2 ^ 120 % modulus s.j = s.sib.toNat % 2 ^ 120 % modulus s.j ∧
          InMerkle s.cur ∧ InMerkle s.sib := by
    intro S c vc hS
    obtain ⟨n, v, hc⟩ := route_reach h T S c (rest lf) vc hS
    obtain ⟨rb, ra, rs, hn, hv⟩ := route_facts h T S c (rest lf) vc hc
    rw [hS] at rs
    have js : ancestors (heapOf lf) = (c.route (rest lf)).1.map ClimbStep.j :=
      (Prod.mk.inj (Option.some.inj rs)).1
    have sm := route_small h T S c (rest lf) vc
    refine ⟨n, v, hc, hn, ?_, rb, js.symm, fun s hs => ⟨ra s hs, sm.2 s hs⟩⟩
    rw [hv, hleaf]
  have sa := route_small h T _ a [] va
  have sb := route_small h T _ b [] vb
  unfold open3
  cases hs : side lf with
  | false =>
    rw [hs] at hr
    obtain ⟨n, v, k0, k1, k2, k3, k4, k5⟩ := key _ a va hr
    exact ⟨n, v, k0, k1, k2, k3, agr, k4, k5, sa.1, sb.1⟩
  | true =>
    rw [hs] at hr
    obtain ⟨n, v, k0, k1, k2, k3, k4, k5⟩ := key _ b vb hr
    exact ⟨n, v, k0, k1, k2, k3, agr.symm, k4, k5, sb.1, sa.1⟩

end Alias29.U2752.Top

#print axioms Alias29.U2752.Top.fullPass_picked
#print axioms Alias29.U2752.Top.open3_fullPass_ok
