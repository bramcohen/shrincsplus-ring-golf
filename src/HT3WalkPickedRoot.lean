import Top2752Recovery

/-! Statement and proofs; built by the lead before landing.

When the first pass of the full scan picks an offer, the root pair of the full scan is that offer. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

theorem picked_root {h : Hash} {sk : SecretKey} {p : Node × Node} {a b : Tree}
    (hroot : evalWithAnswerFn h (root scanFull sk) = some p)
    (first : evalWithAnswerFn h (firstPass (triples (evalWithAnswerFn h (leaves sk)))) =
      .picked a b) :
    (a.val, b.val) = p := by
  have full : evalWithAnswerFn h (fullPass (triples (evalWithAnswerFn h (leaves sk)))) =
      some (a, b) := by
    unfold fullPass
    rw [evalWithAnswerFn_bind, first, evalWithAnswerFn_pure]
  unfold root at hroot
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map] at hroot
  have run : evalWithAnswerFn h (scanFull.run (triples (evalWithAnswerFn h (leaves sk)))) =
      some (a, b) := full
  rw [run] at hroot
  exact Option.some.inj hroot

#print axioms picked_root
end Alias29.U2752.Top
