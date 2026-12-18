import Uniform2754TransportBottomDriverService
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {D : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz D)

theorem walk_done (t : Raw sz Bool) (es : History sz) (r : D → Bool) (n : ℕ)
    (enough : (Raw.eval h pg sk t).2.2.length ≤ n) :
    (walk pg sk h p ((t,es),r) n).1 =
      (.done (Raw.eval h pg sk t).1,(Raw.eval h pg sk t).2.2.reverse ++ es) := by
  induction n generalizing t es r with
  | zero =>
    cases t <;> simp [Raw.eval] at enough; rfl
  | succ n ih =>
    rw [walk]
    cases t with
    | done a =>
      exact ih (.done a) es _ (by simp [Raw.eval])
    | ask q k =>
      simp only [Raw.eval,List.length_cons,Nat.succ_le_succ_iff] at enough
      simp only [Raw.eval,follow,honest,List.reverse_cons,List.append_assoc,
        List.singleton_append]
      exact ih _ _ _ enough
    | sign m k =>
      simp only [Raw.eval,List.length_cons,Nat.succ_le_succ_iff] at enough
      simp only [Raw.eval,follow,honest,List.reverse_cons,List.append_assoc,
        List.singleton_append]
      exact ih _ _ _ enough

variable (tp : Coins) (adv : Adversary sz) (pk : PublicKey)

theorem terminal (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) (Q : ℕ)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q) :
    let t := compile pg adv tp pk
    (real pg sk h p t (Q-2)).1 = (.done true,(Raw.eval h pg sk t).2.2.reverse) := by
  obtain ⟨ok,n⟩ := paid pg h tp sk adv pk kg floor low Q win
  dsimp only [real]
  rw [walk_done pg sk h p _ [] (fun _ => false) (Q-2) (n.trans (by omega)),ok,List.append_nil]

#print axioms terminal
end
end Uniform2754.Compiler
