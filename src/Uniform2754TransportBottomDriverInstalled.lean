import Uniform2754TransportBottomDriverClosure
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord))
    (pg : Programs sz) (sk : SecretKey) (h : Hash) (T : Table) (t : Raw sz Bool)

/-- Remaining obligations only concern signing and fresh reads with no
examined middle match. All other callbacks are supplied by install. -/
def Outside (s : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match s.1.1 with
  | .done _ => True
  | .ask q _ => cached q s.1.2 = none → (∀ o, ¬Matches w a u x q o) →
      p.answer s.1.2 q (PublicRun.visible x s.2) = h q
  | .sign m _ =>
      p.sign s.1.2 m (PublicRun.visible x (((install w a u draw p).machine t).merge s)) =
        evalWithAnswerFn h (pg .sign (sk,m))

theorem installed (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw) (i : ℕ)
    (ok : Outside w a u draw p pg sk h t (real pg sk h (install w a u draw p) t i)) :
    Correct w a u (original (w.build a u)) pg sk h (install w a u draw p) t
      (real pg sk h (install w a u draw p) t i) := by
  have ready : Forward (real pg sk h (install w a u draw p) t i).2 := by
    rw [accessible w a u draw p pg sk h t i]
    exact public_forward _ _
  generalize real pg sk h (install w a u draw p) t i = s at ok ready ⊢
  rcases s with ⟨⟨z,es⟩,r⟩
  cases z with
  | done => trivial
  | sign => exact ok
  | ask q k =>
    intro fresh clear
    apply resolver_eq w a u h T draw consistent ht fibers q r _ clear _ (ok fresh)
    intro o seen j hj
    subst o
    exact ready j (w.clear_inputs a u r j seen.2.1 seen.2.2.1)

variable (tp : Coins) (adv : Adversary sz) (pk : PublicKey)

theorem installed_transfer (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw)
    (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) (Q : ℕ)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q)
    (good : let t := compile pg adv tp pk
            let s := install w a u draw p
            ∀ i : Fin (Q-2), real pg sk h s t i.val =
              (s.machine t).run (original (w.build a u)) i.val →
              Outside w a u draw p pg sk h t (real pg sk h s t i.val)) :
    let t := compile pg adv tp pk
    let x := original (w.build a u)
    let run := (install w a u draw p).machine t
    (run.run x (Q-2)).1 = (.done true,(Raw.eval h pg sk t).2.2.reverse) ∨
    ∃ i : Fin (Q-2), Action.Clash w (run.action i.val) a u x :=
  transfer w a u _ pg sk h (install w a u draw p) tp adv pk kg floor low Q win
    (fun i same => installed w a u draw p pg sk h T _ consistent ht fibers i.val (good i same))

#print axioms installed_transfer
end
end Uniform2754.Compiler
