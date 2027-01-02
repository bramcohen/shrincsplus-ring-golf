import SignLogUpperModelJoin2752

/-! See SignLogUpperModelParts2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}
open Uniform2752.JoinTails (widths moduli)
open UpperModel (all_join charged_join charged square fixedStep upgrade nextShape level agreeAt)
variable {c d m : ℕ} {k : Fin 3} {ds : List (ℕ × ℕ)} {dec : Ans → Label}

theorem models_square (A : Kit (full c t) dec) (le : n ≤ c*c)
    (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (pos : 0 < n) (cap : capacity l a = n) (md : LogHeap.modulus l a = 1)
    (P : AtPos A.Port m (2*j)) (S : AtPos A.Port m (2*j+1))
    (left : Models l (2*a) A P.run) (right : Models l (2*a+1) A S.run) :
    Models l a (square A n le) (combine m j mh jh P S).run := by
  have test : agrees (LogHeap.modulus l a) = fun _ _ => true := by
    rw [md,agrees_eq 1 (by decide) (by decide)]
    funext x y
    simp [agreeAt]
  exact models_pair A A (full n (t+t+n)) (Nat.le_refl n)
    (agree := fun _ _ => true) (fun l r => all_join l r n le) loc mh jh pos cap test P S left right

theorem models_upgrade (k : Fin 3) (d : ℕ) (A : Kit (full c t) labelDec)
    (b : ℕ) (le : t ≤ b) (name : A.Port ↪ Atom) (ok : Models l a A name) :
    Models l a (upgrade k d A b le) name := ok

theorem models_charged (k : Fin 3) (f : Fin 8)
    (A B : Kit (level k (f.val + 1) ((widths k).get f.succ) c t ds) labelDec)
    (le : (widths k).get f.castSucc ≤ n)
    (chg : (widths k).get f.castSucc ≠ n → (moduli k).get f = 512)
    (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (pos : 0 < (widths k).get f.castSucc) (cap : capacity l a = n)
    (md : LogHeap.modulus l a = (moduli k).get f)
    (lo : 0 < (moduli k).get f) (hi : (moduli k).get f ≤ 512)
    (P : AtPos A.Port m (2*j)) (S : AtPos B.Port m (2*j+1))
    (left : Models l (2*a) A P.run) (right : Models l (2*a+1) B S.run) :
    Models l a (charged k f A B n le chg) (combine m j mh jh P S).run := by
  have test : agrees (LogHeap.modulus l a) = agreeAt ((moduli k).get f) := by
    rw [md]; exact agrees_eq _ lo hi
  exact models_pair A B (nextShape k f n c t ds) le (agree := agreeAt ((moduli k).get f))
    (fun l r => charged_join k f l r n le chg) loc mh jh pos cap test P S left right

#print axioms models_square
#print axioms models_upgrade
#print axioms models_charged
end Alias29.U2752.LogHeap.Logical.Upper
