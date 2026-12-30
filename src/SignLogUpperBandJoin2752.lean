import SignLogUpperBands2752

/-! See SignLogUpperBands2752.md. -/
noncomputable section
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
variable {lo hi b f g u₁ v₁ u₂ v₂ : ℕ}

abbrev CoversPair (lo hi u₁ v₁ u₂ v₂ : ℕ) :=
  u₁ ≤ 2*lo ∧ 2*hi ≤ v₁+1 ∧ u₂ ≤ 2*lo+1 ∧ 2*hi ≤ v₂

abbrev JoinOK (l : Layer) (k : Fin 3) (i : Fin 8) (m lo hi n : ℕ) :=
  0 < (widths k).get i.castSucc ∧ 0 < (moduli k).get i ∧ (moduli k).get i ≤ 512 ∧
  RegionOK l i.val m lo hi ((moduli k).get i) n

def chargedBand (k : Fin 3) (i : Fin 8) (lo hi : ℕ)
    {A B : Kit (level k (i.val + 1) ((widths k).get i.succ) c t ds) labelDec}
    (L : Band l (i.val+1) m u₁ v₁ A) (R : Band l (i.val+1) m u₂ v₂ B)
    (n : ℕ) (le : (widths k).get i.castSucc ≤ n)
    (chg : (widths k).get i.castSucc ≠ n → (moduli k).get i = 512)
    (cov : CoversPair lo hi u₁ v₁ u₂ v₂) (checks : JoinOK l k i m lo hi n) :
    Band l i.val (m+1) lo hi (charged k i A B n le chg) := by
  have ok := checks.2.2.2
  have cover : ∀ j, lo ≤ j → j < hi →
      u₁ ≤ 2*j ∧ 2*j < v₁ ∧ u₂ ≤ 2*j+1 ∧ 2*j+1 < v₂ := by
    unfold CoversPair at cov
    intro j low high
    omega
  let P := fun j low high => L.name (2*j) (cover j low high).1 (cover j low high).2.1
  let S := fun j low high => R.name (2*j+1) (cover j low high).2.2.1 (cover j low high).2.2.2
  refine ⟨fun j low high => combine m j (rank_lt ok) (index_lt ok high)
    (P j low high) (S j low high),?_⟩
  intro j low high
  obtain ⟨loc,cap,md⟩ := region_at ok low high
  obtain ⟨a,b,c,e⟩ := cover j low high
  have x := L.ok (2*j) a b
  have y := R.ok (2*j+1) c e
  rw [to_left] at x
  rw [to_right] at y
  exact models_charged k i A B le chg loc (rank_lt ok) (index_lt ok high) checks.1 cap md
    checks.2.1 checks.2.2.1 (P j low high) (S j low high) x y

def fixedBand (k : Fin 3) (i : Fin 8) (lo hi : ℕ)
    {A B : Kit (level k (i.val + 1) ((widths k).get i.succ) c t ds) labelDec}
    (L : Band l (i.val+1) m u₁ v₁ A) (R : Band l (i.val+1) m u₂ v₂ B)
    (cov : CoversPair lo hi u₁ v₁ u₂ v₂)
    (ok : JoinOK l k i m lo hi ((widths k).get i.castSucc)) :
    Band l i.val (m+1) lo hi (fixedStep k i A B) :=
  chargedBand k i lo hi L R _ le_rfl (fun ne => (ne rfl).elim) cov ok

def halfBand (k : Fin 3) (i : Fin 8) (lo hi : ℕ)
    {A : Kit (level k (i.val + 1) ((widths k).get i.succ) c t ds) labelDec}
    (L : Band l (i.val+1) m (2*lo) (2*hi) A)
    (ok : JoinOK l k i m lo hi ((widths k).get i.castSucc)) :
    Band l i.val (m+1) lo hi (fixedStep k i A A) :=
  fixedBand k i lo hi L L (by unfold CoversPair; omega) ok

#print axioms chargedBand
#print axioms fixedBand
#print axioms halfBand
end Alias29.U2752.LogHeap.Logical.Upper
end
