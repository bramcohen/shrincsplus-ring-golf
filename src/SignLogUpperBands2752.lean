import SignLogUpperModelSteps2752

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

structure Band (l : Layer) (d m lo hi : ℕ) {s : UpperModel.Shape}
    {dec : Ans → Label} (K : Kit s dec) where
  name : ∀ j, lo ≤ j → j < hi → AtPos K.Port m j
  ok : ∀ j (u : lo ≤ j) (v : j < hi), Models l (2^d+j) K (name j u v).run

abbrev RegionOK (l : Layer) (d m lo hi b n : ℕ) : Prop :=
  1 ≤ d ∧ d+1+m = height l ∧ hi ≤ 2^d ∧ hi ≤ 1024 ∧ 2^d+hi ≤ count l / 2 ∧
  ((List.range hi).all (fun j => decide (j < lo ∨ LogHeap.schedule l (2^d+j) = (b,n)))) = true

theorem rank_lt (ok : RegionOK l d m lo hi b n) : m < 10 := by
  have := (height_bounds l).2
  have := ok.1
  have := ok.2.1
  omega

theorem index_lt (ok : RegionOK l d m lo hi b n) (lt : j < hi) : j < 1024 :=
  Nat.lt_of_lt_of_le lt ok.2.2.2.1

theorem region_at (ok : RegionOK l d m lo hi b n) (low : lo ≤ j) (lt : j < hi) :
    JoinPlace l (2^d+j) d j m ∧ capacity l (2^d+j) = n ∧ LogHeap.modulus l (2^d+j) = b := by
  obtain ⟨pos,rank,offset,_,room,checks⟩ := ok
  have test := List.all_eq_true.mp checks j (List.mem_range.mpr lt)
  have eq : LogHeap.schedule l (2^d+j) = (b,n) :=
    (of_decide_eq_true test).resolve_left (Nat.not_lt_of_le low)
  have base : 2 ≤ 2^d := by
    cases d with
    | zero => omega
    | succ d => rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega
  exact ⟨⟨by omega,by omega,rfl,by omega,by omega,by omega⟩,
    congrArg Prod.snd eq,congrArg Prod.fst eq⟩

theorem to_left (d j : ℕ) : 2^(d+1)+2*j = 2*(2^d+j) := by rw [Nat.pow_succ]; omega
theorem to_right (d j : ℕ) : 2^(d+1)+(2*j+1) = 2*(2^d+j)+1 := by rw [Nat.pow_succ]; omega

def Band.raise {K : Kit (full c t) labelDec} (B : Band l d m lo hi K)
    (k : Fin 3) (b : ℕ) (le : t ≤ b) : Band l d m lo hi (upgrade k d K b le) :=
  ⟨B.name,fun j low high => models_upgrade k d K b le _ (B.ok j low high)⟩

def Band.squared {A : Kit (full c t) dec} (d lo hi : ℕ)
    (B : Band l (d+1) m (2*lo) (2*hi) A) (n : ℕ) (small : n ≤ c*c) (pos : 0 < n)
    (ok : RegionOK l d m lo hi 1 n) : Band l d (m+1) lo hi (square A n small) where
  name j low high := combine m j (rank_lt ok) (index_lt ok high)
    (B.name (2*j) (by omega) (by omega)) (B.name (2*j+1) (by omega) (by omega))
  ok j low high := by
    obtain ⟨loc,cap,md⟩ := region_at ok low high
    have x := B.ok (2*j) (by omega) (by omega)
    have y := B.ok (2*j+1) (by omega) (by omega)
    rw [to_left] at x
    rw [to_right] at y
    exact models_square A small loc (rank_lt ok) (index_lt ok high) pos cap md
      (B.name (2*j) (by omega) (by omega)) (B.name (2*j+1) (by omega) (by omega)) x y

#print axioms rank_lt
#print axioms index_lt
#print axioms region_at
#print axioms to_left
#print axioms to_right
end Alias29.U2752.LogHeap.Logical.Upper
end
