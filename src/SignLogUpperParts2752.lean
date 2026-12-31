import SignLogUpperRead2752

/-! See SignLogUpperParts2752.md. -/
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

variable {L R : ℕ → List Label} {ys : List Label}

theorem split_path (p : UpPath a j) (ne : a ≠ j) : UpPath a (2*j) ∨ UpPath a (2*j+1) := by
  obtain ⟨k,e⟩ := p
  cases k with
  | zero => exact False.elim (ne (by simpa using e))
  | succ k =>
    rw [pow_succ,← Nat.div_div_eq_div_mul] at e
    by_cases eq : a / 2^k = 2*j
    · exact .inl ⟨k,eq⟩
    · exact .inr ⟨k,by omega⟩

theorem path_lower (p : UpPath a j) : a = j ∨ 2*j ≤ a := by
  by_cases eq : a = j
  · exact .inl eq
  rcases split_path p eq with l | r
  · exact .inr l.le
  · have := r.le
    omega

theorem disjoint_paths (pos : 1 ≤ j) (l : UpPath a (2*j)) (r : UpPath a (2*j+1)) :
    False := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have high := r.le
    have step : ∀ k, UpPath a k → k = a ∨ UpPath (a/2) k := by
      intro k up
      have eq : 2*(a/2)+a%2 = a := by omega
      have h := UpPath.child (A := a/2) (b := a%2) (u := k) (by omega) (by rw [eq]; exact up)
      rwa [eq] at h
    rcases step _ l with e|l'
    · omega
    rcases step _ r with e|r'
    · have := l'.le
      omega
    exact ih _ (by omega) l' r'

theorem paths_below (p : UpPath a j) : UpPath (2*a) j ∧ UpPath (2*a+1) j := by
  constructor <;> apply UpPath.of_parent <;> simpa [show 2*a/2 = a by omega,
    show (2*a+1)/2 = a by omega] using p

noncomputable def stitch (j : ℕ) (ys : List Label) (L R : ℕ → List Label) (a : ℕ) :=
  if a = j then ys else if UpPath a (2*j) then L a else R a

theorem stitch_left (pos : 1 ≤ j) (p : UpPath a (2*j)) : stitch j ys L R a = L a := by
  have := p.le
  rw [stitch,if_neg (by omega : a ≠ j),if_pos p]

theorem stitch_right (pos : 1 ≤ j) (p : UpPath a (2*j+1)) : stitch j ys L R a = R a := by
  have := p.le
  rw [stitch,if_neg (by omega : a ≠ j),if_neg (fun q => disjoint_paths pos q p)]

#print axioms split_path
#print axioms path_lower
#print axioms disjoint_paths
#print axioms paths_below
#print axioms stitch_left
#print axioms stitch_right
end Alias29.U2752.LogHeap.Logical.Upper
