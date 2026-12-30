import SignLogA5LiveScan2752
import SignLogRetainedWrites2752

/-! See SignLogRetainedLedger2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}

structure RowCopy (s t : MachineState) (b : ℕ) : Prop where
  low : t.getMem (w b) = s.getMem (w b)
  high : t.getMem (w (b+8)) = s.getMem (w (b+8))
  label : read t (b+24) = read s (b+24)
  links : ∀ e < 2, t.getWord32 (w (b+4*e+16)) = s.getWord32 (w (b+4*e+16))

theorem RowCopy.trans (a : RowCopy s t b) (e : RowCopy t u b) : RowCopy s u b :=
  ⟨e.low.trans a.low,e.high.trans a.high,e.label.trans a.label,
    fun r hr => (e.links r hr).trans (a.links r hr)⟩

theorem RowCopy.prior {p : Option ℕ} (a : Append.Prior s t b p) : RowCopy s t b :=
  ⟨a.low,a.high,a.label,a.links⟩

theorem RowCopy.kept (a : Keeps s t b) (al : b%8 = 0) (hi : b+32 ≤ 0x800000) :
    RowCopy s t b := by
  refine ⟨a 0 (by decide),a 1 (by decide),?_,fun e he =>
    a.read32 al hi _ (by omega) (by omega)⟩
  unfold read
  rw [a.read32 al hi (b+24) (by omega) (by omega)]

structure Retains (h : Height) (A c d : ℕ → ℕ) (s t : MachineState) : Prop where
  more : ∀ k, c k ≤ d k
  copy : ∀ k, 1 ≤ k → k < 2*h.count → ∀ i < c k, RowCopy s t (A k+32*i)

theorem Retains.refl (h : Height) (A c : ℕ → ℕ) (s : MachineState) :
    Retains h A c c s s :=
  ⟨fun _ => le_rfl,fun _ _ _ _ _ => ⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩

theorem Retains.trans (a : Retains h A c d s t) (e : Retains h A d f t u) :
    Retains h A c f s u :=
  ⟨fun k => (a.more k).trans (e.more k),fun k lo hi i lt =>
    (a.copy k lo hi i lt).trans (e.copy k lo hi i (lt_of_lt_of_le lt (a.more k)))⟩

theorem Retains.same (l : Layout h A c s) (e : Unchanged s t) : Retains h A c c s t := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro k lo hi i lt
  obtain ⟨al,min,_,lim⟩ := l.span lo hi lt
  refine RowCopy.kept ?_ al lim
  intro r hr
  apply e
  rw [small (by omega)]
  omega

theorem Retains.grow (l : Layout h A c s) (other : Apart A c h s t j)
    (prior : ∀ i < c j, RowCopy s t (A j+32*i)) : Retains h A c (bump c j 1) s t := by
  refine ⟨fun k => by unfold bump; split <;> omega,?_⟩
  intro k lo hi i lt
  by_cases eq : k = j
  · subst k
    exact prior i lt
  obtain ⟨al,_,_,lim⟩ := l.span lo hi lt
  exact RowCopy.kept (other k lo hi eq i lt) al lim

def Ledger (h : Height) (A : ℕ → ℕ) (B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop)
    (c : ℕ → ℕ) (s : MachineState) : Prop :=
  ∀ j, 1 ≤ j → j < 2*h.count → ∀ i < c j, ∃ d t, B d t j i ∧ Retains h A d c t s

theorem Ledger.initial : Ledger h A B (fun _ => 0) s :=
  fun _ _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)

theorem Ledger.move (a : Ledger h A B c s) (e : Retains h A c c s t) :
    Ledger h A B c t := by
  intro k lo hi i lt
  obtain ⟨d,u,born,prev⟩ := a k lo hi i lt
  exact ⟨d,u,born,prev.trans e⟩

theorem Ledger.insert (a : Ledger h A B c s) (e : Retains h A c (bump c j 1) s t)
    (fresh : B (bump c j 1) t j (c j)) : Ledger h A B (bump c j 1) t := by
  intro k lo hi i lt
  by_cases old : i < c k
  · obtain ⟨d,u,born,prev⟩ := a k lo hi i old
    exact ⟨d,u,born,prev.trans e⟩
  by_cases eq : k = j
  · subst k
    rw [bump,if_pos rfl] at lt
    rw [show i = c j by omega]
    exact ⟨_,_,fresh,Retains.refl _ _ _ _⟩
  rw [bump,if_neg eq] at lt
  exact False.elim (old lt)

#print axioms RowCopy.trans
#print axioms RowCopy.prior
#print axioms RowCopy.kept
#print axioms Retains.refl
#print axioms Retains.trans
#print axioms Retains.same
#print axioms Retains.grow
#print axioms Ledger.initial
#print axioms Ledger.move
#print axioms Ledger.insert
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
