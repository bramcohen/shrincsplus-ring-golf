import Uniform2752LargeFirstReadTollDates
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- State flags on entry to block n, including terminal block 11. -/
def entryFlag (t : Timeline) (n : ℕ) := (t.state ⟨n%12, Nat.mod_lt _ (by decide)⟩).2.val

theorem flag_step {j : ℕ} {M : Fin 11 → Miss} {t : Timeline} (ok : passing j t M)
    (z : Fin 11) :
    entryFlag t (z.val+1) = (2*entryFlag t z.val +
      (decide (∃ a ∈ M z, j < 4*z.val+a.val ∧ 4*z.val+a.val ≤ 35)).toNat)%8 := by
  unfold entryFlag
  have id (n : Fin 12) : (⟨n.val%12,Nat.mod_lt _ (by decide)⟩ : Fin 12) = n :=
    Fin.ext (Nat.mod_eq_of_lt n.isLt)
  rw [show (⟨(z.val+1)%12,Nat.mod_lt _ (by decide)⟩ : Fin 12) = z.succ from id z.succ,
    show (⟨z.val%12,Nat.mod_lt _ (by decide)⟩ : Fin 12) = z.castSucc from id z.castSucc]
  exact (ok z).2

theorem flag_next {j : ℕ} {M : Fin 11 → Miss} {t : Timeline} (ok : passing j t M)
    (n : ℕ) (hn : n < 11) :
    (entryFlag t n % 2 = 1 → entryFlag t (n+1) / 2 % 2 = 1) ∧
    (entryFlag t n / 2 % 2 = 1 → entryFlag t (n+1) / 4 % 2 = 1) := by
  have eq := flag_step ok ⟨n,hn⟩
  simp only [Fin.val_mk] at eq
  rw [eq]
  have shift : ∀ a : Fin 8, ∀ b : Bool,
      (a.val % 2 = 1 → (2*a.val+b.toNat)%8 / 2 % 2 = 1) ∧
      (a.val / 2 % 2 = 1 → (2*a.val+b.toNat)%8 / 4 % 2 = 1) := by decide +kernel
  exact shift (t.state ⟨n%12,Nat.mod_lt _ (by decide)⟩).2 _

theorem flag_paid {j s : ℕ} {M : Fin 11 → Miss} {t : Timeline} {c : Change}
    (ok : passing j t M) (hs : s ∈ paidDates j M c) (lo : j < s) (hi : s ≤ 35) :
    entryFlag t (s/4+1) % 2 = 1 := by
  obtain ⟨_,_,z,i,mem,e⟩ := mem_filter.mp (mem_filter.mp hs).1
  have eq := flag_step ok z
  have date : s/4 = z.val := by omega
  have hit : ∃ a ∈ M z, j < 4*z.val+a.val ∧ 4*z.val+a.val ≤ 35 := ⟨i,mem,by omega,by omega⟩
  rw [date,eq,decide_eq_true hit,Bool.toNat_true]
  omega

theorem flag_window {j s : ℕ} {M : Fin 11 → Miss} {t : Timeline} {c : Change}
    (ok : passing j t M) (hs : s ∈ paidDates j M c) (lo : j < s) (hi : s ≤ 35)
    (n : ℕ) (stop : n ≤ 11) (old : s/4 < n) (close : n - s/4 ≤ 3) :
    entryFlag t n / 2^(n - s/4 - 1) % 2 = 1 := by
  have bit := flag_paid ok hs lo hi
  rcases show n = s/4+1 ∨ n = s/4+2 ∨ n = s/4+3 by omega with e|e|e
  · rw [show n-s/4-1=0 by omega,pow_zero,Nat.div_one,e]
    exact bit
  · have next := flag_next ok (s/4+1) (by omega)
    rw [show n-s/4-1=1 by omega,pow_one,e]
    exact next.1 bit
  have next := flag_next ok (s/4+1) (by omega)
  have last := flag_next ok (s/4+2) (by omega)
  rw [show n-s/4-1=2 by omega,show (2:ℕ)^2=4 by decide,e]
  exact last.2 (next.1 bit)
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- Rows used by the directional sum, with pre-first dates always retained. -/
def included (j n f s : ℕ) :=
  s ≤ 35 ∧ (j < s → s/4 < n → n - s/4 ≤ 3 → f / 2^(n - s/4 - 1) % 2 = 1)

theorem included_all (j n s : ℕ) (hi : s ≤ 35) : included j n 7 s := by
  refine ⟨hi,fun _ lt le => ?_⟩
  rcases show n-s/4-1 = 0 ∨ n-s/4-1 = 1 ∨ n-s/4-1 = 2 by omega with h|h|h <;>
    rw [h] <;> decide

theorem included_arrival {j s : ℕ} {M : Fin 11 → Miss} {t : Timeline} {c : Change}
    (ok : passing j t M) (hs : s ∈ paidDates j M c) (hi : s ≤ 35) (z : Fin 11) :
    included j z.val (2*((t.state z.castSucc).2.val/2)+1) s := by
  refine ⟨hi,fun lo lt le => ?_⟩
  have bit := flag_window ok hs lo hi z.val (by omega) lt le
  have eq : entryFlag t z.val = (t.state z.castSucc).2.val :=
    congrArg (fun i => (t.state i).2.val) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
  rw [eq] at bit
  rcases show z.val-s/4-1 = 0 ∨ z.val-s/4-1 = 1 ∨ z.val-s/4-1 = 2 by omega with h|h|h <;>
    rw [h] at bit ⊢ <;> norm_num at bit ⊢ <;> omega

theorem included_guard {j s : ℕ} {M : Fin 11 → Miss} {t : Timeline} {c : Change}
    (ok : passing j t M) (hs : s ∈ paidDates j M c) (hi : s ≤ 35) :
    included j 11 (if 4 ≤ (t.state (Fin.last 11)).2.val then 7 else 3) s := by
  split
  · exact included_all _ _ _ hi
  rename_i small
  refine ⟨hi,fun lo lt le => ?_⟩
  have bit := flag_window ok hs lo hi 11 le_rfl lt le
  have eq : entryFlag t 11 = (t.state (Fin.last 11)).2.val := rfl
  rw [eq,show 11-s/4-1=2 by omega] at bit
  norm_num at bit
  omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
