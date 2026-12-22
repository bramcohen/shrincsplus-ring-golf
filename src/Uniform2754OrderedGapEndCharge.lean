import Uniform2754OrderedGapReadout
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


namespace Ledger
variable {P : Policy} {V : Tier → ℚ} {a' : Fin 11} {c : ℕ}

def residual (L : Ledger) (n u a d : ℕ) :=
  delayedBins L.rows L.items Team.left n u a d +
  delayedBins L.rows L.items Team.right n u a d + carried n L.carry d

def terminal (L : Ledger) (n u a c : ℕ) (V : Tier → ℚ) :=
  billed L.rows L.items Team.left n u a c V + billed L.rows L.items Team.right n u a c V +
    chargeBins n 226 (L.residual n u a) (growFrom n c V 0)

theorem read (L : Ledger) (hu : Width u) (hn : n ≤ 73) (hc : c < 4) (nn : ∀ t, 0 ≤ V t)
    (h : L.Ready n u a'.val P) :
    L.bill n (finish n u a' c P V) (growth n (growFrom n c V 0)) ≤
      L.terminal n u a'.val c V := by
  let D := growFrom n c V 0
  have pos : ∀ r, 0 ≤ D r := by intro r; unfold D; rw [growFrom]; exact nn _
  simp only [bill,teamRows,Team.input,sum_add_distrib]
  refine le_trans (add_le_add (add_le_add
    (billed_bound _ _ Team.left hu hn hc nn h.left (fun j hj => (h.good j hj).left) (growth n D))
    (billed_bound _ _ Team.right hu hn hc nn h.right (fun j hj => (h.good j hj).right) (growth n D)))
    (carried_bound n L.carry D pos (finish n u a' c P V))) ?_
  rw [add_add_add_comm,add_assoc,bins_add,bins_add]
  exact le_rfl

theorem end_bound (J : ℕ → Ledger) (hu : Width u) (hn : n ≤ 73) (hc : c < 4) (v : Tariff V)
    (start : CoveredBy n (root n u) ((J 0).bill n)) (h : (J a'.val).Ready n u a'.val P) :
    Physical.endCharge n u a' c P (bills J n u) V ≤ (J a'.val).terminal n u a'.val c V := by
  refine le_trans ?_ (read _ hu hn hc v.nn h)
  unfold Physical.endCharge bills
  split
  · rename_i e
    rw [e]
    have pos : ∀ r, 0 ≤ growFrom n c V 0 r := by intro r; rw [growFrom]; exact v.nn _
    have mono : Monotone (growFrom n c V 0) := by
      rw [growFrom]
      exact fun _ _ t => v.mono _ _ (maxTier_mono c (min_le_min le_rfl t))
    exact start _ _ (growth_nn pos _) (growth_mono _ mono)
      (fun i w => chooseCost_bounds (growth_nn pos n _) _ _)
  exact le_rfl

#print axioms end_bound
end Ledger

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
