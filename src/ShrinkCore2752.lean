import ShrinkCutCons2752

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Convolution
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact
set_option maxRecDepth 24000

def successor (capN : Nat) (next : PairBank) (k x y m older : Nat) (e : CompactEdge) :=
  next.get (Mix.rank capN (nextStateKXY k x y m older e))

def core (get : CompactEdge → Nat × Nat) : List CompactEdge → Nat × Nat × Nat
  | [] => (0,0,0)
  | e :: es =>
    let r := core get es
    let np := get e
    let mw := weights R144 e.shifts
    let f := e.flatW*np.1
    (f + mw.1*np.1 + r.1, f+r.2.1, np.2*mw.2+r.2.2)

def Ready (get : CompactEdge → Nat × Nat) (e : CompactEdge) : Prop :=
  Bounded R144 (get e).2 (get e).1 72 ∧ ∀ p ∈ e.shifts, p.1 < 20

theorem core_cut (capN : Nat) (next : PairBank) (k x y m older s : Nat)
    (es : List CompactEdge) (hs : s < 4)
    (he : ∀ e ∈ es, Ready (successor capN next k x y m older) e) :
    let a := edgesAcc capN next panelOnes panelMask k x y m older s es
    let v := core (successor capN next k x y m older) es
    a.1 = v.1 ∧ Cut R144 (19+s) (v.2.2+v.2.1*units R144 70) v.1 a.2 := by
  dsimp only
  induction es with
  | nil =>
    simp only [edgesAcc, core, Nat.zero_mul, Nat.add_zero, true_and]
    exact cut_zero _ _
  | cons e es ih =>
    obtain ⟨h,hp⟩ := he e (by simp)
    obtain ⟨eq,hd⟩ := cut_shifts e.shifts hs h (mask_window _) hp
    obtain ⟨et,ht⟩ := ih fun z hz => he z (List.mem_cons_of_mem _ hz)
    have hc := cut_cons (f := e.flatW*(successor capN next k x y m older e).1) hs hd ht
    have hu : panelOnes = units R144 48 := panel_units 48
    rw [← hu] at hc
    simp only [successor] at eq
    simp only [edgesAcc, canonNat_eq, core, et, eq]
    exact ⟨rfl,hc⟩

#print axioms core_cut
end Uniform2754.ChainDetailed.Product.CellCommon.Convolution
