import Uniform2754CallsSlots
import Uniform2754CallsSearch

/-! Replay an alternating scan against an indexed answer tape. This is
accounting for the demanded prefixes, not a charge for computing a full
rectangular tape. The physical execution must realize the same prefixes. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
set_option maxHeartbeats 900000

section
variable {N : Type} (r : N → N → Bool) (xs ys : List N)

/-- At half-step s, compare only the newly appended entry against its
existing opposite prefix. Consume all pending matches before advancing.
The result is the number of child extensions, including the last one. -/
def scan : ℕ → ℕ → ℕ → ℕ
  | 0,s,_ => s
  | fuel+1,s,need => if need = 0 then s else
      scan fuel (s+1) (need - (newp r xs ys s).length)

theorem stop_bound (t : ℕ) : tauH r xs ys t ≤ xs.length + ys.length :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem stop_mono {t u : ℕ} (h : t ≤ u) : tauH r xs ys t ≤ tauH r xs ys u := by
  by_contra! bad
  obtain ⟨b,c⟩ := (lt_tauH r xs ys t _).mp bad
  exact (Nat.lt_irrefl _) ((lt_tauH r xs ys u _).mpr ⟨b,c.trans_le h⟩)

private theorem scan_aux (t fuel s : ℕ) (h : s ≤ tauH r xs ys t)
    (f : s + fuel = xs.length + ys.length) :
    scan r xs ys fuel s (t - (disc r xs ys s).length) = tauH r xs ys t := by
  induction fuel generalizing s with
  | zero => rw [scan]; have := stop_bound r xs ys t; omega
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i done
      exact h.antisymm (by
        by_contra! b
        have := ((lt_tauH r xs ys t s).mp b).2
        omega)
    · rename_i more
      rw [Nat.sub_sub,←List.length_append,←disc]
      exact ih (s+1) ((lt_tauH r xs ys t s).mpr ⟨by omega,by omega⟩) (by omega)

theorem scan_eq (t : ℕ) :
    scan r xs ys (xs.length + ys.length) 0 t = tauH r xs ys t := by
  simpa [disc] using scan_aux r xs ys t _ 0 (Nat.zero_le _) (Nat.zero_add _)
end

/-- Check every layer of the actual search shapes against its allocated
entry cap, number of sites and number of compressions per output. -/
def fits (ls : List Layer) : Shp → ℕ → ℕ → Bool
  | .tip _, _, _ => true
  | .join _ _ l r, d, k =>
      decide (l.cap = r.cap) &&
      (ls.any fun a => decide (a.depth = d ∧ a.sites = 2^(d+1) ∧
         a.entries = l.cap ∧ a.steps = Owner.ftsWeight (k-1))) &&
      fits ls l (d+1) (k-1) && fits ls r (d+1) (k-1)

theorem fits_shape (w : Width) : fits (search w) (shape w) 0 (limits w).length = true := by
  cases w <;> decide +kernel

variable {N V : Type} (π : V → N) (res : ∀ b, N → Fin (2^b))

/-- Group the emitted slots by subtree. Even when one half-step discovers
several matches, each new child entry gets just one block of slots. -/
def emit : ∀ s : Shp, ℕ → ℕ → ℕ → ℕ → Orc N V s → List Slot
  | .tip _,_,_,_,_,_ => []
  | .join b _ l r,d,i,k,t,o =>
    let xs := vls π res l o.1
    let ys := vls π res r o.2
    let n := scan (eqr (res b)) xs ys (xs.length + ys.length) 0 t
    let a := (n+1)/2
    let c := n/2
    let z := Owner.ftsWeight (k-1)
    (pack d (2*i) z a ++ emit l (d+1) (2*i) (k-1) a o.1.1) ++
    (pack d (2*i+1) z c ++ emit r (d+1) (2*i+1) (k-1) c o.2.1)

section
variable [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
theorem emit_valid (ls : List Layer) :
    ∀ s d i k t (o : Orc N V s), fits ls s d k = true → i < 2^d →
      Below ls d i (emit π res s d i k t o)
  | .tip _,_,_,_,_,_,_,_ => Below.nil
  | .join b n l r,d,i,k,t,o,h,hi => by
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
    obtain ⟨⟨⟨eq,⟨⟨d',sites,m,u⟩,mem,hd,hs,hm,hu⟩⟩,hl⟩,hr⟩ := h
    dsimp only at hd hs hm hu
    subst d' sites m u
    have pow : 2^(d+1) = 2^d * 2 := pow_succ _ _
    rw [emit,scan_eq]
    refine Below.fork ?_ ?_ mem hi ?_
    · exact emit_valid ls l _ _ _ _ _ hl (by omega)
    · exact emit_valid ls r _ _ _ _ _ hr (by omega)
    · refine (stop_bound ..).trans ?_
      rw [vls,vls,List.length_map,List.length_map]
      exact Nat.add_le_add (lst_le ..) ((lst_le ..).trans eq.ge)

end

theorem emitted :
    ∀ s d i k t (o : Orc N V s), (emit π res s d i k t o).length =
      Weighted.work π res Owner.ftsWeight s k t o
  | .tip _,_,_,_,_,_ => rfl
  | .join b n l r,d,i,k,t,o => by
    rw [emit,scan_eq,Weighted.work]
    simp only [List.length_append,pack_len,emitted l,emitted r]
    have halves (x z : ℕ) : (x+1)/2*z + x/2*z = z*x := by
      rw [←Nat.add_mul, show (x+1)/2 + x/2 = x by omega,Nat.mul_comm]
    rw [add_add_add_comm,halves,add_assoc]

theorem work_mono :
    ∀ s k t u (o : Orc N V s), t ≤ u →
      Weighted.work π res Owner.ftsWeight s k t o ≤ Weighted.work π res Owner.ftsWeight s k u o
  | .tip _,_,_,_,_,_ => le_rfl
  | .join b _ l r,k,t,u,o,h => by
    have e := stop_mono (eqr (res b)) (vls π res l o.1) (vls π res r o.2) h
    rw [Weighted.work,Weighted.work]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ e)
      (work_mono l _ _ _ _ (by omega))) (work_mono r _ _ _ _ (by omega))

variable [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
def scanTrace (w : Width) (o : Orc N V (shape w)) (t : ℕ) : Trace (search w) :=
  let b := emit_valid π res _ _ _ 0 _ t o (fits_shape w) (by decide)
  ⟨_,b.valid,b.once⟩

#print axioms fits_shape
#print axioms emit_valid
#print axioms emitted
end Uniform2754.Calls
