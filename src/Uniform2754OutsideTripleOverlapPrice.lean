import Uniform2754OutsideTripleOverlapStop
import Uniform2754OutsideTripleOverlapLeft
import Uniform2754OutsideTripleOverlapRight
import Uniform2754OutsideTripleFiveLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
open Finset Contacts Batch Repair Function _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000

theorem firstSide {s d : ℕ} {f : FrameOf} {w : Path}
    (init : f.atSite 0 (w.site s) 1) (lo : 1 ≤ d) (hi : d ≤ 8) :
    (f.atSite d (w.site (s+d)) (size d) → f.turnBit (w.dir s) = false) ∧
    (stop f w s d → f.turnBit (w.dir s) = true) := by
  obtain ⟨m,rfl⟩ : ∃ m, d = 1+m := ⟨d-1,by omega⟩
  have q := f.stepSite init (f.turnBit (w.dir s))
  rw [unturn, ←w.follows] at q
  obtain ⟨z,l,u,e⟩ := FrameOf.advanceSite (f:=f)
    (p:=(⟨fun _ => w.site,fun _ => w.dir,fun _ => w.follows⟩ : Tapes Unit))
    (a:=()) (t:=s) (i:=1) q m
  have cap := size_mono (show m ≤ 7 by omega)
  change size m ≤ 128 at cap
  have eq : size (1+m) = 2*size m := by rw [size_add]; rfl
  constructor
  · intro a
    have g : Geometry.same (size m * (2*1+((f.turnBit (w.dir s)).toNat:ℤ))+z) (size (1+m)) :=
      Eq.trans e a
    cases b : f.turnBit (w.dir s)
    · rfl
    simp [b,eq] at g
    exact False.elim (Geometry.different (by omega) (by omega) g.symm)
  · intro a
    have g : Geometry.same (size m * (2*1+((f.turnBit (w.dir s)).toNat:ℤ))+z) (2*size (1+m)-1) :=
      Eq.trans e a.1
    cases b : f.turnBit (w.dir s)
    · simp [b,eq] at g
      exact False.elim (Geometry.different (by omega) (by omega) g)
    rfl

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ} {F : Finset (Fin n)}

def future (k : Fin 3) (t : ℕ) (r : Ticket) (F : Finset (Fin n)) (a : Bucket n) :=
  ∀ i ∈ F, ∃ d, 1 ≤ d ∧ d ≤ 8 ∧ Used (Event.tapes k a) (Event.path k r) (t+1+d) i

theorem regular (nn : ∀ a,0 ≤ W a) (rates : remainingRates k t r W F)
    (supp : ∀ a,W a ≠ 0 → future k t r F a)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/1000 * ∑ a,W a := by
  let side := (firstFrame k r t).turnBit ((Event.path k r).dir (t+1))
  have A (e : Token) (he : e ∈ tokens)
      (ok : (side = false → lower e < 768) ∧ (side = true → 256 < reach e)) :
      affordable k t r W e := by
    obtain ⟨p,pos,budget,pr⟩ := rates e he
    refine ⟨p,pos,budget,?_⟩
    intro i
    by_cases mem : i ∈ F
    · intro a
      apply le_trans _ (mul_nonneg (pos i) (sum_nonneg (fun _ _ => nn _)))
      apply sum_nonpos
      intro x _
      split
      · rename_i hit
        by_contra! bad
        obtain ⟨d,lo,hi,u⟩ := supp _ bad.ne' i mem
        have fresh : At k t r e ((update a i x) i) := by simpa using hit
        have edges := firstSide (anchor k r t) lo hi
        rcases ticket u lo hi he fresh with h|h
        · exact (ok.1 (edges.1 h.2)).not_ge h.1
        exact (ok.2 (edges.2 h.2.2)).not_ge h.2.1
      exact le_rfl
    exact pr i mem
  cases b : side
  · refine OverlapLeft.wholeRepair (Q:=30) nn ?_ le_rfl ht hn
    intro e he l
    exact A e he ⟨fun _ => l,by simp [b]⟩
  refine OverlapRight.wholeRepair (Q:=30) nn ?_ le_rfl ht hn
  intro e he l
  exact A e he ⟨by simp [b],fun _ => l⟩

#print axioms regular
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Overlap
