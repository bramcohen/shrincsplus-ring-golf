import TrioCharge
import TrioGrid
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p q : Phys)
abbrev U := 16 * 2^layer i
def beforeLast := ∀ r < 14, ∀ d < width (U i) r, ¬(r=13 ∧ d=2) →
  endpoint (U i) (liftPath p) r d = endpoint (U i) (liftPath q) r d
structure LastPair : Prop where
  distinct : dest i p ≠ dest i q
  before : beforeLast i p q
  left : endpoint (U i) (liftPath p) 13 2 = (dest i q).val
  right : endpoint (U i) (liftPath q) 13 2 = (dest i p).val

theorem finalVisit (h : 0 < Trio.number i B R q) :
    visit (U i) (sites B 0) 13 (2+1) (dest i q).val := by
  change 0 < Fintype.card (Active i (affix B R) (dest i q)) at h
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp h
  refine ⟨tag (B k.val) 0,⟨k.val,rfl⟩,?_⟩
  exact (sameRoot (U i) (B k.val) 0 (fun s => R s k.val) 14).trans
    ((lastVal i (affix B R k.val) (0,0)).symm.trans (congrArg Fin.val k.property))

def forced (s : Fin 14) (a : Word) :=
  ∀ r < 14, code (U i) r = s.val → ∀ d < width (U i) r, ¬(r=13 ∧ d=2) →
    visit (U i) (sites B 0) r (d+1) (endpoint (U i) (liftPath p) r d) ∨
    (r=13 ∧ 1 ≤ d ∧ clear (U i) (liftPath p) B r d) ∨
    ∃ n, endpoint (U i) (B n) r d = endpoint (U i) (liftPath p) r d ∧ digit s a d ≤ digit s (R s n) d

theorem grant (h : beforeLast i p q)
    (seen : visit (U i) (sites B 0) 13 3 (endpoint (U i) (liftPath q) 13 2))
    (s : Fin 14) (a : Word) :
    Trio.localAt (U i) (liftPath q) B s (R s) a ↔ forced i B R p s a := by
  constructor
  · intro v r hr he d hd ne
    unfold clear
    rw [h r hr d hd ne]
    exact v _ hr he _ hd
  · intro v r hr he d hd
    by_cases e : r=13 ∧ d=2
    · obtain ⟨rfl,rfl⟩ := e; exact Or.inl seen
    unfold clear
    rw [←h r hr d hd e]
    exact v _ hr he _ hd e

def joined := ActiveCert.size i / 2^48 * ∏ s, umean Word (fun a => if forced i B R p s a then 1 else 0)
theorem shared (h : LastPair i p q) (hp : 0 < Trio.number i B R p) (hq : 0 < Trio.number i B R q) :
    Trio.direct i B R p = joined i B R p ∧ Trio.direct i B R q = joined i B R p := by
  have vp := finalVisit i B R q hq
  have vq := finalVisit i B R p hp
  rw [←h.left] at vp
  rw [←h.right] at vq
  have fix (t : Phys) (e : beforeLast i p t)
      (w : visit (U i) (sites B 0) 13 3 (endpoint (U i) (liftPath t) 13 2)) :
      Trio.direct i B R t = joined i B R p := by
    unfold Trio.direct joined Trio.cuts Trio.ratioAt
    congr 1
    apply prod_congr rfl
    intro s _
    apply umean_congr
    intro a
    exact if_congr (grant i B R p t e w s a) rfl rfl
  exact ⟨fix p (fun _ _ _ _ _ => rfl) vp,fix q h.before vq⟩
#print axioms shared
end
end Short2755.Primary.TrioCross
