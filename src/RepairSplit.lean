import RepairGeometry
import TrioCharge
namespace Short2755.Primary.TrioRepair
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath direct full cuts localAt dest)
open TrioCross (m lost amount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

abbrev last : Fin 14 := 13
def repaired {q : ℕ} (U : ℕ) (p : Path) (B : Fin q → Path) (v : Fin q → Word) (a : Word) :=
  let x := endpoint U p 13 0
  localPass U p B last v a ∧
  ¬visit U (sites B 0) 13 1 x ∧
  ¬(∃ n, endpoint U (B n) 13 0 = x ∧ digit last a 0 ≤ digit last (v n) 0) ∧
  signal U (sites B 0) x 0 ∧ signal U (sites B 0) x 1

theorem identify {q : ℕ} (U : ℕ) (p : Path) (B : Fin q → Path) (v : Fin q → Word) (a : Word) :
    localPass U p B last v a ∧ ¬localAt U p B last v a ↔ repaired U p B v a := by
  have lt : 0 < width U 13 := by change 0 < 3; decide
  constructor
  · rintro ⟨h,fail⟩
    have miss : ¬(visit U (sites B 0) 13 1 (endpoint U p 13 0) ∨
        ∃ n, endpoint U (B n) 13 0 = endpoint U p 13 0 ∧ digit last a 0 ≤ digit last (v n) 0) := by
      intro miss
      apply fail
      intro r hr e d hd
      have er : r=13 := by
        interval_cases r <;> simp [code,last] at e ⊢ <;> split_ifs at e <;> omega
      subst r
      by_cases f : d=0
      · subst d
        exact miss.imp_right Or.inr
      rcases h 13 hr e d hd with k|k
      · exact Or.inr (Or.inl ⟨rfl,by omega,k⟩)
      exact Or.inr (Or.inr k)
    have k := (h 13 (by decide) rfl 0 lt).resolve_right (not_or.mp miss).2
    exact ⟨h,(not_or.mp miss).1,(not_or.mp miss).2,(paired (not_or.mp miss).1).mp k⟩
  · rintro ⟨h,no,ns,_⟩
    refine ⟨h,fun k => ?_⟩
    rcases k 13 (by decide) rfl 0 lt with hit|⟨_,bad,_⟩|hit
    · exact no hit
    · omega
    exact ns hit

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
def relief := umean Word (fun a =>
  if repaired (16*2^layer i) (liftPath p) B (R last) a then (1:ℚ) else 0)
def boost := ActiveCert.size i / 2^48 *
  (∏ s ∈ univ.erase last, cuts i B R p s) * relief i B R p
def allowed := ActiveCert.size i / 2^48 *
  (∏ s ∈ univ.erase last, cuts i B R p s) * fraction i B (liftPath p) last (R last)

theorem diff : allowed i B R p - Trio.direct i B R p = boost i B R p := by
  have a : fraction i B (liftPath p) last (R last) - cuts i B R p last = relief i B R p := by
    unfold fraction cuts Trio.ratioAt relief
    rw [sub_eq_iff_eq_add,←umean_add]
    apply umean_congr
    intro w
    simp only [passBit,←identify]
    have h := @Trio.localOK _ (16*2^layer i) (liftPath p) B last (R last) w
    split_ifs <;> norm_num <;> tauto
  unfold allowed Trio.direct boost
  rw [←prod_erase_mul _ _ (mem_univ last),←mul_assoc,←mul_sub,a]

def late := ∑ p, boost i B R p * m i B (dest i p)
def firstPart := ∑ p, (full i B R p - allowed i B R p) * m i B (dest i p)

theorem book : lost i B R = late i B R + firstPart i B R := by
  unfold lost late firstPart
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [←diff]
  ring

theorem splitAmount : TrioCross.amount i (lost i) = TrioCross.amount i (late i) + TrioCross.amount i (firstPart i) := by
  unfold TrioCross.amount
  rw [←mul_add,←umean_add]
  apply congrArg
  apply umean_congr
  intro b
  rw [←umean_add]
  exact umean_congr (book i b)

#print axioms identify
#print axioms splitAmount
end
end Short2755.Primary.TrioRepair
