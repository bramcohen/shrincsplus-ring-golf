import Uniform2752LargeFirstReadCausal

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

abbrev Runs (t : Timeline) (c : Change) := Entries t ⊕ Extras t c ⊕ Fixed c

def runLabel : Runs t c → Fin q :=
  Sum.elim (p.entryLabel k t r S c labels x y fallback)
    (Sum.elim (extraLabel t c y) (fixedLabel c labels fallback))

def runPoint : Runs t c → Interval :=
  Sum.elim (p.entryPoint k t r c x)
    (Sum.elim (p.extraPoint k t r c x) (p.fixedPoint k t r c x))

def runDirection : Runs t c → ℕ → Bool :=
  Sum.elim (p.entryDir k t r c x)
    (Sum.elim (p.extraDir k t r c x) (p.fixedDir k t r c x))

def runBlock : Runs t c → Fin 11 :=
  Sum.elim Sigma.fst (Sum.elim Sigma.fst Sigma.fst)

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem run_witness (i : Runs t c) :
    (p.runPoint k t r c x i).witness
      (paths45 k v (p.runLabel k t r S c labels x y fallback i))
      (p.runDirection k t r c x i) := by
  rcases i with i | i | i
  · exact p.entry_witness k t r S c labels x y fallback v ok i
  · exact p.extra_witness k t r S c labels x y v ok i
  exact p.fixed_witness k t r S c labels x y v ok i _
    (p.fixed_eq k t r S c labels x y fallback v ok i)

theorem survives (z : Fin 11) (l : Fin q)
    (h : l ∈ actualSet k r v (z.val+1)) :
    ∃ i : Runs t c, runBlock t c i = z ∧
      p.runLabel k t r S c labels x y fallback i = l ∧
      (p.runPoint k t r c x i).finish = 4*(z.val+1) ∧
      (p.runPoint k t r c x i).dst = ((Event.path k r).site (4*(z.val+1))).val := by
  have hit : l ∈ Rank.centers (paths45 k v) (Event.path k r) (4*z.val) 4 := by
    unfold actualSet at h
    rw [Nat.mul_succ] at h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have lineup := (p.entering_lineup k t r S c labels x y fallback v ok z).2.2.2
  rw [lineup.finish] at hit
  rcases (mem_filter.mp hit).2 with ⟨i,hi,done⟩ | ⟨i,hi,done⟩ | ⟨hl,i,done⟩
  · refine ⟨.inl ⟨z,i⟩,rfl,hi,?_⟩
    simp only [runPoint,Sum.elim_inl,entryPoint,Rank.entryInterval,done,
      Rank.releaseSite,Nat.mul_succ]
    constructor <;> rfl
  · refine ⟨.inr (.inl ⟨z,i⟩),rfl,hi,?_⟩
    simp only [runPoint,Sum.elim_inr,Sum.elim_inl,extraPoint,Rank.incomingInterval,
      done,Rank.releaseSite,Nat.mul_succ]
    constructor <;> rfl
  refine ⟨.inr (.inr ⟨z,i⟩),rfl,?_,?_⟩
  · change (labels z).getD fallback = l
    rw [hl]; rfl
  simp only [runPoint,Sum.elim_inr,fixedPoint,Rank.incomingInterval,
    done,Rank.releaseSite,Nat.mul_succ]
  constructor <;> rfl

#print axioms run_witness
#print axioms survives
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
