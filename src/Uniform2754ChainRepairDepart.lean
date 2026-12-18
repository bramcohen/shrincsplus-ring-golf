import Uniform2754ChainRepairUniform
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {D S : Finset Seed} {r : Run} {M : ℚ} {t d : ℕ}

def directMass (r : Run) (M : ℚ) := M / 2^(r.finalBit-r.first)

theorem paidAt (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤44) (u : Sparse play blank D (s+r.first) M) :
    Sparse play blank D (s+r.finalBit) (directMass r M) := by
  obtain ⟨a,b,c⟩ := Run.span v h
  have y := Paired.sparseStep play (r:=Choice.plain r) (s:=s) (w:=w) (n:=0)
    (fun _ => ()) {()} u (Subset.refl _) (fun x j => ⟨m x j,trivial⟩)
    (show r.first ≤ r.finalBit from by omega) (Nat.add_zero _) (show s+r.finalBit≤44 from by omega)
    (fun _ _ => mem_singleton_self _) (fun _ _ _ _ _ => ⟨rfl,funext fun i => Fin.elim0 i⟩)
  simpa only [directMass,Choice.shape,card_singleton,Nat.cast_one,one_mul,Nat.add_sub_add_left] using y

theorem directSource (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤44) :
    Sparse play blank D (s+r.finalBit) (directMass r (2^46)) := by
  obtain ⟨_,_,_⟩ := Run.span v h
  apply paidAt m h v stop
  apply freeSource (by omega)
  intro x j y k
  by_cases e : r.toll=1
  · exact (Reentry.contact (m x j) e).2.trans (Reentry.contact (m y k) e).2.symm
  have f : r.first=0 ∧ (r.atSlot 0).central=true := by
    cases r <;> simp [Run.toll,Run.first,Run.atSlot,Reentry.Event.central] at h e ⊢
    split_ifs <;> first | rfl | omega
  have z (x) (u : x∈D) := (sameCenter (play x) w s 0).mp
    (by rw [(m x u).2 0 (by decide)]; exact f.2)
  rw [f.1]; exact (z _ j).trans (z _ k).symm

structure Depart (w : Contacts.Path) (D : Finset Seed) (d : ℕ) (M : ℚ) : Prop where
  age : d≤36
  sparse : Sparse play blank D d M
  same : ∀ x∈D,∀ y∈D,(play x).site d=(play y).site d
  away : ∀ x∈D,Released (play x) w d 2

theorem leftBlock (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤36) (l : (r.atSlot 3).live≠true)
    (u : Sparse play blank D (s+r.finalBit) M) : Depart w D (s+r.finalBit) M := by
  have a := Run.span v h
  have k (x) (e : x∈D) : Choice.Matches (play x) w s (.plain r) := ⟨m x e,trivial⟩
  refine ⟨by omega,u,fun x j y e => Choice.releasedSame (k x j) (k y e) h l,?_⟩
  intro x j
  obtain ⟨z,f,g,t,a⟩ := Choice.released (k x j) h l
  have b : (Choice.plain r).radius ≤ 2 := by change (if r.wide then 2 else 1) ≤ 2;split <;> decide
  exact ⟨z,f,g,by omega,by omega⟩
#print axioms directSource
#print axioms leftBlock
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

