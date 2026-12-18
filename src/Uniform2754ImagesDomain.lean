import Uniform2754ImagesRead
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

def book : Finset Query := Finset.univ.image (fun b : BitVec 512 => (⟨0,b⟩ : Query))
theorem included {q : Query} (h : q.1 = 0) : q ∈ book := by
  rcases q with ⟨n,b⟩
  change n = 0 at h
  subst n
  exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

theorem only_one (t : Tips) (j : Slots) : ((rows t).ask j).1 = 0 := by
  rcases j with j|j|j|j
  · rfl
  · exact ((lower (i:=0) (by decide)
      ⟨Alias29.Shortage.Keys.Family.branchID,Alias29.Shortage.Keys.Family.branch_inj⟩
      Alias29.Shortage.Keys.Family.l1.limit t.a).inside j :
        Alias29.Shortage.Keys.Family.region 1 _).1
  · exact ((lower (i:=1) (by decide)
      ⟨Alias29.Shortage.Keys.Family.tailID,Alias29.Shortage.Keys.Family.tail_inj⟩
      Alias29.Shortage.Keys.Family.l2.limit t.b).inside j :
        Alias29.Shortage.Keys.Family.region 2 _).1
  · exact ((lower (i:=2) (by decide) ⟨Fin.val,Fin.val_injective⟩
      Alias29.Shortage.Keys.Family.l3.limit t.c).inside j :
        Alias29.Shortage.Keys.Family.region 3 _).1

def physicalRun (seed : BitVec 128) := readAll book seed
  (fun t j => included (only_one t j)) (fun _ => included rfl) (fun _ => included rfl)

theorem physical_law (seed : BitVec 128) : Fair (physicalRun seed) :=
  readAll_law book seed (fun t j => included (only_one t j))
    (fun _ => included rfl) (fun _ => included rfl)
#print axioms physical_law
end
end Alias29.U2754.Images.Bank
