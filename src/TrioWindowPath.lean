import TrioWindow
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
private theorem off : offset 13=41 ∧ offset 12=38 := by
  have h := Trio.Joint.endOffset
  rw [show 14 = 13+1 from rfl, Trio.Joint.nextOffset] at h
  change offset 13+3=44 at h
  have q := Trio.Joint.nextOffset 12
  change offset 13=offset 12+3 at q
  omega
def u40 (p : Path) := (wire p).val/16%2049
def finalOwner (p : Path) := (2*((wire p).val/2%2049)+(wire p).val%2)%512
variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
theorem wireOwner (hi : layer i = 0) (p : Path) : (addr i p).val = finalOwner p := by
  have ui : U i = 16 := by simp [U,hi]
  rw [addrVal,ui,Trio.Joint.actual p 13 2 (by decide) (by decide)]
  have hb := Trio.Joint.wireBit p (r:=13) (d:=2) (by decide) (by decide)
  rw [show offset 13+2+1=44 by rw [off.1], Trio.Joint.read] at hb
  rw [show 2^(44-44)=(1:ℕ) by decide,Nat.div_one] at hb
  change Whole2049.bit (tag p 0) 13 2 = (wire p).val%2 at hb
  rw [hb,Trio.Joint.read,off.1]
  rfl

theorem keyOwner (hi : layer i = 0) (p : Phys) : (dest i p).val = address (lateKey p) := by
  have e : wire (liftPath p) = encode p := by
    unfold wire
    apply congrArg encode
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change (p.1.val+16*0)%16=p.1.val
    omega
  change (addr i (liftPath p)).val = _
  rw [wireOwner i hi,finalOwner,e]
  unfold lateKey address
  simp only
  rw [←Nat.mod_add_mod (8*(_%2049)) 2049 _,Nat.mul_mod_mod,Nat.mod_add_mod]
  have eq (n : ℕ) : n/2=8*(n/16)+n%16/2 := by omega
  rw [eq (encode p).val]
  have eq' (n : ℕ) : n%16%2=n%2 := by omega
  rw [eq']

private theorem gen (x y z : ℕ) (hz : z<2) (g : (2*x+z)%2049=y ∨ (2*x+(1-z))%2049=y) :
    y=2*x%2049 ∨ y=(2*x+1)%2049 := by
  rcases (show z=0 ∨ z=1 by omega) with h|h
  · rw [h,Nat.add_zero,Nat.sub_zero] at g
    exact g.imp Eq.symm Eq.symm
  rw [h,Nat.sub_self,Nat.add_zero] at g
  exact g.symm.imp Eq.symm Eq.symm

theorem actualSite (v : Path) (s : ℕ)
    (h : pos 16 (tag v 0) 12 3 = s ∨ endpoint 16 v 12 2 = s) :
    s=2*u40 v%2049 ∨ s=(2*u40 v+1)%2049 := by
  let b := Whole2049.bit (tag v 0) (code 16 12) 2
  have hb : b<2 := Nat.mod_lt _ (by decide)
  have hp : pos 16 (tag v 0) 12 2 = u40 v := by
    rw [Trio.Joint.actual v 12 2 (by decide) (by decide),Trio.Joint.read,off.2]
    rfl
  change (2*pos 16 (tag v 0) 12 2+b)%2049=s ∨ (2*pos 16 (tag v 0) 12 2+(1-b))%2049=s at h
  rw [hp] at h
  exact gen _ _ _ hb h

def owners (S : Finset (Fin (load i))) := S.image fun j => finalOwner (B j)
theorem windowCover (hi : layer i=0) :
    lateKeys i B R ⊆ univ.biUnion (fun j =>
      (keys (u40 (B j)) (owners i B univ)).image (decode (u40 (B j)))) := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  obtain ⟨hs,ho⟩ := mem_filter.mp hp
  have h := supportSite i B R hi p hs 12 2 (by decide) (by decide)
  rw [siteBits _ _ _ (by decide) (by decide),prefixNum,off.2] at h
  obtain ⟨j,hj⟩ : ∃ j, pos 16 (tag (B j) 0) 12 3 = flippedEnd ((encode p).val/8) ∨
      endpoint 16 (B j) 12 2 = flippedEnd ((encode p).val/8) := by
    rcases mem_union.mp h with h|h
    · obtain ⟨j,_,e⟩ := mem_image.mp h
      exact ⟨j,Or.inl e⟩
    obtain ⟨j,_,e⟩ := mem_image.mp h
    exact ⟨j,Or.inr e⟩
  have ht := actualSite _ _ hj
  have flip (n : ℕ) : flippedEnd (n/8) = (2*(n/16%2049)+(1-n%16/8))%2049 := by
    unfold flippedEnd
    rw [←Nat.mod_add_mod (2*(n/16%2049)) 2049 _,Nat.mul_mod_mod,Nat.mod_add_mod]
    have a : n/8/2=n/16 := by omega
    have b : n/8%2=n%16/8 := by omega
    rw [a,b]
  rw [flip] at ht
  obtain ⟨k,hk,e⟩ := inWindow _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) ht
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,?_⟩,e⟩⟩
  have count : (hits i p B).card ≠ 0 := by
    rw [←countHits i p B R,Trio.number,Rank.stable]
    exact ho
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero count)
  have he := congrArg Fin.val (mem_filter.mp hl).2
  rw [wireOwner i hi,keyOwner i hi] at he
  rw [←decodeAddr _ _ hk,u40,e]
  exact mem_image.mpr ⟨l,mem_univ _,he⟩

theorem windowCount (hi : layer i=0) :
    (lateKeys i B R).card ≤ ∑ j, (keys (u40 (B j)) (owners i B univ)).card := by
  exact (card_le_card (windowCover i B R hi)).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
#print axioms windowCount
end Window
end
end Short2755.Primary.TrioCross
