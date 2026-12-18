import TrioRarePrice
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Trio.Joint (offset encode underlying wire Wire)
variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
def supported := univ.filter fun x => Trio.direct i B R x ≠ 0
def maskSites (r d : ℕ) :=
    (univ.image fun n => pos 16 (tag (B n) 0) r (d+1)) ∪ (univ.image fun n => endpoint 16 (B n) r d)
theorem siteCount (r d : ℕ) : (maskSites i B r d).card ≤ 2 * load i := by
  unfold maskSites
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

theorem supportSite (hi : layer i=0) (p : Phys) (hp : p ∈ supported i B R)
    (r d : ℕ) (hr : r<13) (hd : d<width 16 r) :
    endpoint 16 (liftPath p) r d ∈ maskSites i B r d := by
  let s : Fin 14 := ⟨code 16 r,early 16 (by omega)⟩
  have he : 16*2^layer i = 16 := by simp [hi]
  by_contra no
  have zero : Trio.cuts i B R p s = 0 := by
    unfold Trio.cuts Trio.ratioAt
    rw [he]
    apply Eq.trans _ (umean_const Word 0)
    apply umean_congr
    intro a
    apply if_neg
    intro ok
    apply no
    rcases ok r (by omega) rfl d hd with seen|k|hit
    · obtain ⟨_,⟨n,rfl⟩,e⟩ := seen
      exact mem_union_left _ (mem_image.mpr ⟨n,mem_univ _,e⟩)
    · have := k.1; omega
    · obtain ⟨n,e,_⟩ := hit
      exact mem_union_right _ (mem_image.mpr ⟨n,mem_univ _,e⟩)
  apply (mem_filter.mp hp).2
  rw [Trio.direct,prod_eq_zero (mem_univ s) zero,mul_zero]

def flippedEnd (z : ℕ) := (2*(z/2)+(1-z%2))%2049
theorem siteBits (p : Phys) (r d : ℕ) (hr : r<13) (hd : d<width 16 r) :
    endpoint 16 (liftPath p) r d = flippedEnd (prefixNum (encode p) (offset r+d+1)) := by
  have e : underlying (liftPath p) = p := by
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change (p.1.val+16*0)%16=p.1.val
    omega
  have ht := Trio.Joint.offLe (r:=r+1) (by omega)
  rw [Trio.Joint.nextOffset] at ht
  have q := Trio.Joint.quotient (liftPath p) (x:=offset r+d) (y:=1) (by omega)
  rw [pow_one] at q
  unfold endpoint RootPrice.sib
  rw [step,if_neg (by omega),Trio.Joint.actual _ r d (by omega) hd,Trio.Joint.wireBit _ (by omega) hd,
     ←q,←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  unfold Trio.Joint.read wire
  rw [e]
  rfl

private theorem next11 (x y : ℕ) (a : x/2048 = y/2048)
    (b : flippedEnd x = flippedEnd y) : x=y := by
  unfold flippedEnd at b
  have e (z : ℕ) : (2*(z/2)+(1-z%2))/2048=z/2048 := by
    rw [show 2048=2*1024 by decide,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    rw [show (2*(z/2)+(1-z%2))/2=z/2 by omega]
  have q := (e x).trans (a.trans (e y).symm)
  have l : 2*(x/2)+(1-x%2)=2*(y/2)+(1-y%2) := by omega
  have m : x/2=y/2 := by omega
  omega
private theorem recover48 (x y : Wire)
    (a : flippedEnd (prefixNum x 7) = flippedEnd (prefixNum y 7))
    (b : flippedEnd (prefixNum x 18) = flippedEnd (prefixNum y 18))
    (c : flippedEnd (prefixNum x 29) = flippedEnd (prefixNum y 29))
    (d : flippedEnd (prefixNum x 40) = flippedEnd (prefixNum y 40))
    (e : x.val%16 = y.val%16) : x=y := by
  have h (z : Wire) : prefixNum z 7 / 2048 = 0 := by
    have := z.isLt
    norm_num [prefixNum]
    omega
  have a' := next11 _ _ ((h x).trans (h y).symm) a
  have b' := next11 _ _ (by unfold prefixNum; rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; exact a' : prefixNum x 18 / 2048 = prefixNum y 18 / 2048) b
  have c' := next11 _ _ (by unfold prefixNum; rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; exact b' : prefixNum x 29 / 2048 = prefixNum y 29 / 2048) c
  have d' := next11 _ _ (by unfold prefixNum; rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; exact c' : prefixNum x 40 / 2048 = prefixNum y 40 / 2048) d
  change x.val/16=y.val/16 at d'
  exact Fin.ext ((Nat.div_add_mod x.val 16).symm.trans (by rw [d',e,Nat.div_add_mod]))

theorem supportCount (hi : layer i = 0) :
    (supported i B R).card ≤ (2*load i)^4 * 16 := by
  let key (p : Phys) := (endpoint 16 (liftPath p) 1 2,endpoint 16 (liftPath p) 5 0,
      endpoint 16 (liftPath p) 8 2,endpoint 16 (liftPath p) 12 1,(encode p).val%16)
  let space := maskSites i B 1 2 ×ˢ maskSites i B 5 0 ×ˢ maskSites i B 8 2 ×ˢ
    maskSites i B 12 1 ×ˢ range 16
  have inRange : Set.MapsTo key ↑(supported i B R) ↑space := by
    intro p hp
    simp only [key,space,mem_coe,mem_product,mem_range]
    exact ⟨supportSite i B R hi p hp _ _ (by decide) (by decide),
      supportSite i B R hi p hp _ _ (by decide) (by decide),
      supportSite i B R hi p hp _ _ (by decide) (by decide),
      supportSite i B R hi p hp _ _ (by decide) (by decide),Nat.mod_lt _ (by decide)⟩
  have inj : Set.InjOn key ↑(supported i B R) := by
    intro p _ q _ eq
    simp only [key,Prod.mk.injEq,siteBits _ 1 2 (by decide) (by decide),
      siteBits _ 5 0 (by decide) (by decide),siteBits _ 8 2 (by decide) (by decide),
      siteBits _ 12 1 (by decide) (by decide)] at eq
    exact Trio.Joint.encodeInj (recover48 _ _ eq.1 eq.2.1 eq.2.2.1 eq.2.2.2.1 eq.2.2.2.2)
  apply (card_le_card_of_injOn key inRange inj).trans
  simp only [space,card_product,card_range]
  have keep := siteCount i B
  rw [show (2*load i)^4*16=(2*load i)*(2*load i*((2*load i)*(2*load i*16))) by ring]
  exact Nat.mul_le_mul (keep _ _) (Nat.mul_le_mul (keep _ _) (Nat.mul_le_mul (keep _ _) (Nat.mul_le_mul (keep _ _) le_rfl)))
#print axioms supportCount
end
end Short2755.Primary.TrioCross
