import Alias29ContactsPairLastTerms
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

def endRates (w : Window) (q : ℕ) : List ℕ :=
  List.replicate (if w.ty=2 then 1 else 0) 16 ++
  List.replicate (w.z-min w.tz w.z) 4 ++
  List.replicate (min w.tz w.z) 8 ++
  List.replicate (q-w.k-w.x-w.y-w.z) (if w.z=4 then 4 else 1)

theorem endRatesOK (w : Window) (q : ℕ) : ∀ j ∈ endRates w q, j≤16 := by
  intro j h
  simp [endRates,List.mem_replicate] at h
  split_ifs at h <;> omega

def sideValue (x : HitKey) (j : ℕ) : ℚ :=
  PhysicalRanks.price x 0 (j/2048)

theorem endRatesEq (w : Window) (q : ℕ) (h : validState w q) (x : HitKey) :
    totalView w q (fun s => PhysicalRanks.price x s.live.toNat s.guardRate) =
      PhysicalRanks.price x 1 0 ^ w.k * ((endRates w q).map (sideValue x)).prod := by
  have t := h.2.2.1
  have e : min w.tz w.z - (if w.tz=2 then 1 else 0) + (if w.tz=2 then 1 else 0) =
      min w.tz w.z := by unfold within at t;split_ifs <;> omega
  have f : PhysicalRanks.price x 0 0 = 1 := by unfold PhysicalRanks.price;ring
  have g : guardUnit (reserveStatus w)=(if w.z=4 then 4 else 1) := by
    unfold reserveStatus;split <;> rfl
  have l : (reserveStatus w).live.toNat=0 := by unfold reserveStatus;split <;> rfl
  simp only [totalView,blockProduct,palette,endRates,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate,guardUnitEq,g,l,sideValue]
  have m (a t : ℕ) : (fictive a t).live.toNat = 0 := rfl
  simp only [m,show Status.centered.live.toNat=1 from rfl,
    show guardUnit .centered = 0 from rfl,show guardUnit (fictive 1 1)=0 from rfl,
    show guardUnit (fictive 2 1)=0 from rfl,show guardUnit (fictive 2 2)=0 from rfl,
    show guardUnit (fictive 2 4)=16 from rfl,show guardUnit (fictive 3 1)=4 from rfl,
    show guardUnit (fictive 3 2)=8 from rfl,show guardUnit (fictive 3 4)=8 from rfl,
    Nat.cast_one,Nat.cast_zero,zero_div,f,one_pow,one_mul,mul_one,←pow_add,e]
  norm_num
  ring
#print axioms endRatesEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
