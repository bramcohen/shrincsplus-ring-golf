import Alias29ContactsWaves
import Alias29ContactsGuardTail
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch Wave
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
theorem compression {q a b c : ℕ} (ha : a=2049 ∨
      b * min (a+1) (2^11) + q*work (a+1) 11 < (a+1)*2^11)
    (hb : c * min (b+1) (2^11) + q*work (b+1) 11 < (b+1)*2^11)
    (hc : (3*q) * min (c+1) (2^11) + q*work (c+1) 11 < (c+1)*2^11)
    (k : Fin 3) (x : Bucket q) : sizeFactor k x ≤ a * (b*c) := by
  let p := Event.tapes k x
  have hq := Fintype.card_fin q |>.le
  have h44 : (known p 44).card ≤ 3*q := by
    apply shrink p (t:=44) (h:=2) hq (by decide) (by decide) ((Wave.finalSize p).trans hq)
    have e := Nat.min_le_right (3*q+1) (2^2)
    have f : work (3*q+1) 2 ≤ 8 := by rw [work,work,work];omega
    have u := Nat.mul_le_mul_left q e
    have v := Nat.mul_le_mul_left q f
    omega
  have h33 := shrink p (t:=33) (h:=11) hq (by decide) (by decide) h44 c hc
  have h22 := shrink p (t:=22) (h:=11) hq (by decide) (by decide) h33 b hb
  have h11 : (known p 11).card ≤ a := by
    rcases ha with rfl|h
    · exact (card_le_univ _).trans (Fintype.card_fin _).le
    exact shrink p (t:=11) (h:=11) hq (by decide) (by decide) h22 a h
  exact Nat.mul_le_mul h11 (Nat.mul_le_mul h22 h33)

def edgeCut (k : Fin 3) := if k=0 then 69 else if k=1 then 73 else 74
def capAt (q : ℕ) :=
  if q=69 then 1759*(1176*778) else if q=70 then 1861*(1208*792) else 2049*(1311*835)
def shortWave : RawRates := fun k q => if edgeCut k ≤ q ∧ q < cut k then
  Load.unitCap k * wavePrice q (capAt q) else 0
theorem waveCase (k : Fin 3) (q : ℕ) (h : edgeCut k ≤ q) (l : q < cut k) :
    avg (External.regular k q) ≤ shortWave k q := by
  rw [shortWave,if_pos ⟨h,l⟩]
  apply waveAverage
  have u : q=69 ∨ q=70 ∨ q=73 := by
    unfold cut edgeCut at *
    split_ifs at * <;> omega
  rcases u with rfl|rfl|rfl
  · exact compression (a:=1759) (b:=1176) (c:=778) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=1861) (b:=1208) (c:=792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) k
  · exact compression (a:=2049) (b:=1311) (c:=835) (Or.inl rfl) (by decide +kernel)
      (by decide +kernel) k
#print axioms waveCase
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
