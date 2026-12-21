import Uniform2754WorkerPriceBridge
import Uniform2754LateWeightedHighAll
import Uniform2754LateWeightedLinkHigh

/-! Keep the archived choice of projected cells while using the new
tick table and the actual census moments. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace Billing

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

private def entry (r : _root_.Uniform2754.PriceTable.Row) (s : ℕ) : High :=
  ⟨⟨r.idx%3,Nat.mod_lt _ (by decide)⟩,r.q,r.t-1,s,r.ticks s⟩

private def byWidth (k : Fin 3) := cellsHigh.filter fun x => x.k == k

private theorem agree : _root_.Uniform2754.PriceTable.rows.flatMap (fun r => r.sizes.map (entry r)) =
    byWidth 0 ++ byWidth 1 ++ byWidth 2 := by decide +kernel

theorem price_selected (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (hp : _root_.Uniform2754.PriceBridge.proj k n j m) :
    (⟨k,n,j,m.val+3,EndTable.endTicks k.val n j m.val⟩ : High) ∈ cellsHigh := by
  obtain ⟨r,h,mem⟩ := hp
  obtain ⟨hr,hw,hn,ht⟩ := _root_.Uniform2754.PriceBridge.lookup_spec h
  have hit : entry r (m.val+3) ∈ _root_.Uniform2754.PriceTable.rows.flatMap (fun a => a.sizes.map (entry a)) :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨m.val+3,mem,rfl⟩⟩
  rw [agree] at hit
  have key : entry r (m.val+3) =
      ⟨k,n,j,m.val+3,EndTable.endTicks k.val n j m.val⟩ := by
    simp [entry,_root_.Uniform2754.PriceTable.Row.ticks,hw,hn,ht,Nat.mod_eq_of_lt k.isLt]
  rw [key] at hit
  simp only [byWidth,List.mem_append,List.mem_filter] at hit
  rcases hit with ((h|h)|h) <;> exact h.1

private theorem loads :
    _root_.Uniform2754.PriceTable.rows.all (fun r => decide (r.q ≤ 77)) = true := by
  decide +kernel

theorem price_range (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (hp : _root_.Uniform2754.PriceBridge.proj k n j m) : n ≤ 77 := by
  obtain ⟨r,h,_⟩ := hp
  obtain ⟨hr,_,hn,_⟩ := _root_.Uniform2754.PriceBridge.lookup_spec h
  rw [←hn]
  exact of_decide_eq_true (List.all_eq_true.mp loads r hr)

theorem price_booked (h : Checked High.valid cellsHigh)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (ordered : ∀ k e j m, Link.Cell k e j m →
      ¬ _root_.Uniform2754.PriceBridge.proj k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) :
    Link.BookedCovers _root_.Uniform2754.PriceBridge.proj target moments O :=
  h.booked _ O (fun k e j m _ hp => price_selected k (e+1) j m hp) ordered

#print axioms price_selected
#print axioms price_range
#print axioms price_booked
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
