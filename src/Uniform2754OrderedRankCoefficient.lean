import Uniform2754OrderedWordMean
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

theorem restoreList (E : Finset (Fin 4)) : (asList E).toFinset = E := by
  ext i
  rw [List.mem_toFinset,listMem]

theorem recover (y : Paired.Row (Fin n) j) :
    asList (holesRow j Y y).toFinset = holesRow j Y y := by
  obtain ⟨x,w⟩ := y
  rw [asHoles,restoreList]

theorem rankAt (u : Leg n) (time : 4*j.val=d) :
    u.rankMass d = avg (fun y => Contacts.Masks.ind (u.mask=holesRow j u.run y)) := by
  have hd : d/4<11 := by omega
  have eq : (⟨d/4,hd⟩ : Fin 11) = j := Fin.ext (show d/4=j.val by omega)
  rw [Leg.rankMass,dif_pos hd,eq]

def rankCoeff (σ : CarrierAccept.Shape) (m : CarrierFinite.Mask) (W : RankWord) :=
  wordRank j W m.toFinset / (σ.2.1.factorial:ℚ)

theorem rankExact (time : 4*j.val=d) (ht : t∈strips g q f d M z p σ) :
    rankFee σ (rankKey t) = rankCoeff j σ t.mask (runs (rankKey t)) := by
  obtain ⟨b,⟨av,_,_⟩,rfl⟩ := mem_strips.mp ht
  have real : (chart g d b).real g q f d M z := ⟨b,av,rfl⟩
  have canon : asList b.Y.mask.toFinset = b.Y.mask := by
    obtain ⟨u,_,valid,rfl⟩ := av
    obtain ⟨k,_,y,e⟩ := valid.2.2.2.2
    change asList u.mask.toFinset = u.mask
    rw [e,recover]
  change b.Y.ranks d / _ = wordRank j (runs (rankKey (anon z (chart g d b)).strip))
    b.Y.mask.toFinset / (σ.2.1.factorial:ℚ)
  rw [←wordMean j real,canon,Body.ranks,rankAt j _ time]
  rfl

#print axioms rankExact
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
