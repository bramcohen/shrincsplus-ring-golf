import Uniform2754CompleteStampRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

theorem packet_read {s base l c : ℕ} {a : Fin 4} {v : PacketCode}
    (h : v ∈ packetCodes s a base l g c) :
    ReadsPairs (fun E => packetFee s a E v.1) v.2.1 := by
  induction l generalizing g c v with
  | zero =>
    rw [packetCodes,mem_singleton] at h
    subst v
    exact reads_nil
  | succ l ih =>
    rw [packetCodes] at h
    split at h
    · rw [mem_singleton] at h
      subst v
      exact reads_nil
    obtain ⟨k,_,m⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,b⟩ := mem_biUnion.mp m
    obtain ⟨e,he,rfl⟩ := mem_image.mp b
    exact reads_pair _ hu (fun _ E => packetFee s a E e.1) (ih he)

theorem route_read {s j r c fuel : ℕ} {a : Fin 4} {policy : Policy} {v : RouteCode}
    (h : v ∈ routeCodes s q a policy fuel j r g c) :
    ReadsPairs (fun E => sortedFee s a E v.length j r) v.sizes := by
  induction fuel generalizing j r g c v with
  | zero => simp [routeCodes] at h
  | succ fuel ih =>
    rw [routeCodes] at h
    split at h
    · split at h
      · rw [mem_singleton] at h
        subst v
        exact reads_nil
      obtain ⟨m,_,b⟩ := mem_biUnion.mp h
      obtain ⟨u,hu,w⟩ := mem_biUnion.mp b
      obtain ⟨e,he,rfl⟩ := mem_image.mp w
      exact reads_pair _ hu
        (fun k E => sortedFee s a E e.length (Hybrid.step j r k) (r-k)) (ih he)
    simp at h

theorem record_read {s r c : ℕ} {a : Fin 4} {policy : Policy} {v : RecordCode}
    (h : v ∈ recordCodes s q a policy r g c) :
    ReadsPairs (fun E => sketchFee s r a E v.1) v.2.1 := by
  rcases mem_union.mp h with h|h
  · split at h
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      simpa only [List.append_nil,sketchFee] using reads_pair _ hu (fun _ E => E) reads_nil
    simp at h
  obtain ⟨e,he,b⟩ := mem_biUnion.mp h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp b
  exact (route_read he).append (packet_read hw)

#print axioms record_read

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
