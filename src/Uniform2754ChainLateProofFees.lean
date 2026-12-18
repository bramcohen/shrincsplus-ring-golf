import Uniform2754ChainLateProofSignal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {B : Type} [Fintype B] [DecidableEq B]

def chargedTypes (h : B → ℕ) (f : B → ℚ) :=
  univ.filter (fun v => 0 < h v ∧ 1 < f v)

def paidBlocks (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :=
  (chargedTypes h f).image (fun v => (r v-1)/4)

def topFactor (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) (b : ℕ) :=
  (insert 1 (((chargedTypes h f).filter (fun v => (r v-1)/4 = b)).image f)).max'
    (insert_nonempty _ _)

def feeByType (h : B → ℕ) (f : B → ℚ) (r : B → ℕ) :=
  (∏ v, f v ^ h v) / ∏ b ∈ paidBlocks h f r, topFactor h f r b

theorem chargedIff (g : Fin n → B) (f : B → ℚ) (v : B) :
    v ∈ chargedTypes (freq g) f ↔ (∃ i, g i = v) ∧ 1 < f v := by
  simp [chargedTypes,freq,card_pos,Finset.Nonempty]

theorem readFee {y : Bucket n} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (g : Fin n → B) (f : B → ℚ) (R : B → ℕ)
    (hf : ∀ i, f (g i) = rawFactor k x (y i) j (r i))
    (hr : ∀ i, R (g i) = r i)
    (hs : peakSet k x y j r s) :
    netCharge k x y j r s = feeByType (freq g) f R := by
  unfold netCharge feeByType
  rw [← typeProduct]
  congr 1
  · exact prod_congr rfl fun i _ => (hf i).symm
  have good (i) (hi : i ∈ s) : g i ∈ chargedTypes (freq g) f :=
    (chargedIff g f _).mpr ⟨⟨i,rfl⟩,by rw [hf]; exact hs.1 i hi⟩
  refine prod_bij (fun i _ => (r i-1)/4) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_image.mpr ⟨g i,good i hi,by rw [hr]⟩
  · exact fun _ hi _ hz e => hs.2.1 hi hz e
  · intro b hb
    obtain ⟨v,m,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨i,rfl⟩,p⟩ := (chargedIff g f v).mp m
    rw [hf] at p
    obtain ⟨a,ha,eq,_⟩ := hs.2.2 i p
    exact ⟨a,ha,by rw [hr];exact eq⟩
  · intro i hi
    unfold topFactor
    apply le_antisymm
    · apply le_max'
      exact mem_insert_of_mem (mem_image.mpr ⟨g i,mem_filter.mpr ⟨good i hi,by rw [hr]⟩,hf i⟩)
    · apply max'_le
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact (hs.1 i hi).le
      obtain ⟨v,m,rfl⟩ := mem_image.mp hz
      obtain ⟨c,e⟩ := mem_filter.mp m
      obtain ⟨⟨l,rfl⟩,p⟩ := (chargedIff g f v).mp c
      rw [hf] at p ⊢
      rw [hr] at e
      obtain ⟨a,ha,eq,le⟩ := hs.2.2 l p
      have id : a = i := hs.2.1 ha hi (eq.trans e)
      exact id ▸ le

#print axioms readFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
