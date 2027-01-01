import ReaderPlaceFill2752
import Uniform2752LocalTop
import Uniform2754TransportBottomFields
import Uniform2752PlayerGuards

/-! ReaderPlacementDesign2752 §4. A genuine deep query has exactly
the row and degree of its bottom seed packet. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {sz : Sizes} {K : Type} (Δ : Deep sz K)

theorem genuine_deep_seed (sites : AllSites Δ) {sk : SecretKey} {q : Query} {c : DCell}
    (g : Gen sk q) (e : deepAt Δ q = some c) : kind Δ c.1 = .seed := by
  have hv := (deepAt_some Δ e).2.2
  have low : q.2.toNat % 256 = 231 := hv ▸ deep_low c
  have bot : Bottom q := by
    rcases g with ⟨hs,_⟩ | ⟨_,hc|hb,_⟩
    · have h := hs.2.1
      omega
    · have h := hc.2.1
      omega
    · exact hb
  obtain ⟨p,i,x,y,h⟩ := bot.2
  unfold cellVal at hv
  have eq := Bottom.packet_indices_eq (Fin.ext (hv.trans h.symm))
  apply kind_seed Δ _ (sites _ _)
  · rw [eq.2.1]; rfl
  · rw [eq.2.2.2]

theorem genuine_word {m : ℕ} (fs : Fin m → Family sz K) (bg : Query → BitVec 256)
    (sk : SecretKey) (gd : GateDisj fs Δ) (I : Query → BitVec 256) (sites : AllSites Δ) :
    ∀ q, Gen sk q → placeT fs Δ bg sk I q = I q :=
  hI_of_seed fs Δ bg sk gd I fun _ _ g e => Or.inl (genuine_deep_seed Δ sites g e)

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
