import Uniform2754ChainHistoryCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts DeltaReturn Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
def envelope (u b t j : ℕ) : Kind → ℚ
 | .center => 1
 | .one | .two => 0
 | .fresh => (spike t j : ℚ)/4096
 | .older => if j=0 then 2/4096 else 1/4096
 | .free => startRate u b
theorem freshOK {u b : ℕ} (hu : Width u) (pos : 0<b) : 1/4096 ≤ startRate u b := by
 rcases hu with rfl|rfl|rfl <;> unfold startRate num den <;> split_ifs <;> first | omega | norm_num
variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
 {S : Finset X} {M : ℚ} {g : Status}
theorem envelopeBound (hu : Width u) (old : History p key w S b M g) :
  ∃ t : Fin 4, ∀ j, rateAt u b j g ≤ envelope u b t j (kind b g) := by
 cases g with
 | centered | pending => exact ⟨0,fun _ => le_rfl⟩
 | released a i rad tag =>
   have n := old.2.2.1
   have hi := old.2.2.2.1
   by_cases h : b-a = blocks i rad + 1
   · refine ⟨⟨peak (b-a) i,peakSmall h hi⟩,fun j => ?_⟩
     simp only [rateAt,kind,fee,ageKind,if_neg (show ¬ b-a ≤ blocks i rad by omega),
      if_neg (show ¬ b-a < blocks i rad by omega),if_neg (show b-a ≠ blocks i rad by omega),
      if_pos h,envelope,le_refl]
   refine ⟨0,fun j => ?_⟩
   have f := freshOK hu (show 0<b by omega)
   simp only [rateAt,kind,fee,ageKind,if_neg h]
   split_ifs <;> first | omega | (simp [envelope, *] <;> first | simpa using f | (split <;> norm_num))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
