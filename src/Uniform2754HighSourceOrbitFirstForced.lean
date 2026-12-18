import Uniform2754HighSourceOrbitFirstPricing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
variable {k : Fin 3} {d c : ℕ} {P : Ticket → Prop}

def word (k : Fin 3) (P : Ticket → Prop) (c : ℕ) (s : Site) : List Bool → Ticket → Prop
  | [],x => P x ∧ (Event.path k x).site c=s
  | b::bs,x => word k (fun y => P y ∧ (Event.path k y).site c=s ∧ Event.turn y c=b)
      (c+1) (step s b) bs x

def atPin (k : Fin 3) (P : Ticket → Prop) (c : ℕ) (s : Site) :=
  probability (fun x => P x ∧ (Event.path k x).site c = s)

theorem atPinNN (k : Fin 3) (P : Ticket → Prop) (c : ℕ) (s : Site) :
    0 ≤ atPin k P c s := probNN _

theorem continueBits (h : Exposed k d P) (s : Site) (bs : List Bool) (time : c+bs.length ≤ 46) :
    probability (word k P c s bs) * 2^bs.length ≤ atPin k P c s * 2^(d-c) := by
  induction bs generalizing P c s d with
  | nil =>
    have w : word k P c s [] = fun x => P x ∧ (Event.path k x).site c=s :=
      funext fun x => by rw [word]
    rw [w,List.length_nil,pow_zero,mul_one]
    exact le_mul_of_one_le_right (atPinNN _ _ _ _) (one_le_pow₀ (by norm_num))
  | cons b bs ih =>
    rw [List.length_cons] at time
    let Q := fun x => P x ∧ (Event.path k x).site c=s ∧ Event.turn x c=b
    have e : Exposed k (max d (c+1)) Q :=
      (h.later (le_max_left ..)).both (((exposedSite k (by omega : c≤46) s).later
        (show c ≤ max d (c+1) by omega)).both ((exposedDir k (by omega : c<46) b).later (le_max_right ..)))
    have w : word k P c s (b::bs) = word k Q (c+1) (step s b) bs :=
      funext fun x => by rw [word]
    have u := ih (c:=c+1) e (step s b) (by omega)
    rw [w,List.length_cons,pow_succ (2:ℚ) bs.length,←mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right u (by norm_num : (0:ℚ)≤2)) ?_
    by_cases early : d ≤ c
    · have z := bitAfter ((h.later early).both (exposedSite k (by omega : c≤46) s))
        (by omega) s (fun _ m => m.2) b
      have a : atPin k Q (c+1) (step s b) ≤ atPin k P c s * (1/2) :=
        le_trans (probMono fun _ m => ⟨⟨m.1.1,m.1.2.1⟩,m.1.2.2⟩) z
      rw [show max d (c+1)-(c+1)=0 by omega,show d-c=0 by omega,pow_zero,mul_one,mul_one]
      linarith only [a]
    have a : atPin k Q (c+1) (step s b) ≤ atPin k P c s :=
      probMono fun _ m => ⟨m.1.1,m.1.2.1⟩
    rw [show d-c=max d (c+1)-(c+1)+1 by omega,pow_succ (2:ℚ) (max d (c+1)-(c+1)),mul_assoc]
    exact mul_le_mul_of_nonneg_right a (by positivity)

def multiplier (d c : ℕ) : ℚ := 2^(d-c) / 2^(min 11 (c-d))

theorem eachWord (h : Exposed k d P) (s : Site) (bs : List Bool) (time : c+bs.length ≤ 46) :
    probability (word k P c s bs)*2^bs.length ≤ probability P * multiplier d c := by
  refine le_trans (continueBits h s bs time) ?_
  unfold multiplier
  by_cases earlier : d ≤ c
  · refine le_trans (mul_le_mul_of_nonneg_right (pointAfter h earlier (by omega) s) (by positivity : (0:ℚ)≤2^(d-c))) ?_
    apply le_of_eq;ring
  rw [show c-d=0 by omega,min_eq_right (by omega),pow_zero,div_one]
  exact mul_le_mul_of_nonneg_right (probMono fun _ m => m.1) (by positivity)
#print axioms continueBits
#print axioms eachWord
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
