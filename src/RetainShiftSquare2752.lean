import RetainShiftBudget2752
import WarmFlip2752

namespace RetainShiftPack2752
open WarmRaw2752 WarmPacked2752 WarmSheet2752 WarmPass2752 WarmClip2752
open WarmAxis2752 WarmForward2752 WarmChoice2752
open WarmAction2752 (Plan)
open WarmDemand2752 (Level)
open WarmFlip2752 (encode_congr)
set_option autoImplicit false
set_option maxHeartbeats 1700000

def box (D : Nat) : Layout := ⟨53*D+4,D+2,D+1,D+1,D+1,false,false⟩

def reverse (D w : Nat) :=
  let p := plane (box D)
  encode p (fun n => (w >>> (p*(D-n))) % 2^p) (D+1)

theorem sheet_eq (D n : Nat) (u : Rows) (hn : n ≤ D) :
    sheet (box D) n (u n) = coeff (box D) u n := by
  have pos : Positive (box D) := by simp [Positive,box]
  rw [← WarmRect2752.rect_sheet pos,coeff,WarmRect2752.rect,WarmRect2752.rect]
  apply encode_congr
  intro s hs
  apply encode_congr
  intro i hi
  by_cases h : s < D+1
  · exact if_pos ⟨h,hi⟩
  · rw [localRow, clip, if_neg (fun a => h a.1)]
    simp only [turn, orient, if_neg (show ¬s ≤ n by omega)]

theorem safe (D : Nat) (fs : List Level) : AllSafe (box D) D fs := by
  intro f hf n hn
  exact ⟨Or.inr (show n+1 < D+1 by omega), Or.inl (Nat.lt_succ_self _)⟩

def fetch (D : Nat) (x : Mode) (fs : List Level) (plan : Plan) (r : Nat) :=
  reverse D (value (box D) x D fs plan r)

theorem fetch_eq {D a b r : Nat} {x : Mode} {fs : List Level} {plan : Plan}
    (h : Budget fs a b) (lo : 12 ≤ x.pad) (hi : x.pad ≤ 194) (hr : r ≤ 512)
    (ok : covered (box D) x D fs plan r = true) :
    fetch D x fs plan r = eval (box D) (atR (raw x fs) r) D := by
  obtain ⟨k,hk,hb⟩ := h.single
  have setup : WarmJoin2752.Setup (box D) x D 21 (WarmMask2752.trim (box D)) :=
    ⟨by simp [Positive,box],by simp [size,box],rfl,lo,hi,WarmMask2752.law _⟩
  have fit := WarmBound2752.bounded hi hb hk setup.width
  simp only [covered,bank,Bool.and_eq_true] at ok
  unfold fetch value bank
  rw [WarmJoin2752.root setup (safe D fs) hb hk plan ok.1 hr ok.2]
  apply encode_congr
  intro n hn
  have h : n ≤ D := by omega
  have e := WarmPlanes2752.read_plane (plane (box D))
    (fun i => sheet (box D) i (raw x fs i r)) D n h
    (fun i hu => sheet_fits _ _ _ (fit _ _ hr hu))
  exact e.trans (sheet_eq D n (atR (raw x fs) r) h)

end RetainShiftPack2752
