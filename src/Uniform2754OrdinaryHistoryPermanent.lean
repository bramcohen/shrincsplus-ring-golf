import Uniform2754OrdinaryHistoryMenuPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def peak (L : List Column) (f : Column → ℕ) := (L.map f).foldr max 0

theorem peakGe {v : Column} {L : List Column} (h : v ∈ L) (f : Column → ℕ) :
    f v ≤ peak L f := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

def single (x : Column) := x.1+x.2.1+x.2.2

def pair (x y : Column) :=
  x.1*(y.2.1+y.2.2)+x.2.1*(y.1+y.2.2)+x.2.2*(y.1+y.2.1)

def permanent (x y z : Column) :=
  x.1*(y.2.1*z.2.2+y.2.2*z.2.1)+x.2.1*(y.1*z.2.2+y.2.2*z.1)+x.2.2*(y.1*z.2.1+y.2.1*z.1)

def top (a c : ℕ) : List ℕ → ℕ
  | [] => 1
  | [i] => peak (choices a c (clip i)) single
  | [i,j] => peak (choices a c (clip i)) fun x =>
      peak (choices a c (clip j)) (pair x)
  | [i,j,k] => peak (choices a c (clip i)) fun x =>
      peak (choices a c (clip j)) fun y =>
      peak (choices a c (clip k)) (permanent x y)
  | _ => 0

theorem fee1 {a c i : ℕ} {x : Column} (hx : under x (choices a c (clip i))) :
    single x ≤ top a c [i] := by
  obtain ⟨u,hu,h1,h2,h3⟩ := hx
  apply le_trans _ (peakGe hu single)
  unfold single
  omega

theorem fee2 {a c i j : ℕ} {x y : Column} (hx : under x (choices a c (clip i)))
    (hy : under y (choices a c (clip j))) :
    pair x y ≤ top a c [i,j] := by
  obtain ⟨u,hu,h1,h2,h3⟩ := hx
  obtain ⟨v,hv,k1,k2,k3⟩ := hy
  unfold top
  apply le_trans _ (peakGe hu _)
  apply le_trans _ (peakGe hv _)
  unfold pair
  gcongr

theorem fee3 {a c i j k : ℕ} {x y z : Column} (hx : under x (choices a c (clip i)))
    (hy : under y (choices a c (clip j))) (hz : under z (choices a c (clip k))) :
    permanent x y z ≤ top a c [i,j,k] := by
  obtain ⟨u,hu,h1,h2,h3⟩ := hx
  obtain ⟨v,hv,k1,k2,k3⟩ := hy
  obtain ⟨w,hw,r1,r2,r3⟩ := hz
  unfold top
  apply le_trans _ (peakGe hu _)
  apply le_trans _ (peakGe hv _)
  apply le_trans _ (peakGe hw _)
  unfold permanent
  gcongr

def calendarSlots (lag i j k : ℕ) :=
  List.replicate i (lag+4) ++ List.replicate j (lag+8) ++ List.replicate k (lag+12)

def coefficient (a c lag i j k : ℕ) : ℚ :=
  (top a c (calendarSlots lag i j k) : ℚ) /
    (2048^(i+j+k) * i.factorial * j.factorial * k.factorial)

#print axioms fee1
#print axioms fee2
#print axioms fee3
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
