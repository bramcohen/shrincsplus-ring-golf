import Alias29FastRows
import Alias29Specialize
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem capFast : FastRows.cap = cap := rfl
open _root_.Alias29.CDF
theorem scaleFast : FastRows.R = R := rfl
theorem accFast : FastRows.acc = _root_.Alias29.CDF.acc := by
  funext f n
  induction n with
  | zero => rfl
  | succ n h => rw [FastRows.acc,_root_.Alias29.CDF.acc,h]
theorem axisFast : FastRows.axis = _root_.Alias29.CDF.axis := by
  funext x
  rw [FastRows.axis,_root_.Alias29.CDF.axis,accFast,scaleFast]
theorem shiftsFast : FastRows.shifts = shifts := by
  rw [FastRows.shifts,shifts,axisFast]
theorem histFast : FastRows.hist = hist := by
  funext x y
  rw [FastRows.hist,hist,accFast,scaleFast]
theorem packedFast : FastRows.packed = packed := by
  funext x
  rw [FastRows.packed,packed,shiftsFast,histFast]
  rfl
theorem chunkFast : FastRows.chunk = chunk := by
  funext b z w
  rw [FastRows.chunk,chunk,packedFast]
theorem cntFast : FastRows.cnt = cnt := by
  funext b x y z w
  rw [FastRows.cnt,cnt,chunkFast,scaleFast]
def abstractRow (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) (e : Atom) :=
  let u := restrictTo b e (tuple4 x y z w)
  let A := fn b (u 0) (u 1) (u 2) (u 3) * (e.copies * v^e.stay)
  let n := cap b+1
  match e.visit with
  | 0 => if n ≤ x then A else 0
  | 1 => if n ≤ y then A else 0
  | 2 => if n ≤ z then A else 0
  | 3 => if n ≤ w then A else 0
  | _ => A
def form_central (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then fn b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then fn b x y n n * (2 * v^0) else 0) + (
  (if n ≤ w then fn b x y z n * (1 * v^0) else 0) + (
  fn b x y z w * (1 * v^1) + (
  0)))))

theorem model_central (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_central g b v x y z w = ((aligned 0).map (abstractRow g b v x y z w)).sum := by
  rw [show aligned 0 = ([⟨0,0,0,8,0⟩,⟨0,1,1,4,0⟩,⟨0,2,2,2,0⟩,⟨0,3,3,1,0⟩,⟨0,4,4,1,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem central_ok (b v x y z w : ℕ) :
    FastRows.central b v x y z w = fastList b v x y z w (aligned 0) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.central = form_central FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_central cnt b v x y z w
def form_front00 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (16 * v^0) else 0) + (
  fn b x n n n * (0 * v^0) + (
  (if n ≤ y then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then fn b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then fn b n y z n * (2 * v^0) else 0) + (
  fn b n y z w * (2 * v^1) + (
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (0 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))))))))

theorem model_front00 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_front00 g b v x y z w = ((cohort 0 0 false).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 0 0 false = ([⟨0,0,0,16,0⟩,⟨0,1,4,0,0⟩,⟨1,1,1,8,0⟩,⟨1,2,2,4,0⟩,⟨1,3,3,2,0⟩,⟨1,4,4,2,1⟩,⟨0,0,1,16,0⟩,⟨1,2,4,0,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem front00_ok (b v x y z w : ℕ) :
    FastRows.front00 b v x y z w = fastList b v x y z w (cohort 0 0 false) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.front00 = form_front00 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_front00 cnt b v x y z w
def form_front02 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (16 * v^0) else 0) + (
  fn b x n n n * (32 * v^0) + (
  (if n ≤ y then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then fn b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then fn b n y z n * (2 * v^0) else 0) + (
  fn b n y z w * (2 * v^1) + (
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))))))))

theorem model_front02 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_front02 g b v x y z w = ((cohort 0 2 false).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 0 2 false = ([⟨0,0,0,16,0⟩,⟨0,1,4,32,0⟩,⟨1,1,1,8,0⟩,⟨1,2,2,4,0⟩,⟨1,3,3,2,0⟩,⟨1,4,4,2,1⟩,⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem front02_ok (b v x y z w : ℕ) :
    FastRows.front02 b v x y z w = fastList b v x y z w (cohort 0 2 false) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.front02 = form_front02 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_front02 cnt b v x y z w
def form_front10 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (0 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))

theorem model_front10 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_front10 g b v x y z w = ((cohort 1 0 false).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 1 0 false = ([⟨0,0,1,16,0⟩,⟨1,2,4,0,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem front10_ok (b v x y z w : ℕ) :
    FastRows.front10 b v x y z w = fastList b v x y z w (cohort 1 0 false) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.front10 = form_front10 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_front10 cnt b v x y z w
def form_front12 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))

theorem model_front12 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_front12 g b v x y z w = ((cohort 1 2 false).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 1 2 false = ([⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem front12_ok (b v x y z w : ℕ) :
    FastRows.front12 b v x y z w = fastList b v x y z w (cohort 1 2 false) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.front12 = form_front12 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_front12 cnt b v x y z w
theorem front20_ok (b v x y z w : ℕ) :
    FastRows.front20 b v x y z w = fastList b v x y z w (cohort 2 0 false) := by rfl
theorem front22_ok (b v x y z w : ℕ) :
    FastRows.front22 b v x y z w = fastList b v x y z w (cohort 2 2 false) := by rfl
theorem front30_ok (b v x y z w : ℕ) :
    FastRows.front30 b v x y z w = fastList b v x y z w (cohort 3 0 false) := by rfl
theorem front32_ok (b v x y z w : ℕ) :
    FastRows.front32 b v x y z w = fastList b v x y z w (cohort 3 2 false) := by rfl
theorem front40_ok (b v x y z w : ℕ) :
    FastRows.front40 b v x y z w = fastList b v x y z w (cohort 4 0 false) := by rfl
theorem front42_ok (b v x y z w : ℕ) :
    FastRows.front42 b v x y z w = fastList b v x y z w (cohort 4 2 false) := by rfl
theorem front_ok (start m : ℕ) (hs : start ≤ 4) (hm : m=0 ∨ m=2) :
    FastRows.front start m = (fun b v x y z w => fastList b v x y z w (cohort start m false)) := by
  have h : start = 0 ∨ start = 1 ∨ start = 2 ∨ start = 3 ∨ start = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rcases hm with rfl|rfl
  · rw [FastRows.front]
    funext b v x y z w
    exact front00_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front02_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front10_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front12_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front20_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front22_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front30_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front32_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front40_ok b v x y z w
  · rw [FastRows.front]
    funext b v x y z w
    exact front42_ok b v x y z w
def form_back00 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (0 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (0 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_back00 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back00 g b v x y z w = ((cohort 0 0 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 0 0 true = ([⟨0,0,2,16,0⟩,⟨2,3,4,0,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,0,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back00_ok (b v x y z w : ℕ) :
    FastRows.back00 b v x y z w = fastList b v x y z w (cohort 0 0 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back00 = form_back00 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back00 cnt b v x y z w
def form_back02 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_back02 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back02 g b v x y z w = ((cohort 0 2 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 0 2 true = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back02_ok (b v x y z w : ℕ) :
    FastRows.back02 b v x y z w = fastList b v x y z w (cohort 0 2 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back02 = form_back02 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back02 cnt b v x y z w
def form_back10 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (0 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (0 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_back10 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back10 g b v x y z w = ((cohort 1 0 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 1 0 true = ([⟨0,0,2,16,0⟩,⟨2,3,4,0,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,0,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back10_ok (b v x y z w : ℕ) :
    FastRows.back10 b v x y z w = fastList b v x y z w (cohort 1 0 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back10 = form_back10 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back10 cnt b v x y z w
def form_back12 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_back12 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back12 g b v x y z w = ((cohort 1 2 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 1 2 true = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back12_ok (b v x y z w : ℕ) :
    FastRows.back12 b v x y z w = fastList b v x y z w (cohort 1 2 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back12 = form_back12 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back12 cnt b v x y z w
def form_back20 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (0 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (0 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_back20 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back20 g b v x y z w = ((cohort 2 0 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 2 0 true = ([⟨0,0,2,16,0⟩,⟨2,3,4,0,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,0,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back20_ok (b v x y z w : ℕ) :
    FastRows.back20 b v x y z w = fastList b v x y z w (cohort 2 0 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back20 = form_back20 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back20 cnt b v x y z w
def form_back22 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_back22 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back22 g b v x y z w = ((cohort 2 2 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 2 2 true = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back22_ok (b v x y z w : ℕ) :
    FastRows.back22 b v x y z w = fastList b v x y z w (cohort 2 2 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back22 = form_back22 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back22 cnt b v x y z w
def form_back30 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (0 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))

theorem model_back30 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back30 g b v x y z w = ((cohort 3 0 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 3 0 true = ([⟨0,0,3,16,0⟩,⟨3,4,4,0,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back30_ok (b v x y z w : ℕ) :
    FastRows.back30 b v x y z w = fastList b v x y z w (cohort 3 0 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back30 = form_back30 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back30 cnt b v x y z w
def form_back32 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))

theorem model_back32 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_back32 g b v x y z w = ((cohort 3 2 true).map (abstractRow g b v x y z w)).sum := by
  rw [show cohort 3 2 true = ([⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem back32_ok (b v x y z w : ℕ) :
    FastRows.back32 b v x y z w = fastList b v x y z w (cohort 3 2 true) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.back32 = form_back32 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_back32 cnt b v x y z w
theorem back40_ok (b v x y z w : ℕ) :
    FastRows.back40 b v x y z w = fastList b v x y z w (cohort 4 0 true) := by rfl
theorem back42_ok (b v x y z w : ℕ) :
    FastRows.back42 b v x y z w = fastList b v x y z w (cohort 4 2 true) := by rfl
theorem back_ok (start m : ℕ) (hs : start ≤ 4) (hm : m=0 ∨ m=2) :
    FastRows.back start m = (fun b v x y z w => fastList b v x y z w (cohort start m true)) := by
  have h : start = 0 ∨ start = 1 ∨ start = 2 ∨ start = 3 ∨ start = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rcases hm with rfl|rfl
  · rw [FastRows.back]
    funext b v x y z w
    exact back00_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back02_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back10_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back12_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back20_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back22_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back30_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back32_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back40_ok b v x y z w
  · rw [FastRows.back]
    funext b v x y z w
    exact back42_ok b v x y z w
end Short2755.Primary.RootGame.Alias29.Paths
