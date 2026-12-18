import Alias29MarkRows
import Alias29FastValue
import Alias29Marked
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
def form_markC_1 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (8 * v^0) else 0) + (
  0)

theorem model_markC_1 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markC_1 g b v x y z w = ((masked 1 (aligned 0)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (aligned 0) = ([⟨0,0,0,8,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markC_1_ok (b v x y z w : ℕ) :
    FastRows.markC_1 b v x y z w = fastList b v x y z w (masked 1 (aligned 0)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markC_1 = form_markC_1 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markC_1 cnt b v x y z w

def form_markC_2 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then fn b x n n n * (4 * v^0) else 0) + (
  0))

theorem model_markC_2 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markC_2 g b v x y z w = ((masked 2 (aligned 0)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (aligned 0) = ([⟨0,0,0,8,0⟩,⟨0,1,1,4,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markC_2_ok (b v x y z w : ℕ) :
    FastRows.markC_2 b v x y z w = fastList b v x y z w (masked 2 (aligned 0)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markC_2 = form_markC_2 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markC_2 cnt b v x y z w

def form_markC_3 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then fn b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then fn b x y n n * (2 * v^0) else 0) + (
  0)))

theorem model_markC_3 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markC_3 g b v x y z w = ((masked 3 (aligned 0)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (aligned 0) = ([⟨0,0,0,8,0⟩,⟨0,1,1,4,0⟩,⟨0,2,2,2,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markC_3_ok (b v x y z w : ℕ) :
    FastRows.markC_3 b v x y z w = fastList b v x y z w (masked 3 (aligned 0)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markC_3 = form_markC_3 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markC_3 cnt b v x y z w

def form_markC_4 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then fn b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then fn b x y n n * (2 * v^0) else 0) + (
  (if n ≤ w then fn b x y z n * (1 * v^0) else 0) + (
  fn b x y z w * (1 * v^1) + (
  0)))))

theorem model_markC_4 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markC_4 g b v x y z w = ((masked 4 (aligned 0)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (aligned 0) = ([⟨0,0,0,8,0⟩,⟨0,1,1,4,0⟩,⟨0,2,2,2,0⟩,⟨0,3,3,1,0⟩,⟨0,4,4,1,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markC_4_ok (b v x y z w : ℕ) :
    FastRows.markC_4 b v x y z w = fastList b v x y z w (masked 4 (aligned 0)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markC_4 = form_markC_4 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markC_4 cnt b v x y z w

theorem markC_ok (d : ℕ)  (hd : d ∈ Set.Icc 1 4) (b v x y z w : ℕ) :
    FastRows.markC d b v x y z w = fastList b v x y z w (masked d (aligned 0)) := by
  rcases hd with ⟨l,h⟩
  interval_cases d
  · exact markC_1_ok ..
  · exact markC_2_ok ..
  · exact markC_3_ok ..
  · exact markC_4_ok ..
def form_markA_01 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (16 * v^0) else 0) + (
  fn b x n n n * (32 * v^0) + (
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))))

theorem model_markA_01 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_01 g b v x y z w = ((masked 1 (cohort 0 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (cohort 0 2 false) = ([⟨0,0,0,16,0⟩,⟨0,1,4,32,0⟩,⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_01_ok (b v x y z w : ℕ) :
    FastRows.markA_01 b v x y z w = fastList b v x y z w (masked 1 (cohort 0 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_01 = form_markA_01 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_01 cnt b v x y z w

def form_markA_02 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (16 * v^0) else 0) + (
  fn b x n n n * (32 * v^0) + (
  (if n ≤ y then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  0)))))

theorem model_markA_02 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_02 g b v x y z w = ((masked 2 (cohort 0 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (cohort 0 2 false) = ([⟨0,0,0,16,0⟩,⟨0,1,4,32,0⟩,⟨1,1,1,8,0⟩,⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_02_ok (b v x y z w : ℕ) :
    FastRows.markA_02 b v x y z w = fastList b v x y z w (masked 2 (cohort 0 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_02 = form_markA_02 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_02 cnt b v x y z w

def form_markA_03 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ x then fn b n n n n * (16 * v^0) else 0) + (
  fn b x n n n * (32 * v^0) + (
  (if n ≤ y then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then fn b n y n n * (4 * v^0) else 0) + (
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  0)))))))

theorem model_markA_03 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_03 g b v x y z w = ((masked 3 (cohort 0 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (cohort 0 2 false) = ([⟨0,0,0,16,0⟩,⟨0,1,4,32,0⟩,⟨1,1,1,8,0⟩,⟨1,2,2,4,0⟩,⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_03_ok (b v x y z w : ℕ) :
    FastRows.markA_03 b v x y z w = fastList b v x y z w (masked 3 (cohort 0 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_03 = form_markA_03 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_03 cnt b v x y z w

def form_markA_04 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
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

theorem model_markA_04 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_04 g b v x y z w = ((masked 4 (cohort 0 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (cohort 0 2 false) = ([⟨0,0,0,16,0⟩,⟨0,1,4,32,0⟩,⟨1,1,1,8,0⟩,⟨1,2,2,4,0⟩,⟨1,3,3,2,0⟩,⟨1,4,4,2,1⟩,⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_04_ok (b v x y z w : ℕ) :
    FastRows.markA_04 b v x y z w = fastList b v x y z w (masked 4 (cohort 0 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_04 = form_markA_04 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_04 cnt b v x y z w

def form_markA_11 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))

theorem model_markA_11 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_11 g b v x y z w = ((masked 1 (cohort 1 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (cohort 1 2 false) = ([⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_11_ok (b v x y z w : ℕ) :
    FastRows.markA_11 b v x y z w = fastList b v x y z w (masked 1 (cohort 1 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_11 = form_markA_11 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_11 cnt b v x y z w

def form_markA_12 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  0))

theorem model_markA_12 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_12 g b v x y z w = ((masked 2 (cohort 1 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (cohort 1 2 false) = ([⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_12_ok (b v x y z w : ℕ) :
    FastRows.markA_12 b v x y z w = fastList b v x y z w (masked 2 (cohort 1 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_12 = form_markA_12 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_12 cnt b v x y z w

def form_markA_13 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  0)))

theorem model_markA_13 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_13 g b v x y z w = ((masked 3 (cohort 1 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (cohort 1 2 false) = ([⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_13_ok (b v x y z w : ℕ) :
    FastRows.markA_13 b v x y z w = fastList b v x y z w (masked 3 (cohort 1 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_13 = form_markA_13 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_13 cnt b v x y z w

def form_markA_14 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ y then fn b n n n n * (16 * v^0) else 0) + (
  fn b n y n n * (32 * v^0) + (
  (if n ≤ z then fn b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then fn b n n z n * (4 * v^0) else 0) + (
  fn b n n z w * (4 * v^1) + (
  0)))))

theorem model_markA_14 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markA_14 g b v x y z w = ((masked 4 (cohort 1 2 false)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (cohort 1 2 false) = ([⟨0,0,1,16,0⟩,⟨1,2,4,32,0⟩,⟨2,2,2,8,0⟩,⟨2,3,3,4,0⟩,⟨2,4,4,4,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markA_14_ok (b v x y z w : ℕ) :
    FastRows.markA_14 b v x y z w = fastList b v x y z w (masked 4 (cohort 1 2 false)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markA_14 = form_markA_14 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markA_14 cnt b v x y z w

theorem markA_21_ok (b v x y z w : ℕ) :
    FastRows.markA_21 b v x y z w = fastList b v x y z w (masked 1 (cohort 2 2 false)) := by rfl

theorem markA_22_ok (b v x y z w : ℕ) :
    FastRows.markA_22 b v x y z w = fastList b v x y z w (masked 2 (cohort 2 2 false)) := by rfl

theorem markA_23_ok (b v x y z w : ℕ) :
    FastRows.markA_23 b v x y z w = fastList b v x y z w (masked 3 (cohort 2 2 false)) := by rfl

theorem markA_24_ok (b v x y z w : ℕ) :
    FastRows.markA_24 b v x y z w = fastList b v x y z w (masked 4 (cohort 2 2 false)) := by rfl

theorem markA_31_ok (b v x y z w : ℕ) :
    FastRows.markA_31 b v x y z w = fastList b v x y z w (masked 1 (cohort 3 2 false)) := by rfl

theorem markA_32_ok (b v x y z w : ℕ) :
    FastRows.markA_32 b v x y z w = fastList b v x y z w (masked 2 (cohort 3 2 false)) := by rfl

theorem markA_33_ok (b v x y z w : ℕ) :
    FastRows.markA_33 b v x y z w = fastList b v x y z w (masked 3 (cohort 3 2 false)) := by rfl

theorem markA_34_ok (b v x y z w : ℕ) :
    FastRows.markA_34 b v x y z w = fastList b v x y z w (masked 4 (cohort 3 2 false)) := by rfl

theorem markA_41_ok (b v x y z w : ℕ) :
    FastRows.markA_41 b v x y z w = fastList b v x y z w (masked 1 (cohort 4 2 false)) := by rfl

theorem markA_42_ok (b v x y z w : ℕ) :
    FastRows.markA_42 b v x y z w = fastList b v x y z w (masked 2 (cohort 4 2 false)) := by rfl

theorem markA_43_ok (b v x y z w : ℕ) :
    FastRows.markA_43 b v x y z w = fastList b v x y z w (masked 3 (cohort 4 2 false)) := by rfl

theorem markA_44_ok (b v x y z w : ℕ) :
    FastRows.markA_44 b v x y z w = fastList b v x y z w (masked 4 (cohort 4 2 false)) := by rfl

theorem markA_ok (s d : ℕ) (hs : s ≤ 4) (hd : d ∈ Set.Icc 1 4) (b v x y z w : ℕ) :
    FastRows.markA s d b v x y z w = fastList b v x y z w (masked d (cohort s 2 false)) := by
  rcases hd with ⟨l,h⟩
  interval_cases s <;> interval_cases d
  · exact markA_01_ok ..
  · exact markA_02_ok ..
  · exact markA_03_ok ..
  · exact markA_04_ok ..
  · exact markA_11_ok ..
  · exact markA_12_ok ..
  · exact markA_13_ok ..
  · exact markA_14_ok ..
  · exact markA_21_ok ..
  · exact markA_22_ok ..
  · exact markA_23_ok ..
  · exact markA_24_ok ..
  · exact markA_31_ok ..
  · exact markA_32_ok ..
  · exact markA_33_ok ..
  · exact markA_34_ok ..
  · exact markA_41_ok ..
  · exact markA_42_ok ..
  · exact markA_43_ok ..
  · exact markA_44_ok ..
def form_markB_01 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_01 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_01 g b v x y z w = ((masked 1 (cohort 0 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (cohort 0 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_01_ok (b v x y z w : ℕ) :
    FastRows.markB_01 b v x y z w = fastList b v x y z w (masked 1 (cohort 0 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_01 = form_markB_01 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_01 cnt b v x y z w

def form_markB_02 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_02 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_02 g b v x y z w = ((masked 2 (cohort 0 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (cohort 0 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_02_ok (b v x y z w : ℕ) :
    FastRows.markB_02 b v x y z w = fastList b v x y z w (masked 2 (cohort 0 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_02 = form_markB_02 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_02 cnt b v x y z w

def form_markB_03 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))

theorem model_markB_03 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_03 g b v x y z w = ((masked 3 (cohort 0 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (cohort 0 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_03_ok (b v x y z w : ℕ) :
    FastRows.markB_03 b v x y z w = fastList b v x y z w (masked 3 (cohort 0 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_03 = form_markB_03 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_03 cnt b v x y z w

def form_markB_04 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_04 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_04 g b v x y z w = ((masked 4 (cohort 0 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (cohort 0 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_04_ok (b v x y z w : ℕ) :
    FastRows.markB_04 b v x y z w = fastList b v x y z w (masked 4 (cohort 0 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_04 = form_markB_04 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_04 cnt b v x y z w

def form_markB_11 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_11 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_11 g b v x y z w = ((masked 1 (cohort 1 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (cohort 1 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_11_ok (b v x y z w : ℕ) :
    FastRows.markB_11 b v x y z w = fastList b v x y z w (masked 1 (cohort 1 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_11 = form_markB_11 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_11 cnt b v x y z w

def form_markB_12 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_12 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_12 g b v x y z w = ((masked 2 (cohort 1 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (cohort 1 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_12_ok (b v x y z w : ℕ) :
    FastRows.markB_12 b v x y z w = fastList b v x y z w (masked 2 (cohort 1 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_12 = form_markB_12 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_12 cnt b v x y z w

def form_markB_13 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))

theorem model_markB_13 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_13 g b v x y z w = ((masked 3 (cohort 1 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (cohort 1 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_13_ok (b v x y z w : ℕ) :
    FastRows.markB_13 b v x y z w = fastList b v x y z w (masked 3 (cohort 1 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_13 = form_markB_13 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_13 cnt b v x y z w

def form_markB_14 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_14 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_14 g b v x y z w = ((masked 4 (cohort 1 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (cohort 1 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_14_ok (b v x y z w : ℕ) :
    FastRows.markB_14 b v x y z w = fastList b v x y z w (masked 4 (cohort 1 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_14 = form_markB_14 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_14 cnt b v x y z w

def form_markB_21 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_21 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_21 g b v x y z w = ((masked 1 (cohort 2 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (cohort 2 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_21_ok (b v x y z w : ℕ) :
    FastRows.markB_21 b v x y z w = fastList b v x y z w (masked 1 (cohort 2 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_21 = form_markB_21 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_21 cnt b v x y z w

def form_markB_22 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_22 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_22 g b v x y z w = ((masked 2 (cohort 2 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (cohort 2 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_22_ok (b v x y z w : ℕ) :
    FastRows.markB_22 b v x y z w = fastList b v x y z w (masked 2 (cohort 2 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_22 = form_markB_22 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_22 cnt b v x y z w

def form_markB_23 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))

theorem model_markB_23 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_23 g b v x y z w = ((masked 3 (cohort 2 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (cohort 2 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_23_ok (b v x y z w : ℕ) :
    FastRows.markB_23 b v x y z w = fastList b v x y z w (masked 3 (cohort 2 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_23 = form_markB_23 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_23 cnt b v x y z w

def form_markB_24 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ z then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n z n * (32 * v^0) + (
  (if n ≤ w then fn b n n n n * (8 * v^0) else 0) + (
  fn b n n n w * (8 * v^1) + (
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))))))

theorem model_markB_24 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_24 g b v x y z w = ((masked 4 (cohort 2 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (cohort 2 2 true) = ([⟨0,0,2,16,0⟩,⟨2,3,4,32,0⟩,⟨3,3,3,8,0⟩,⟨3,4,4,8,1⟩,⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_24_ok (b v x y z w : ℕ) :
    FastRows.markB_24 b v x y z w = fastList b v x y z w (masked 4 (cohort 2 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_24 = form_markB_24 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_24 cnt b v x y z w

def form_markB_31 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))

theorem model_markB_31 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_31 g b v x y z w = ((masked 1 (cohort 3 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 1 (cohort 3 2 true) = ([⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_31_ok (b v x y z w : ℕ) :
    FastRows.markB_31 b v x y z w = fastList b v x y z w (masked 1 (cohort 3 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_31 = form_markB_31 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_31 cnt b v x y z w

def form_markB_32 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))

theorem model_markB_32 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_32 g b v x y z w = ((masked 2 (cohort 3 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 2 (cohort 3 2 true) = ([⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_32_ok (b v x y z w : ℕ) :
    FastRows.markB_32 b v x y z w = fastList b v x y z w (masked 2 (cohort 3 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_32 = form_markB_32 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_32 cnt b v x y z w

def form_markB_33 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))

theorem model_markB_33 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_33 g b v x y z w = ((masked 3 (cohort 3 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 3 (cohort 3 2 true) = ([⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_33_ok (b v x y z w : ℕ) :
    FastRows.markB_33 b v x y z w = fastList b v x y z w (masked 3 (cohort 3 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_33 = form_markB_33 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_33 cnt b v x y z w

def form_markB_34 (fn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :=
  let n := cap b+1
  (if n ≤ w then fn b n n n n * (16 * v^0) else 0) + (
  fn b n n n w * (32 * v^0) + (
  fn b n n n n * (16 * v^1) + (
  0)))

theorem model_markB_34 (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (b v x y z w : ℕ) :
    form_markB_34 g b v x y z w = ((masked 4 (cohort 3 2 true)).map (abstractRow g b v x y z w)).sum := by
  rw [show masked 4 (cohort 3 2 true) = ([⟨0,0,3,16,0⟩,⟨3,4,4,32,0⟩,⟨4,4,4,16,1⟩]:List Atom) by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rfl
theorem markB_34_ok (b v x y z w : ℕ) :
    FastRows.markB_34 b v x y z w = fastList b v x y z w (masked 4 (cohort 3 2 true)) := by
  have t : specialized b v x y z w = abstractRow cnt b v x y z w := rfl
  have u : FastRows.markB_34 = form_markB_34 FastRows.cnt := rfl
  rw [u,cntFast,← specializedList_eq,specializedList,t]
  exact model_markB_34 cnt b v x y z w

theorem markB_41_ok (b v x y z w : ℕ) :
    FastRows.markB_41 b v x y z w = fastList b v x y z w (masked 1 (cohort 4 2 true)) := by rfl

theorem markB_42_ok (b v x y z w : ℕ) :
    FastRows.markB_42 b v x y z w = fastList b v x y z w (masked 2 (cohort 4 2 true)) := by rfl

theorem markB_43_ok (b v x y z w : ℕ) :
    FastRows.markB_43 b v x y z w = fastList b v x y z w (masked 3 (cohort 4 2 true)) := by rfl

theorem markB_44_ok (b v x y z w : ℕ) :
    FastRows.markB_44 b v x y z w = fastList b v x y z w (masked 4 (cohort 4 2 true)) := by rfl

theorem markB_ok (s d : ℕ) (hs : s ≤ 4) (hd : d ∈ Set.Icc 1 4) (b v x y z w : ℕ) :
    FastRows.markB s d b v x y z w = fastList b v x y z w (masked d (cohort s 2 true)) := by
  rcases hd with ⟨l,h⟩
  interval_cases s <;> interval_cases d
  · exact markB_01_ok ..
  · exact markB_02_ok ..
  · exact markB_03_ok ..
  · exact markB_04_ok ..
  · exact markB_11_ok ..
  · exact markB_12_ok ..
  · exact markB_13_ok ..
  · exact markB_14_ok ..
  · exact markB_21_ok ..
  · exact markB_22_ok ..
  · exact markB_23_ok ..
  · exact markB_24_ok ..
  · exact markB_31_ok ..
  · exact markB_32_ok ..
  · exact markB_33_ok ..
  · exact markB_34_ok ..
  · exact markB_41_ok ..
  · exact markB_42_ok ..
  · exact markB_43_ok ..
  · exact markB_44_ok ..
end Short2755.Primary.RootGame.Alias29.Paths
