import Targets
namespace Short2755.Primary
open Windows
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def momentsOK (data : Second.Data) (w : Row) : Prop :=
  letI := data
  Second.NW = w.cap ∧ 32 * Second.m2C = w.second ∧
  Second.m2X 1 Second.xM ≤ Second.m2C ∧
  Second.m2X 2 Second.xM ≤ 5*Second.m2C ∧
  Alt131.c + acc*(Second.mt 2 + Second.last 2 + Second.fire/acc) ≤ 3*Alt131.c

theorem moments131 (w : Row) (hw : w ∈ tightTable) : ∃ data, momentsOK data w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Second.dataG,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataH,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataI,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataJ,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataK,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataL,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataM,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataN,by unfold momentsOK; decide +kernel⟩
  · exact ⟨Second.dataO,by unfold momentsOK; decide +kernel⟩

def s : ℚ := 1/2^91
def half131 := Alt131.c*(hb/2+1/2^40)+1/2^24*(3/2*Alt131.c)
def hazard131 (m : Mode) (w : Row) := Alt131.c+cost (target m w) m/2^127-floorQ
def y131 (m : Mode) (w : Row) :=
  (w.lo : ℚ)*hazard131 m w*(1+2*hazard131 m w)
def tape131 (m : Mode) (w : Row) := floorQ+(1-l6 (y131 m w))/w.lo
def early131 (w : Row) := w.theta*(s+w.hi*s^2)+(w.second/w.theta+1/2^367)/w.lo
def bill131 (m : Mode) (w : Row) := biasFactor *
    (tier*(tape131 m w+early131 w)+half131+Windows.residual/w.lo)+floorQ/w.lo
def allowance : ℚ := 1+1/2^106
def limit : Mode → ℚ | .equal => 999926/10^6 | .mixed => 999353/10^6 | .single => 999818/10^6
def OK (m : Mode) (w : Row) : Prop :=
  0 < w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ 2^127 ∧ 0 ≤ hazard131 m w ∧ hazard131 m w ≤ 1/2 ∧
  y131 m w ≤ 1 ∧ 0 < w.theta ∧ (w.hi*s)*(1/2^w.k) -
  ((w.cap+1 : Nat) : ℚ)*((1/2^w.k)/(1+1/2^w.k)) ≤ -255 ∧
  3*Alt131.c ≤ 5*tape131 m w ∧ allowance*bill131 m w ≤ limit m/2^127

theorem checked (m : Mode) (w : Row) (hw : w ∈ tightTable) : OK m w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases m <;> unfold OK <;> decide +kernel
#print axioms checked
#print axioms moments131
end Short2755.Primary
