import Uniform2752InteriorBandExclusion

/-! JointExitInterval2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option autoImplicit false
set_option maxHeartbeats 1800000
theorem intervalFrame (d : Nat) (X Z z : Int)
    (lo : -512 ≤ z) (hi : z ≤ 512+size d) (short : size d ≤ 512)
    (e : same (1024+z) (Z-size d*X)) :
    ∃ (left : Bool) (origin x : Int), -1 ≤ x ∧ x ≤ 0 ∧
      same x (orient left origin X 0) ∧ alt 0 512 (orient left origin Z d) := by
  unfold same at e
  have unit : size 0 = 1 := rfl
  by_cases neg : z < 0
  · refine ⟨true,X-1,-1,by decide,by decide,?_, -z,by omega,by omega,?_⟩ <;>
      simp only [same,orient,unit,Int.one_mul,if_true,Int.mul_sub,Int.mul_one] <;> omega
  by_cases mid : z ≤ 512
  · refine ⟨false,X,0,by decide,by decide,?_,z,by omega,mid,?_⟩ <;>
      simp only [same,orient,unit,Int.one_mul,Bool.false_eq_true,if_false] <;> omega
  · refine ⟨false,X+1,-1,by decide,by decide,?_,z-size d,by omega,by omega,?_⟩ <;>
      simp only [same,orient,unit,Int.one_mul,Bool.false_eq_true,if_false,Int.mul_add,Int.mul_one] <;> omega
#print axioms intervalFrame

variable {Λ : Type}

private theorem prefixPos (tape : Tape Λ) (l : Λ) (a s : ℕ) (le : a ≤ s) :
    reaches (tape.pos l a).val (s-a) (tape.pos l s).val := by
  have e := tapeReach (tape.pos l) (tape.dir l) (tape.follows l) a (s-a)
  rwa [Nat.add_sub_of_le le] at e

private theorem exitPos (tape : Tape Λ) (target : Tape Unit) (a t : ℕ) (l : Λ)
    (le : a ≤ t+1) (start : tape.pos l t = target.pos () t) :
    ∃ p : ℤ, -1 ≤ p ∧ p ≤ size (t+1-a) ∧
      same (size (t+1-a)*(target.pos () a).val+p) (tape.pos l (t+1)).val := by
  obtain ⟨p,pl,ph,e⟩ := prefixPos target () a (t+1) le
  obtain ⟨x,xl,xh,hx⟩ := tapeReach (tape.pos l) (tape.dir l) (tape.follows l) t 1
  obtain ⟨y,yl,yh,hy⟩ := tapeReach (target.pos ()) (target.dir ()) (target.follows ()) t 1
  rw [start] at hx
  have two : size 1 = 2 := rfl
  refine ⟨p+x-y,by omega,by omega,?_⟩
  unfold same at e hx hy ⊢
  omega

theorem ordinaryInterval (tape : Tape Λ) (target : Tape Unit) (s : ℕ) (Z : Fin 2049)
    (a : ℕ) (origin : a = s-9) (v : ℤ) (lo : 0 ≤ v) (hi : v ≤ 512)
    (e : same (size (s-a)*(target.pos () a).val+(1024+v)) Z.val) :
    Ordinary tape (target.pos ()) s Z := by
  have width : size (s-a) ≤ 512 := size_mono (show s-a ≤ 9 by omega)
  constructor
  · intro hit
    obtain ⟨w,wl,wh,hw⟩ := prefixPos target () a s (by omega)
    rw [hit] at hw
    unfold same at hw e
    omega
  intro l t ht lag start _
  by_cases ha : a ≤ t+1
  · obtain ⟨p,pl,ph,hp⟩ := exitPos tape target a t l ha start
    let d := s-(t+1)
    have short : size d ≤ 512 := size_mono (show d ≤ 9 by unfold d; omega)
    have prod : size d * size (t+1-a) = size (s-a) := by
      rw [← size_add,show d+(t+1-a) = s-a by unfold d; omega]
    have pos := size_pos d
    have lbound := mul_le_mul_of_nonneg_left pl (show 0 ≤ size d by omega)
    have ubound := mul_le_mul_of_nonneg_left ph (show 0 ≤ size d by omega)
    rw [prod] at ubound
    rw [mul_neg_one] at lbound
    refine intervalFrame d (tape.pos l (t+1)).val Z.val (v-size d*p) (by omega) (by omega) short ?_
    have ex := (Int.ModEq.refl (n := 2049) (size d)).mul
      (show Int.ModEq 2049 (size (t+1-a)*(target.pos () a).val+p) (tape.pos l (t+1)).val from hp)
    rw [mul_add,← mul_assoc,prod] at ex
    change same (size (s-a)*(target.pos () a).val+size d*p) (size d*(tape.pos l (t+1)).val) at ex
    unfold same at ex e ⊢
    omega
  · omega

#print axioms ordinaryInterval
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
