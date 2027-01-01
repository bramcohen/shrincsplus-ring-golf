import Uniform2754RimArithmeticFusionChain
import Uniform2754RimArithmeticScaleAdaptivePrune

/-! Shrink2752.md, Trim blocks from original jobs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false
set_option maxHeartbeats 1800000

def pass (n w A : Nat) (T : Moments) (z : Job) (s : Nat) :=
  let P := shelf n w T
  allowed n w A P z && Adaptive.quiet s (columns A P z)

def single (n w A : Nat) (T : Moments) (z : Job) (s : Nat) : Values :=
  Adaptive.prune s n w (compressed w z.1) (columns A (shelf n w T) z)

variable {n w A : Nat} {T : Moments} {D : Need} {z y : Job} {s t : Nat}

theorem single_eq (h : pass n w A T z s = true) (c f : Nat) :
    single n w A T z s c f = value n w A (shelf n w T) c f z := by
  simp only [pass, Bool.and_eq_true] at h
  rw [single, Adaptive.prune_eq _ _ _ _ h.2, compressed_eq, value]

theorem pair (a : pass n w A T z s = true) (b : pass n w A T y t = true) :
    Chain n w A T D [z,y]
      (fun c h => single n w A T z s c h + single n w A T y t c h) := by
  constructor
  · simp only [pass, Bool.and_eq_true] at a b
    simp only [List.all_cons, a.1, b.1, List.all_nil, Bool.and_self]
  · intro c h _ _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      single_eq a, single_eq b]

theorem append {R S : Adaptive.Support} {x y : Values}
    (a : Chain n w A T D R x) (b : Chain n w A T D S y) :
    Chain n w A T D (R ++ S) (fun c h => x c h + y c h) :=
  a.join b fun _ _ _ _ => rfl

theorem agree {R : Adaptive.Support} {x y : Values}
    (a : Chain n w A T D R x) (b : Chain n w A T D R y)
    (c h : Nat) (hc : c+h ≤ n) (hd : D c h) : x c h = y c h :=
  (a.result c h hc hd).symm.trans (b.result c h hc hd)

def passZip (n w A : Nat) (T : Moments) : List Job → List Nat → Bool
  | [], [] => true
  | z :: zs, s :: ss => pass n w A T z s && passZip n w A T zs ss
  | _, _ => false

def answerZip (n w A : Nat) (T : Moments) : List Job → List Nat → Values
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | z :: zs, s :: ss, c, h => single n w A T z s c h + answerZip n w A T zs ss c h

theorem chainZip :
    ∀ {zs : List Job} {ss : List Nat}, passZip n w A T zs ss = true →
      Chain n w A T D zs (answerZip n w A T zs ss)
  | [], [], _ => ⟨rfl, fun _ _ _ _ => rfl⟩
  | _ :: _, [], h => by simp [passZip] at h
  | [], _ :: _, h => by simp [passZip] at h
  | z :: zs, s :: ss, h => by
      simp only [passZip, Bool.and_eq_true] at h
      have ih : Chain n w A T D zs (answerZip n w A T zs ss) := chainZip h.2
      constructor
      · simp only [pass, Bool.and_eq_true] at h
        simp only [List.all_cons, h.1.1, ih.safe, Bool.and_self]
      · intro c f hc hd
        simp only [List.map_cons, List.sum_cons, answerZip, single_eq h.1, ih.result c f hc hd]

theorem passZip_append :
    ∀ {z1 z2 : List Job} {s1 s2 : List Nat},
      passZip n w A T z1 s1 = true → passZip n w A T z2 s2 = true →
      passZip n w A T (z1 ++ z2) (s1 ++ s2) = true
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, [], _, h1, _ => by simp [passZip] at h1
  | [], _, _ :: _, _, h1, _ => by simp [passZip] at h1
  | z :: zs, z2, s :: ss, s2, h1, h2 => by
      simp only [passZip, Bool.and_eq_true] at h1
      simp only [List.cons_append, passZip, Bool.and_eq_true]
      exact ⟨h1.1, passZip_append h1.2 h2⟩

theorem passZip_take_drop (zs : List Job) (ss : List Nat) (k : Nat)
    (h1 : passZip n w A T (zs.take k) (ss.take k) = true)
    (h2 : passZip n w A T (zs.drop k) (ss.drop k) = true) :
    passZip n w A T zs ss = true := by
  have h := passZip_append h1 h2
  rwa [List.take_append_drop, List.take_append_drop] at h

theorem passZip_drop_split (zs : List Job) (ss : List Nat) (lo k : Nat)
    (h1 : passZip n w A T ((zs.drop lo).take k) ((ss.drop lo).take k) = true)
    (h2 : passZip n w A T (zs.drop (lo + k)) (ss.drop (lo + k)) = true) :
    passZip n w A T (zs.drop lo) (ss.drop lo) = true := by
  have h2' : passZip n w A T ((zs.drop lo).drop k) ((ss.drop lo).drop k) = true := by
    simpa [List.drop_drop] using h2
  exact passZip_take_drop (zs.drop lo) (ss.drop lo) k h1 h2'

#print axioms single_eq
#print axioms pair
#print axioms append
#print axioms agree
#print axioms chainZip
#print axioms passZip_drop_split
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
