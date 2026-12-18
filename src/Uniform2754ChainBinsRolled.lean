import Uniform2754ChainBinsDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 50000
def straight0 (b x y z w : ℕ) :=
  let h := Paths.cap b+1
  [
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.dark)) 40,
    (if h ≤ x then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 0)) 40,
    (if h ≤ h then Paths.cnt b x h h h else 0) * factors .free (.plain (.send 0)) 40,
    (if h ≤ y then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 0 1)) 40,
    (if h ≤ z then Paths.cnt b h y h h else 0) * factors .free (.plain (.joins 0 2)) 40,
    (if h ≤ w then Paths.cnt b h y z h else 0) * factors .free (.plain (.joins 0 3)) 40,
    (if h ≤ h then Paths.cnt b h y z w else 0) * factors .free (.plain (.joins 0 4)) 40,
    (if h ≤ y then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 1)) 40,
    (if h ≤ h then Paths.cnt b h y h h else 0) * factors .free (.plain (.send 1)) 40,
    (if h ≤ z then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 1 2)) 40,
    (if h ≤ w then Paths.cnt b h h z h else 0) * factors .free (.plain (.joins 1 3)) 40,
    (if h ≤ h then Paths.cnt b h h z w else 0) * factors .free (.plain (.joins 1 4)) 40,
    (if h ≤ z then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 2)) 40,
    (if h ≤ h then Paths.cnt b h h z h else 0) * factors .free (.plain (.send 2)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 2 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.joins 2 4)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.send 3)) 40,
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 3 4)) 40
  ].sum

def straight1 (b x y z w : ℕ) :=
  let h := Paths.cap b+1
  [
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.dark)) 40,
    (if h ≤ y then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 1)) 40,
    (if h ≤ h then Paths.cnt b h y h h else 0) * factors .free (.plain (.send 1)) 40,
    (if h ≤ z then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 1 2)) 40,
    (if h ≤ w then Paths.cnt b h h z h else 0) * factors .free (.plain (.joins 1 3)) 40,
    (if h ≤ h then Paths.cnt b h h z w else 0) * factors .free (.plain (.joins 1 4)) 40,
    (if h ≤ z then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 2)) 40,
    (if h ≤ h then Paths.cnt b h h z h else 0) * factors .free (.plain (.send 2)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 2 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.joins 2 4)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.send 3)) 40,
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 3 4)) 40
  ].sum

def straight2 (b x y z w : ℕ) :=
  let h := Paths.cap b+1
  [
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.dark)) 40,
    (if h ≤ z then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 2)) 40,
    (if h ≤ h then Paths.cnt b h h z h else 0) * factors .free (.plain (.send 2)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 2 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.joins 2 4)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.send 3)) 40,
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 3 4)) 40
  ].sum

def straight3 (b x y z w : ℕ) :=
  let h := Paths.cap b+1
  [
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.dark)) 40,
    (if h ≤ w then Paths.cnt b h h h h else 0) * factors .free (.plain (.visit 3)) 40,
    (if h ≤ h then Paths.cnt b h h h w else 0) * factors .free (.plain (.send 3)) 40,
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.joins 3 4)) 40
  ].sum

def straight4 (b x y z w : ℕ) :=
  let h := Paths.cap b+1
  [
    (if h ≤ h then Paths.cnt b h h h h else 0) * factors .free (.plain (.dark)) 40
  ].sum

def straight5 (b x y z w : ℕ) :=
  let h := Paths.cap b+1
  [
    (if h ≤ x then Paths.cnt b h h h h else 0) * factors .center (.plain (.initial 0)) 8,
    (if h ≤ y then Paths.cnt b x h h h else 0) * factors .center (.plain (.initial 1)) 8,
    (if h ≤ z then Paths.cnt b x y h h else 0) * factors .center (.plain (.initial 2)) 8,
    (if h ≤ w then Paths.cnt b x y z h else 0) * factors .center (.plain (.initial 3)) 8,
    (if h ≤ h then Paths.cnt b x y z w else 0) * factors .center (.plain (.initial 4)) 8
  ].sum


def rolled (u b x y z w : ℕ) (c : Kind) :=
  if c = .center then straight5 b x y z w else
  match starts u b with
  | 0 => straight0 b x y z w
  | 1 => straight1 b x y z w
  | 2 => straight2 b x y z w
  | 3 => straight3 b x y z w
  | _ => straight4 b x y z w

theorem rolledEq (u b x y z w : ℕ) (c : Kind) (hc : c = .center ∨ c = .free) :
    rolled u b x y z w c = bundled u b (Paths.tuple4 x y z w) c := by
  rw [←directEq,rolled,direct,choices]
  rcases hc with rfl|rfl
  · rfl
  have h : starts u b ≤ 4 := by unfold starts; split_ifs <;> decide
  generalize starts u b = n at *
  interval_cases n <;> rfl

#print axioms rolledEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
