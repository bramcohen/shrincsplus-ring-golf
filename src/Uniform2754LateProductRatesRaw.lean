import Uniform2754LateProductRunRaw

namespace Uniform2754.LateProduct

structure Fraction where
  top : Nat
  bot : Nat

def Fraction.times (p q : Fraction) : Fraction :=
  ⟨p.top*q.top,p.bot*q.bot⟩

def Fraction.up (p : Fraction) := ceilRatio (p.top*2^224) p.bot

def Fraction.line (p : Fraction) (a b : Nat) : Digits.Linear :=
  ⟨p.up,(p.times ⟨a,2048⟩).up,(p.times ⟨b,2048⟩).up⟩

structure Factors where
  x : Fraction
  y : Fraction
  z : Fraction
  py : Fraction
  pz : Fraction

def ordinaryFactors (a d : Params) : Factors :=
  ⟨⟨d.Y,a.X⟩,⟨d.Z,a.Y⟩,⟨2^22,a.Z⟩,⟨d.R,a.Q⟩,⟨2^22,a.R⟩⟩

def finalFactors (a : Params) : Factors :=
  ⟨⟨1,1⟩,⟨a.X,a.Y⟩,⟨a.X,a.Z⟩,⟨1,1⟩,⟨1,1⟩⟩

def freshRate (u b : Nat) : Fraction :=
  ⟨if b=0 then 0 else if b ≤ 2 then u else
    if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1,
   if b ≤ 2 then 4096*(u-1) else if b=3 then 8192*(u-1) else
    if b=4 then 131072*(u-1) else 4096⟩

def factorsToRates (f : Factors) (u b : Nat) : Rates :=
  let s := (freshRate u b).up
  ⟨⟨⟨2^224,s,s⟩,f.x.line 0 0,f.y.line 0 1,f.z.line 1 1⟩,
   (f.y.times f.py).line 4 4,(f.z.times f.pz).line 4 1⟩

instance (p : Digits.Linear) : Decidable p.fits := by unfold Digits.Linear.fits; infer_instance
instance (p : Digits.Options) : Decidable p.fits := by unfold Digits.Options.fits; infer_instance

end Uniform2754.LateProduct
