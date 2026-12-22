import Uniform2754LateProductRateRange
import Uniform2754LateProductRateFixedZ0
import Uniform2754LateProductRateFixedA0
import Uniform2754LateProductRateFixedB0
import Uniform2754LateProductRateFixedC0
import Uniform2754LateProductRateFixedC1
import Uniform2754LateProductRateFixedC2
import Uniform2754LateProductRateFixedC3
import Uniform2754LateProductRateFixedC4
import Uniform2754LateProductRateFixedC5
import Uniform2754LateProductRateFixedC6
import Uniform2754LateProductRateFixedD0
import Uniform2754LateProductRateFixedD1
import Uniform2754LateProductRateFixedD2
import Uniform2754LateProductRateFixedD3
import Uniform2754LateProductRateFixedD4
import Uniform2754LateProductRateFixedD5
import Uniform2754LateProductRateFixedD6
import Uniform2754LateProductRateFixedE0
import Uniform2754LateProductRateFixedE1

namespace Uniform2754.LateProduct.Fast

def rawZ : RawBank := fun d => match d with
  | 0 => slabZ0
  | _ => fun _ _ _ => (2^544,0)

def rawA : RawBank := fun d => match d with
  | 0 => slabA0
  | 1 => slabA1
  | 2 => slabA2
  | 3 => slabA3
  | 4 => slabA4
  | 5 => slabA5
  | 6 => slabA6
  | 7 => slabA7
  | 8 => slabA8
  | 9 => slabA9
  | 10 => slabA10
  | 11 => slabA11
  | 12 => slabA12
  | 13 => slabA13
  | 14 => slabA14
  | 15 => slabA15
  | 16 => slabA16
  | 17 => slabA17
  | 18 => slabA18
  | 19 => slabA19
  | 20 => slabA20
  | 21 => slabA21
  | 22 => slabA22
  | 23 => slabA23
  | 24 => slabA24
  | 25 => slabA25
  | 26 => slabA26
  | 27 => slabA27
  | 28 => slabA28
  | _ => fun _ _ _ => (2^544,0)

def rawB : RawBank := fun d => match d with
  | 0 => slabB0
  | 1 => slabB1
  | 2 => slabB2
  | 3 => slabB3
  | 4 => slabB4
  | 5 => slabB5
  | 6 => slabB6
  | 7 => slabB7
  | 8 => slabB8
  | 9 => slabB9
  | 10 => slabB10
  | 11 => slabB11
  | 12 => slabB12
  | 13 => slabB13
  | 14 => slabB14
  | 15 => slabB15
  | 16 => slabB16
  | 17 => slabB17
  | 18 => slabB18
  | 19 => slabB19
  | 20 => slabB20
  | 21 => slabB21
  | 22 => slabB22
  | 23 => slabB23
  | 24 => slabB24
  | 25 => slabB25
  | 26 => slabB26
  | 27 => slabB27
  | 28 => slabB28
  | _ => fun _ _ _ => (2^544,0)

def rawC : RawBank := fun d => match d with
  | 0 => slabC0
  | 1 => slabC1
  | 2 => slabC2
  | 3 => slabC3
  | 4 => slabC4
  | 5 => slabC5
  | 6 => slabC6
  | 7 => slabC7
  | 8 => slabC8
  | 9 => slabC9
  | 10 => slabC10
  | 11 => slabC11
  | 12 => slabC12
  | 13 => slabC13
  | 14 => slabC14
  | 15 => slabC15
  | 16 => slabC16
  | 17 => slabC17
  | 18 => slabC18
  | 19 => slabC19
  | 20 => slabC20
  | 21 => slabC21
  | 22 => slabC22
  | 23 => slabC23
  | 24 => slabC24
  | 25 => slabC25
  | 26 => slabC26
  | 27 => slabC27
  | 28 => slabC28
  | _ => fun _ _ _ => (2^544,0)

def rawD : RawBank := fun d => match d with
  | 0 => slabD0
  | 1 => slabD1
  | 2 => slabD2
  | 3 => slabD3
  | 4 => slabD4
  | 5 => slabD5
  | 6 => slabD6
  | 7 => slabD7
  | 8 => slabD8
  | 9 => slabD9
  | 10 => slabD10
  | 11 => slabD11
  | 12 => slabD12
  | 13 => slabD13
  | 14 => slabD14
  | 15 => slabD15
  | 16 => slabD16
  | 17 => slabD17
  | 18 => slabD18
  | 19 => slabD19
  | 20 => slabD20
  | 21 => slabD21
  | 22 => slabD22
  | 23 => slabD23
  | 24 => slabD24
  | 25 => slabD25
  | 26 => slabD26
  | 27 => slabD27
  | 28 => slabD28
  | _ => fun _ _ _ => (2^544,0)

def rawE : RawBank := fun d => match d with
  | 0 => slabE0
  | 1 => slabE1
  | 2 => slabE2
  | 3 => slabE3
  | 4 => slabE4
  | 5 => slabE5
  | 6 => slabE6
  | 7 => slabE7
  | 8 => slabE8
  | 9 => slabE9
  | 10 => slabE10
  | 11 => slabE11
  | 12 => slabE12
  | 13 => slabE13
  | 14 => slabE14
  | 15 => slabE15
  | 16 => slabE16
  | 17 => slabE17
  | 18 => slabE18
  | 19 => slabE19
  | 20 => slabE20
  | 21 => slabE21
  | 22 => slabE22
  | 23 => slabE23
  | 24 => slabE24
  | 25 => slabE25
  | 26 => slabE26
  | 27 => slabE27
  | 28 => slabE28
  | _ => fun _ _ _ => (2^544,0)

def source (u b : ℕ) (i : Bool) : RawBank :=
  if b = 0 then rawZ
  else if b = 1 then
    if i then fun _ _ _ _ => (2^544,0)
    else if u = 16 then rawA else if u = 32 then rawB else rawC
  else if i then rawE else rawD

def cache (u b e l : ℕ) (i o : Bool) (t : ℕ) :=
  source u b i (e+l) e o t

end Uniform2754.LateProduct.Fast
