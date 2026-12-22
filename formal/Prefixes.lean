import Gate

namespace R096.SmallWitness

private def fromMask {m : Nat} (mask : Nat) : Code m :=
  fun v => mask.testBit (label v)

-- witnesses.json['4']['paper'], in input order.
def s4 : Nat → Code 4
  | 0 => E 4
  | 1 => fromMask 87 -- t=1 +1 (0,true)
  | 2 => fromMask 95 -- t=2 +3 (1,true)
  | 3 => fromMask 127 -- t=3 +5 (2,true)
  | 4 => fromMask 126 -- t=4 -0 (0,false)
  | 5 => fromMask 254 -- t=5 +7 (3,true)
  | 6 => fromMask 250 -- t=6 -2 (1,false)
  | 7 => fromMask 234 -- t=7 -4 (2,false)
  | _ => fromMask 170 -- t=8 -6 (3,false)

-- witnesses.json['5']['paper'], in input order.
def s5 : Nat → Code 5
  | 0 => E 5
  | 1 => fromMask 343 -- t=1 +1 (0,true)
  | 2 => fromMask 351 -- t=2 +3 (1,true)
  | 3 => fromMask 479 -- t=3 +7 (3,true)
  | 4 => fromMask 478 -- t=4 -0 (0,false)
  | 5 => fromMask 462 -- t=5 -4 (2,false)
  | 6 => fromMask 494 -- t=6 +5 (2,true)
  | 7 => fromMask 1006 -- t=7 +9 (4,true)
  | 8 => fromMask 1002 -- t=8 -2 (1,false)
  | 9 => fromMask 938 -- t=9 -6 (3,false)
  | _ => fromMask 682 -- t=10 -8 (4,false)

-- witnesses.json['6']['paper'], in input order.
def s6 : Nat → Code 6
  | 0 => E 6
  | 1 => fromMask 1367 -- t=1 +1 (0,true)
  | 2 => fromMask 1375 -- t=2 +3 (1,true)
  | 3 => fromMask 1503 -- t=3 +7 (3,true)
  | 4 => fromMask 1487 -- t=4 -4 (2,false)
  | 5 => fromMask 1999 -- t=5 +9 (4,true)
  | 6 => fromMask 1998 -- t=6 -0 (0,false)
  | 7 => fromMask 2030 -- t=7 +5 (2,true)
  | 8 => fromMask 1966 -- t=8 -6 (3,false)
  | 9 => fromMask 4014 -- t=9 +11 (5,true)
  | 10 => fromMask 4010 -- t=10 -2 (1,false)
  | 11 => fromMask 3754 -- t=11 -8 (4,false)
  | _ => fromMask 2730 -- t=12 -10 (5,false)

-- witnesses.json['7']['paper'], in input order.
def s7 : Nat → Code 7
  | 0 => E 7
  | 1 => fromMask 5463 -- t=1 +1 (0,true)
  | 2 => fromMask 5471 -- t=2 +3 (1,true)
  | 3 => fromMask 5599 -- t=3 +7 (3,true)
  | 4 => fromMask 5583 -- t=4 -4 (2,false)
  | 5 => fromMask 7631 -- t=5 +11 (5,true)
  | 6 => fromMask 7630 -- t=6 -0 (0,false)
  | 7 => fromMask 7662 -- t=7 +5 (2,true)
  | 8 => fromMask 7406 -- t=8 -8 (4,false)
  | 9 => fromMask 7918 -- t=9 +9 (4,true)
  | 10 => fromMask 7854 -- t=10 -6 (3,false)
  | 11 => fromMask 16046 -- t=11 +13 (6,true)
  | 12 => fromMask 16042 -- t=12 -2 (1,false)
  | 13 => fromMask 15018 -- t=13 -10 (5,false)
  | _ => fromMask 10922 -- t=14 -12 (6,false)

-- witnesses.json['8']['paper'], in input order.
def s8 : Nat → Code 8
  | 0 => E 8
  | 1 => fromMask 21847 -- t=1 +1 (0,true)
  | 2 => fromMask 21855 -- t=2 +3 (1,true)
  | 3 => fromMask 21983 -- t=3 +7 (3,true)
  | 4 => fromMask 21967 -- t=4 -4 (2,false)
  | 5 => fromMask 30159 -- t=5 +13 (6,true)
  | 6 => fromMask 30158 -- t=6 -0 (0,false)
  | 7 => fromMask 30670 -- t=7 +9 (4,true)
  | 8 => fromMask 29646 -- t=8 -10 (5,false)
  | 9 => fromMask 29678 -- t=9 +5 (2,true)
  | 10 => fromMask 29614 -- t=10 -6 (3,false)
  | 11 => fromMask 31662 -- t=11 +11 (5,true)
  | 12 => fromMask 31406 -- t=12 -8 (4,false)
  | 13 => fromMask 64174 -- t=13 +15 (7,true)
  | 14 => fromMask 64170 -- t=14 -2 (1,false)
  | 15 => fromMask 60074 -- t=15 -12 (6,false)
  | _ => fromMask 43690 -- t=16 -14 (7,false)

/-- Drop the eighth token. Every later query still returns prefix seven. -/
def cut4 (t : Nat) : Code 4 := s4 (min t 7)

end R096.SmallWitness
