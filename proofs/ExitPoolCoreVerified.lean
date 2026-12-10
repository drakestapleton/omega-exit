-- Mechanically lifted from canonical OSC1IR binary by omega-proc (Pure Seeded OM-2).
-- Zero sorry, zero native_decide, standard Lean 4 core axioms only.

namespace ExitPoolCoreLifted

def omirSha256 : String := "23f2f03afed540f668746ffba367ccc3385c09a130e896282f6e823b575ed620"
def omirVersion : Nat := 9
def omirNumGlobals : Nat := 5
def omirNumFuncs : Nat := 13

structure State where
  mem : Nat -> Nat -> UInt64
  trapped : Nat := 0

def State.load (s : State) (g idx : Nat) : UInt64 := s.mem g idx

def State.store (s : State) (g idx : Nat) (v : UInt64) : State :=
  { s with mem := fun g' i' => if g' = g ∧ i' = idx then v else s.mem g' i' }

def State.trap (s : State) (code : Nat) : State :=
  { s with trapped := code }

def envSet (e : Nat -> UInt64) (k : Nat) (v : UInt64) : Nat -> UInt64 :=
  fun i => if i = k then v else e i

def b2u (b : Bool) : UInt64 := if b then 1 else 0
def u2b (v : UInt64) : Bool := v != 0
def umin (a b : UInt64) : UInt64 := if a < b then a else b
def umax (a b : UInt64) : UInt64 := if a > b then a else b
def udiv (a b : UInt64) : UInt64 := if b = 0 then 0 else a / b
def urem (a b : UInt64) : UInt64 := if b = 0 then 0 else a % b

def globLen (g : Nat) : Nat :=
  match g with
  | 0 => 8
  | 1 => 64
  | 2 => 64
  | 3 => 64
  | 4 => 64
  | _ => 0

def fn_0_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | _ + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 4 (UInt64.ofNat 1000)
      let env := envSet env 5 ((env 1) * (env 4))
      let env := envSet env 6 ((env 5) + (env 2))
      let env := envSet env 7 (UInt64.ofNat 5000)
      let env := envSet env 8 ((env 3) * (env 7))
      let env := envSet env 9 ((env 6) + (env 8))
      (st, (env 9))
    | _ => (st.trap 9, 0)

def fn_0 (fuel : Nat) (st : State) (p1 : UInt64) (p2 : UInt64) (p3 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  let env := envSet env 2 p2
  let env := envSet env 3 p3
  fn_0_exec fuel 0 st env

def fn_1_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 3 (b2u ((env 1) < (env 2)))
      if u2b (env 3) then fn_1_exec fuel' 1 st env else fn_1_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 5 (UInt64.ofNat 1)
      (st, (env 5))
    | 2 =>
      let bp_0 := (env 1)
      let bp_1 := (env 2)
      let env := envSet env 8 bp_0
      let env := envSet env 9 bp_1
      fn_1_exec fuel' 3 st env
    | 3 =>
      let env := envSet env 10 (UInt64.ofNat 0)
      (st, (env 10))
    | _ => (st.trap 9, 0)

def fn_1 (fuel : Nat) (st : State) (p1 : UInt64) (p2 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  let env := envSet env 2 p2
  fn_1_exec fuel 0 st env

def fn_2_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 2 (UInt64.ofNat 0)
      let env := envSet env 3 (UInt64.ofNat 0)
      let env := envSet env 4 (UInt64.ofNat 1)
      let env := envSet env 5 (st.load (env 2).toNat (env 3).toNat)
      let env := envSet env 6 (b2u ((env 1) < (env 5)))
      if u2b (env 6) then fn_2_exec fuel' 1 st env else fn_2_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 8 (UInt64.ofNat 1)
      let env := envSet env 9 (UInt64.ofNat 1)
      let env := envSet env 10 (UInt64.ofNat 1)
      if (env 1).toNat + (env 10).toNat > globLen (env 9).toNat ∨ (env 10) = 0 then (st.trap 3, 0) else
      let env := envSet env 12 (st.load (env 9).toNat (env 1).toNat)
      let env := envSet env 13 (UInt64.ofNat 1)
      let env := envSet env 14 ((env 12) + (env 13))
      let env := envSet env 15 (UInt64.ofNat 1)
      if (env 1).toNat + (env 15).toNat > globLen (env 8).toNat ∨ (env 15) = 0 then (st.trap 3, 0) else
      let st := st.store (env 8).toNat (env 1).toNat (env 14)
      let env := envSet env 18 (UInt64.ofNat 0)
      let env := envSet env 19 (UInt64.ofNat 2)
      let env := envSet env 20 (UInt64.ofNat 0)
      let env := envSet env 21 (UInt64.ofNat 2)
      let env := envSet env 22 (UInt64.ofNat 1)
      let env := envSet env 23 (st.load (env 20).toNat (env 21).toNat)
      let env := envSet env 24 (UInt64.ofNat 1)
      let env := envSet env 25 ((env 23) + (env 24))
      let env := envSet env 26 (UInt64.ofNat 1)
      let st := st.store (env 18).toNat (env 19).toNat (env 25)
      let bp_0 := (env 1)
      let env := envSet env 30 bp_0
      fn_2_exec fuel' 3 st env
    | 2 =>
      let bp_0 := (env 1)
      let env := envSet env 30 bp_0
      fn_2_exec fuel' 3 st env
    | 3 =>
      (st, 0)
    | _ => (st.trap 9, 0)

def fn_2 (fuel : Nat) (st : State) (p1 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  fn_2_exec fuel 0 st env

def fn_3_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 2 (UInt64.ofNat 0)
      let env := envSet env 3 (UInt64.ofNat 0)
      let env := envSet env 4 (UInt64.ofNat 1)
      let env := envSet env 5 (st.load (env 2).toNat (env 3).toNat)
      let env := envSet env 6 (b2u ((env 1) < (env 5)))
      if u2b (env 6) then fn_3_exec fuel' 1 st env else fn_3_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 8 (UInt64.ofNat 1)
      let env := envSet env 9 (UInt64.ofNat 1)
      if (env 1).toNat + (env 9).toNat > globLen (env 8).toNat ∨ (env 9) = 0 then (st.trap 3, 0) else
      let env := envSet env 11 (st.load (env 8).toNat (env 1).toNat)
      let env := envSet env 12 (UInt64.ofNat 0)
      let env := envSet env 13 (b2u ((env 11) > (env 12)))
      if u2b (env 13) then fn_3_exec fuel' 3 st env else fn_3_exec fuel' 4 st env
    | 2 =>
      let bp_0 := (env 1)
      let env := envSet env 45 bp_0
      fn_3_exec fuel' 9 st env
    | 3 =>
      let env := envSet env 16 (UInt64.ofNat 1)
      let env := envSet env 17 (UInt64.ofNat 1)
      let env := envSet env 18 ((env 11) - (env 17))
      let env := envSet env 19 (UInt64.ofNat 1)
      if (env 1).toNat + (env 19).toNat > globLen (env 16).toNat ∨ (env 19) = 0 then (st.trap 3, 0) else
      let st := st.store (env 16).toNat (env 1).toNat (env 18)
      let bp_0 := (env 1)
      let bp_1 := (env 11)
      let env := envSet env 24 bp_0
      let env := envSet env 25 bp_1
      fn_3_exec fuel' 5 st env
    | 4 =>
      let bp_0 := (env 1)
      let bp_1 := (env 11)
      let env := envSet env 24 bp_0
      let env := envSet env 25 bp_1
      fn_3_exec fuel' 5 st env
    | 5 =>
      let env := envSet env 26 (UInt64.ofNat 0)
      let env := envSet env 27 (UInt64.ofNat 2)
      let env := envSet env 28 (UInt64.ofNat 1)
      let env := envSet env 29 (st.load (env 26).toNat (env 27).toNat)
      let env := envSet env 30 (UInt64.ofNat 0)
      let env := envSet env 31 (b2u ((env 29) > (env 30)))
      if u2b (env 31) then fn_3_exec fuel' 6 st env else fn_3_exec fuel' 7 st env
    | 6 =>
      let env := envSet env 33 (UInt64.ofNat 0)
      let env := envSet env 34 (UInt64.ofNat 2)
      let env := envSet env 35 (UInt64.ofNat 1)
      let env := envSet env 36 ((env 29) - (env 35))
      let env := envSet env 37 (UInt64.ofNat 1)
      let st := st.store (env 33).toNat (env 34).toNat (env 36)
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 29)
      let env := envSet env 41 bp_0
      let env := envSet env 42 bp_1
      let env := envSet env 43 bp_2
      fn_3_exec fuel' 8 st env
    | 7 =>
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 29)
      let env := envSet env 41 bp_0
      let env := envSet env 42 bp_1
      let env := envSet env 43 bp_2
      fn_3_exec fuel' 8 st env
    | 8 =>
      let bp_0 := (env 41)
      let env := envSet env 45 bp_0
      fn_3_exec fuel' 9 st env
    | 9 =>
      (st, 0)
    | _ => (st.trap 9, 0)

def fn_3 (fuel : Nat) (st : State) (p1 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  fn_3_exec fuel 0 st env

def fn_4_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 3 (UInt64.ofNat 0)
      let env := envSet env 4 (UInt64.ofNat 0)
      let env := envSet env 5 (UInt64.ofNat 1)
      let env := envSet env 6 (st.load (env 3).toNat (env 4).toNat)
      let env := envSet env 7 (b2u ((env 1) < (env 6)))
      if u2b (env 7) then fn_4_exec fuel' 1 st env else fn_4_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 9 (UInt64.ofNat 2)
      let env := envSet env 10 (UInt64.ofNat 5)
      let env := envSet env 11 ((env 2) + (env 10))
      let env := envSet env 12 (UInt64.ofNat 1)
      if (env 1).toNat + (env 12).toNat > globLen (env 9).toNat ∨ (env 12) = 0 then (st.trap 3, 0) else
      let st := st.store (env 9).toNat (env 1).toNat (env 11)
      let env := envSet env 15 (UInt64.ofNat 4)
      let env := envSet env 16 (UInt64.ofNat 4)
      let env := envSet env 17 (UInt64.ofNat 1)
      if (env 1).toNat + (env 17).toNat > globLen (env 16).toNat ∨ (env 17) = 0 then (st.trap 3, 0) else
      let env := envSet env 19 (st.load (env 16).toNat (env 1).toNat)
      let env := envSet env 20 (UInt64.ofNat 1)
      let env := envSet env 21 ((env 19) + (env 20))
      let env := envSet env 22 (UInt64.ofNat 1)
      if (env 1).toNat + (env 22).toNat > globLen (env 15).toNat ∨ (env 22) = 0 then (st.trap 3, 0) else
      let st := st.store (env 15).toNat (env 1).toNat (env 21)
      let bp_0 := (env 1)
      let bp_1 := (env 2)
      let env := envSet env 27 bp_0
      let env := envSet env 28 bp_1
      fn_4_exec fuel' 3 st env
    | 2 =>
      let bp_0 := (env 1)
      let bp_1 := (env 2)
      let env := envSet env 27 bp_0
      let env := envSet env 28 bp_1
      fn_4_exec fuel' 3 st env
    | 3 =>
      (st, 0)
    | _ => (st.trap 9, 0)

def fn_4 (fuel : Nat) (st : State) (p1 : UInt64) (p2 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  let env := envSet env 2 p2
  fn_4_exec fuel 0 st env

def fn_5_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 4 (UInt64.ofNat 0)
      let env := envSet env 5 (UInt64.ofNat 0)
      let env := envSet env 6 (UInt64.ofNat 1)
      let env := envSet env 7 (st.load (env 4).toNat (env 5).toNat)
      let env := envSet env 8 (b2u ((env 1) < (env 7)))
      if u2b (env 8) then fn_5_exec fuel' 1 st env else fn_5_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 10 (UInt64.ofNat 3)
      let env := envSet env 11 (UInt64.ofNat 1)
      if (env 1).toNat + (env 11).toNat > globLen (env 10).toNat ∨ (env 11) = 0 then (st.trap 3, 0) else
      let env := envSet env 13 (st.load (env 10).toNat (env 1).toNat)
      let env := envSet env 14 (UInt64.ofNat 3)
      let env := envSet env 15 (UInt64.ofNat 3)
      let env := envSet env 16 ((env 13) * (env 15))
      let env := envSet env 17 ((env 16) + (env 2))
      let env := envSet env 18 (UInt64.ofNat 4)
      if (env 18) = 0 then (st.trap 2, 0) else
      let env := envSet env 20 (udiv (env 17) (env 18))
      let env := envSet env 21 (UInt64.ofNat 1)
      if (env 1).toNat + (env 21).toNat > globLen (env 14).toNat ∨ (env 21) = 0 then (st.trap 3, 0) else
      let st := st.store (env 14).toNat (env 1).toNat (env 20)
      let env := envSet env 24 (UInt64.ofNat 1)
      let env := envSet env 25 (b2u ((env 3) == (env 24)))
      if u2b (env 25) then fn_5_exec fuel' 3 st env else fn_5_exec fuel' 4 st env
    | 2 =>
      let bp_0 := (env 1)
      let bp_1 := (env 2)
      let bp_2 := (env 3)
      let env := envSet env 56 bp_0
      let env := envSet env 57 bp_1
      let env := envSet env 58 bp_2
      fn_5_exec fuel' 6 st env
    | 3 =>
      let env := envSet env 28 (UInt64.ofNat 4)
      let env := envSet env 29 (UInt64.ofNat 4)
      let env := envSet env 30 (UInt64.ofNat 1)
      if (env 1).toNat + (env 30).toNat > globLen (env 29).toNat ∨ (env 30) = 0 then (st.trap 3, 0) else
      let env := envSet env 32 (st.load (env 29).toNat (env 1).toNat)
      let env := envSet env 33 (UInt64.ofNat 2)
      if (env 33) = 0 then (st.trap 2, 0) else
      let env := envSet env 35 (udiv (env 32) (env 33))
      let env := envSet env 36 (UInt64.ofNat 1)
      if (env 1).toNat + (env 36).toNat > globLen (env 28).toNat ∨ (env 36) = 0 then (st.trap 3, 0) else
      let st := st.store (env 28).toNat (env 1).toNat (env 35)
      let bp_0 := (env 1)
      let bp_1 := (env 2)
      let bp_2 := (env 3)
      let bp_3 := (env 13)
      let env := envSet env 51 bp_0
      let env := envSet env 52 bp_1
      let env := envSet env 53 bp_2
      let env := envSet env 54 bp_3
      fn_5_exec fuel' 5 st env
    | 4 =>
      let env := envSet env 40 (UInt64.ofNat 4)
      let env := envSet env 41 (UInt64.ofNat 4)
      let env := envSet env 42 (UInt64.ofNat 1)
      if (env 1).toNat + (env 42).toNat > globLen (env 41).toNat ∨ (env 42) = 0 then (st.trap 3, 0) else
      let env := envSet env 44 (st.load (env 41).toNat (env 1).toNat)
      let env := envSet env 45 (UInt64.ofNat 1)
      let env := envSet env 46 ((env 44) + (env 45))
      let env := envSet env 47 (UInt64.ofNat 1)
      if (env 1).toNat + (env 47).toNat > globLen (env 40).toNat ∨ (env 47) = 0 then (st.trap 3, 0) else
      let st := st.store (env 40).toNat (env 1).toNat (env 46)
      let bp_0 := (env 1)
      let bp_1 := (env 2)
      let bp_2 := (env 3)
      let bp_3 := (env 13)
      let env := envSet env 51 bp_0
      let env := envSet env 52 bp_1
      let env := envSet env 53 bp_2
      let env := envSet env 54 bp_3
      fn_5_exec fuel' 5 st env
    | 5 =>
      let bp_0 := (env 51)
      let bp_1 := (env 52)
      let bp_2 := (env 53)
      let env := envSet env 56 bp_0
      let env := envSet env 57 bp_1
      let env := envSet env 58 bp_2
      fn_5_exec fuel' 6 st env
    | 6 =>
      (st, 0)
    | _ => (st.trap 9, 0)

def fn_5 (fuel : Nat) (st : State) (p1 : UInt64) (p2 : UInt64) (p3 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  let env := envSet env 2 p2
  let env := envSet env 3 p3
  fn_5_exec fuel 0 st env

def fn_6_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 2 (UInt64.ofNat 0)
      let env := envSet env 3 (UInt64.ofNat 0)
      let env := envSet env 4 (UInt64.ofNat 1)
      let env := envSet env 5 (st.load (env 2).toNat (env 3).toNat)
      let env := envSet env 6 (UInt64.ofNat 0)
      let env := envSet env 7 (b2u ((env 5) == (env 6)))
      if u2b (env 7) then fn_6_exec fuel' 1 st env else fn_6_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 9 (UInt64.ofNat 0)
      (st, (env 9))
    | 2 =>
      let bp_0 := (env 1)
      let bp_1 := (env 5)
      let env := envSet env 12 bp_0
      let env := envSet env 13 bp_1
      fn_6_exec fuel' 3 st env
    | 3 =>
      let env := envSet env 14 (UInt64.ofNat 0)
      let env := envSet env 15 (UInt64.ofNat 1)
      let env := envSet env 16 (UInt64.ofNat 1)
      let env := envSet env 17 (st.load (env 14).toNat (env 15).toNat)
      if (env 13) = 0 then (st.trap 2, 0) else
      let env := envSet env 19 (urem (env 17) (env 13))
      let env := envSet env 20 (UInt64.ofNat 18446744073709551615)
      let env := envSet env 21 (UInt64.ofNat 0)
      let env := envSet env 22 (UInt64.ofNat 0)
      let bp_0 := (env 12)
      let bp_1 := (env 13)
      let bp_2 := (env 19)
      let bp_3 := (env 13)
      let bp_4 := (env 20)
      let bp_5 := (env 21)
      let bp_6 := (env 22)
      let env := envSet env 24 bp_0
      let env := envSet env 25 bp_1
      let env := envSet env 26 bp_2
      let env := envSet env 27 bp_3
      let env := envSet env 28 bp_4
      let env := envSet env 29 bp_5
      let env := envSet env 30 bp_6
      fn_6_exec fuel' 4 st env
    | 4 =>
      let env := envSet env 31 (b2u ((env 29) < (env 25)))
      if u2b (env 31) then fn_6_exec fuel' 5 st env else fn_6_exec fuel' 6 st env
    | 5 =>
      let env := envSet env 33 (UInt64.ofNat 64)
      if (env 30) >= (env 33) then (st.trap 4, 0) else
      let env := envSet env 35 (UInt64.ofNat 1)
      let env := envSet env 36 ((env 30) + (env 35))
      let env := envSet env 37 ((env 26) + (env 29))
      if (env 25) = 0 then (st.trap 2, 0) else
      let env := envSet env 39 (urem (env 37) (env 25))
      let env := envSet env 40 (UInt64.ofNat 2)
      let env := envSet env 41 (UInt64.ofNat 1)
      if (env 39).toNat + (env 41).toNat > globLen (env 40).toNat ∨ (env 41) = 0 then (st.trap 3, 0) else
      let env := envSet env 43 (st.load (env 40).toNat (env 39).toNat)
      let env := envSet env 44 (b2u ((env 43) <= (env 24)))
      if u2b (env 44) then fn_6_exec fuel' 7 st env else fn_6_exec fuel' 8 st env
    | 6 =>
      let env := envSet env 46 (b2u ((env 27) == (env 25)))
      if u2b (env 46) then fn_6_exec fuel' 13 st env else fn_6_exec fuel' 14 st env
    | 7 =>
      let env := envSet env 48 (UInt64.ofNat 1)
      let env := envSet env 49 (UInt64.ofNat 1)
      if (env 39).toNat + (env 49).toNat > globLen (env 48).toNat ∨ (env 49) = 0 then (st.trap 3, 0) else
      let env := envSet env 51 (st.load (env 48).toNat (env 39).toNat)
      let env := envSet env 52 (UInt64.ofNat 3)
      let env := envSet env 53 (UInt64.ofNat 1)
      if (env 39).toNat + (env 53).toNat > globLen (env 52).toNat ∨ (env 53) = 0 then (st.trap 3, 0) else
      let env := envSet env 55 (st.load (env 52).toNat (env 39).toNat)
      let env := envSet env 56 (UInt64.ofNat 4)
      let env := envSet env 57 (UInt64.ofNat 1)
      if (env 39).toNat + (env 57).toNat > globLen (env 56).toNat ∨ (env 57) = 0 then (st.trap 3, 0) else
      let env := envSet env 59 (st.load (env 56).toNat (env 39).toNat)
      let (st, cr) := fn_0 fuel' st (env 51) (env 55) (env 59)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 61 cr
      let env := envSet env 62 (b2u ((env 61) < (env 28)))
      if u2b (env 62) then fn_6_exec fuel' 9 st env else fn_6_exec fuel' 10 st env
    | 8 =>
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 26)
      let bp_3 := (env 27)
      let bp_4 := (env 28)
      let bp_5 := (env 29)
      let bp_6 := (env 36)
      let bp_7 := (env 39)
      let env := envSet env 77 bp_0
      let env := envSet env 78 bp_1
      let env := envSet env 79 bp_2
      let env := envSet env 80 bp_3
      let env := envSet env 81 bp_4
      let env := envSet env 82 bp_5
      let env := envSet env 83 bp_6
      let env := envSet env 84 bp_7
      fn_6_exec fuel' 12 st env
    | 9 =>
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 26)
      let bp_3 := (env 39)
      let bp_4 := (env 61)
      let bp_5 := (env 29)
      let bp_6 := (env 36)
      let bp_7 := (env 39)
      let bp_8 := (env 61)
      let env := envSet env 67 bp_0
      let env := envSet env 68 bp_1
      let env := envSet env 69 bp_2
      let env := envSet env 70 bp_3
      let env := envSet env 71 bp_4
      let env := envSet env 72 bp_5
      let env := envSet env 73 bp_6
      let env := envSet env 74 bp_7
      let env := envSet env 75 bp_8
      fn_6_exec fuel' 11 st env
    | 10 =>
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 26)
      let bp_3 := (env 27)
      let bp_4 := (env 28)
      let bp_5 := (env 29)
      let bp_6 := (env 36)
      let bp_7 := (env 39)
      let bp_8 := (env 61)
      let env := envSet env 67 bp_0
      let env := envSet env 68 bp_1
      let env := envSet env 69 bp_2
      let env := envSet env 70 bp_3
      let env := envSet env 71 bp_4
      let env := envSet env 72 bp_5
      let env := envSet env 73 bp_6
      let env := envSet env 74 bp_7
      let env := envSet env 75 bp_8
      fn_6_exec fuel' 11 st env
    | 11 =>
      let bp_0 := (env 67)
      let bp_1 := (env 68)
      let bp_2 := (env 69)
      let bp_3 := (env 70)
      let bp_4 := (env 71)
      let bp_5 := (env 72)
      let bp_6 := (env 73)
      let bp_7 := (env 74)
      let env := envSet env 77 bp_0
      let env := envSet env 78 bp_1
      let env := envSet env 79 bp_2
      let env := envSet env 80 bp_3
      let env := envSet env 81 bp_4
      let env := envSet env 82 bp_5
      let env := envSet env 83 bp_6
      let env := envSet env 84 bp_7
      fn_6_exec fuel' 12 st env
    | 12 =>
      let env := envSet env 85 (UInt64.ofNat 1)
      let env := envSet env 86 ((env 82) + (env 85))
      let bp_0 := (env 77)
      let bp_1 := (env 78)
      let bp_2 := (env 79)
      let bp_3 := (env 80)
      let bp_4 := (env 81)
      let bp_5 := (env 86)
      let bp_6 := (env 83)
      let env := envSet env 24 bp_0
      let env := envSet env 25 bp_1
      let env := envSet env 26 bp_2
      let env := envSet env 27 bp_3
      let env := envSet env 28 bp_4
      let env := envSet env 29 bp_5
      let env := envSet env 30 bp_6
      fn_6_exec fuel' 4 st env
    | 13 =>
      let env := envSet env 88 (UInt64.ofNat 0)
      let env := envSet env 89 (UInt64.ofNat 0)
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 26)
      let bp_3 := (env 27)
      let bp_4 := (env 28)
      let bp_5 := (env 29)
      let bp_6 := (env 88)
      let bp_7 := (env 89)
      let env := envSet env 92 bp_0
      let env := envSet env 93 bp_1
      let env := envSet env 94 bp_2
      let env := envSet env 95 bp_3
      let env := envSet env 96 bp_4
      let env := envSet env 97 bp_5
      let env := envSet env 98 bp_6
      let env := envSet env 99 bp_7
      fn_6_exec fuel' 15 st env
    | 14 =>
      let bp_0 := (env 24)
      let bp_1 := (env 25)
      let bp_2 := (env 26)
      let bp_3 := (env 27)
      let bp_4 := (env 28)
      let bp_5 := (env 29)
      let env := envSet env 115 bp_0
      let env := envSet env 116 bp_1
      let env := envSet env 117 bp_2
      let env := envSet env 118 bp_3
      let env := envSet env 119 bp_4
      let env := envSet env 120 bp_5
      fn_6_exec fuel' 18 st env
    | 15 =>
      let env := envSet env 100 (b2u ((env 98) < (env 93)))
      if u2b (env 100) then fn_6_exec fuel' 16 st env else fn_6_exec fuel' 17 st env
    | 16 =>
      let env := envSet env 102 (UInt64.ofNat 64)
      if (env 99) >= (env 102) then (st.trap 4, 0) else
      let env := envSet env 104 (UInt64.ofNat 1)
      let env := envSet env 105 ((env 99) + (env 104))
      let env := envSet env 106 (UInt64.ofNat 2)
      let env := envSet env 107 (UInt64.ofNat 0)
      let env := envSet env 108 (UInt64.ofNat 1)
      if (env 98).toNat + (env 108).toNat > globLen (env 106).toNat ∨ (env 108) = 0 then (st.trap 3, 0) else
      let st := st.store (env 106).toNat (env 98).toNat (env 107)
      let env := envSet env 111 (UInt64.ofNat 1)
      let env := envSet env 112 ((env 98) + (env 111))
      let bp_0 := (env 92)
      let bp_1 := (env 93)
      let bp_2 := (env 94)
      let bp_3 := (env 95)
      let bp_4 := (env 96)
      let bp_5 := (env 97)
      let bp_6 := (env 112)
      let bp_7 := (env 105)
      let env := envSet env 92 bp_0
      let env := envSet env 93 bp_1
      let env := envSet env 94 bp_2
      let env := envSet env 95 bp_3
      let env := envSet env 96 bp_4
      let env := envSet env 97 bp_5
      let env := envSet env 98 bp_6
      let env := envSet env 99 bp_7
      fn_6_exec fuel' 15 st env
    | 17 =>
      let bp_0 := (env 92)
      let bp_1 := (env 93)
      let bp_2 := (env 94)
      let bp_3 := (env 94)
      let bp_4 := (env 96)
      let bp_5 := (env 97)
      let env := envSet env 115 bp_0
      let env := envSet env 116 bp_1
      let env := envSet env 117 bp_2
      let env := envSet env 118 bp_3
      let env := envSet env 119 bp_4
      let env := envSet env 120 bp_5
      fn_6_exec fuel' 18 st env
    | 18 =>
      let env := envSet env 121 (UInt64.ofNat 0)
      let env := envSet env 122 (UInt64.ofNat 1)
      let env := envSet env 123 (UInt64.ofNat 1)
      let env := envSet env 124 ((env 118) + (env 123))
      if (env 116) = 0 then (st.trap 2, 0) else
      let env := envSet env 126 (urem (env 124) (env 116))
      let env := envSet env 127 (UInt64.ofNat 1)
      let st := st.store (env 121).toNat (env 122).toNat (env 126)
      (st, (env 118))
    | _ => (st.trap 9, 0)

def fn_6 (fuel : Nat) (st : State) (p1 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  fn_6_exec fuel 0 st env

def fn_7_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 2 (UInt64.ofNat 0)
      let env := envSet env 3 (UInt64.ofNat 0)
      let env := envSet env 4 (UInt64.ofNat 1)
      let st := st.store (env 2).toNat (env 3).toNat (env 1)
      let env := envSet env 6 (UInt64.ofNat 0)
      let env := envSet env 7 (UInt64.ofNat 1)
      let env := envSet env 8 (UInt64.ofNat 0)
      let st := st.store (env 6).toNat (env 7).toNat (env 8)
      let env := envSet env 10 (UInt64.ofNat 0)
      let env := envSet env 11 (UInt64.ofNat 2)
      let env := envSet env 12 (UInt64.ofNat 0)
      let st := st.store (env 10).toNat (env 11).toNat (env 12)
      let env := envSet env 14 (UInt64.ofNat 0)
      let env := envSet env 15 (UInt64.ofNat 3)
      let env := envSet env 16 (UInt64.ofNat 16)
      let st := st.store (env 14).toNat (env 15).toNat (env 16)
      let env := envSet env 18 (UInt64.ofNat 64)
      let env := envSet env 19 (UInt64.ofNat 0)
      let env := envSet env 20 (UInt64.ofNat 0)
      let bp_0 := (env 1)
      let bp_1 := (env 19)
      let bp_2 := (env 20)
      let env := envSet env 22 bp_0
      let env := envSet env 23 bp_1
      let env := envSet env 24 bp_2
      fn_7_exec fuel' 1 st env
    | 1 =>
      let env := envSet env 25 (b2u ((env 23) < (env 18)))
      if u2b (env 25) then fn_7_exec fuel' 2 st env else fn_7_exec fuel' 3 st env
    | 2 =>
      let env := envSet env 27 (UInt64.ofNat 1000000)
      if (env 24) >= (env 27) then (st.trap 4, 0) else
      let env := envSet env 29 (UInt64.ofNat 1)
      let env := envSet env 30 ((env 24) + (env 29))
      let env := envSet env 31 (UInt64.ofNat 1)
      let env := envSet env 32 (UInt64.ofNat 0)
      let env := envSet env 33 (UInt64.ofNat 1)
      if (env 23).toNat + (env 33).toNat > globLen (env 31).toNat ∨ (env 33) = 0 then (st.trap 3, 0) else
      let st := st.store (env 31).toNat (env 23).toNat (env 32)
      let env := envSet env 36 (UInt64.ofNat 2)
      let env := envSet env 37 (UInt64.ofNat 0)
      let env := envSet env 38 (UInt64.ofNat 1)
      if (env 23).toNat + (env 38).toNat > globLen (env 36).toNat ∨ (env 38) = 0 then (st.trap 3, 0) else
      let st := st.store (env 36).toNat (env 23).toNat (env 37)
      let env := envSet env 41 (UInt64.ofNat 3)
      let env := envSet env 42 (UInt64.ofNat 0)
      let env := envSet env 43 (UInt64.ofNat 1)
      if (env 23).toNat + (env 43).toNat > globLen (env 41).toNat ∨ (env 43) = 0 then (st.trap 3, 0) else
      let st := st.store (env 41).toNat (env 23).toNat (env 42)
      let env := envSet env 46 (UInt64.ofNat 4)
      let env := envSet env 47 (UInt64.ofNat 0)
      let env := envSet env 48 (UInt64.ofNat 1)
      if (env 23).toNat + (env 48).toNat > globLen (env 46).toNat ∨ (env 48) = 0 then (st.trap 3, 0) else
      let st := st.store (env 46).toNat (env 23).toNat (env 47)
      let bp_0 := (env 22)
      let bp_1 := (env 23)
      let bp_2 := (env 30)
      let env := envSet env 53 bp_0
      let env := envSet env 54 bp_1
      let env := envSet env 55 bp_2
      fn_7_exec fuel' 4 st env
    | 3 =>
      (st, 0)
    | 4 =>
      let env := envSet env 56 (UInt64.ofNat 1)
      let env := envSet env 57 ((env 54) + (env 56))
      let bp_0 := (env 53)
      let bp_1 := (env 57)
      let bp_2 := (env 55)
      let env := envSet env 22 bp_0
      let env := envSet env 23 bp_1
      let env := envSet env 24 bp_2
      fn_7_exec fuel' 1 st env
    | _ => (st.trap 9, 0)

def fn_7 (fuel : Nat) (st : State) (p1 : UInt64) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  let env := envSet env 1 p1
  fn_7_exec fuel 0 st env

def fn_8_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 1 (UInt64.ofNat 0)
      let env := envSet env 2 (UInt64.ofNat 0)
      let env := envSet env 3 (UInt64.ofNat 0)
      let (st, cr) := fn_0 fuel' st (env 1) (env 2) (env 3)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 5 cr
      let env := envSet env 6 (UInt64.ofNat 0)
      let env := envSet env 7 (b2u ((env 5) != (env 6)))
      if u2b (env 7) then fn_8_exec fuel' 1 st env else fn_8_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 9 (UInt64.ofNat 1)
      (st, (env 9))
    | 2 =>
      fn_8_exec fuel' 3 st env
    | 3 =>
      let env := envSet env 12 (UInt64.ofNat 2)
      let env := envSet env 13 (UInt64.ofNat 350)
      let env := envSet env 14 (UInt64.ofNat 1)
      let (st, cr) := fn_0 fuel' st (env 12) (env 13) (env 14)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 16 cr
      let env := envSet env 17 (UInt64.ofNat 7350)
      let env := envSet env 18 (b2u ((env 16) != (env 17)))
      if u2b (env 18) then fn_8_exec fuel' 4 st env else fn_8_exec fuel' 5 st env
    | 4 =>
      let env := envSet env 20 (UInt64.ofNat 2)
      (st, (env 20))
    | 5 =>
      fn_8_exec fuel' 6 st env
    | 6 =>
      let env := envSet env 23 (UInt64.ofNat 3)
      let env := envSet env 24 (UInt64.ofNat 100)
      let env := envSet env 25 (UInt64.ofNat 0)
      let (st, cr) := fn_0 fuel' st (env 23) (env 24) (env 25)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 27 cr
      let env := envSet env 28 (UInt64.ofNat 3100)
      let env := envSet env 29 (b2u ((env 27) != (env 28)))
      if u2b (env 29) then fn_8_exec fuel' 7 st env else fn_8_exec fuel' 8 st env
    | 7 =>
      let env := envSet env 31 (UInt64.ofNat 3)
      (st, (env 31))
    | 8 =>
      fn_8_exec fuel' 9 st env
    | 9 =>
      let env := envSet env 34 (UInt64.ofNat 0)
      let env := envSet env 35 (UInt64.ofNat 1)
      let (st, cr) := fn_1 fuel' st (env 34) (env 35)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 37 cr
      let env := envSet env 38 (UInt64.ofNat 1)
      let env := envSet env 39 (b2u ((env 37) != (env 38)))
      if u2b (env 39) then fn_8_exec fuel' 10 st env else fn_8_exec fuel' 11 st env
    | 10 =>
      let env := envSet env 41 (UInt64.ofNat 4)
      (st, (env 41))
    | 11 =>
      fn_8_exec fuel' 12 st env
    | 12 =>
      let env := envSet env 44 (UInt64.ofNat 4)
      let env := envSet env 45 (UInt64.ofNat 4)
      let (st, cr) := fn_1 fuel' st (env 44) (env 45)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 47 cr
      let env := envSet env 48 (UInt64.ofNat 0)
      let env := envSet env 49 (b2u ((env 47) != (env 48)))
      if u2b (env 49) then fn_8_exec fuel' 13 st env else fn_8_exec fuel' 14 st env
    | 13 =>
      let env := envSet env 51 (UInt64.ofNat 5)
      (st, (env 51))
    | 14 =>
      fn_8_exec fuel' 15 st env
    | 15 =>
      let env := envSet env 54 (UInt64.ofNat 5)
      let env := envSet env 55 (UInt64.ofNat 4)
      let (st, cr) := fn_1 fuel' st (env 54) (env 55)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 57 cr
      let env := envSet env 58 (UInt64.ofNat 0)
      let env := envSet env 59 (b2u ((env 57) != (env 58)))
      if u2b (env 59) then fn_8_exec fuel' 16 st env else fn_8_exec fuel' 17 st env
    | 16 =>
      let env := envSet env 61 (UInt64.ofNat 6)
      (st, (env 61))
    | 17 =>
      fn_8_exec fuel' 18 st env
    | 18 =>
      let env := envSet env 64 (UInt64.ofNat 0)
      let env := envSet env 65 (UInt64.ofNat 0)
      let (st, cr) := fn_1 fuel' st (env 64) (env 65)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 67 cr
      let env := envSet env 68 (UInt64.ofNat 0)
      let env := envSet env 69 (b2u ((env 67) != (env 68)))
      if u2b (env 69) then fn_8_exec fuel' 19 st env else fn_8_exec fuel' 20 st env
    | 19 =>
      let env := envSet env 71 (UInt64.ofNat 7)
      (st, (env 71))
    | 20 =>
      fn_8_exec fuel' 21 st env
    | 21 =>
      let env := envSet env 74 (UInt64.ofNat 0)
      (st, (env 74))
    | _ => (st.trap 9, 0)

def fn_8 (fuel : Nat) (st : State) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  fn_8_exec fuel 0 st env

def fn_9_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 1 (UInt64.ofNat 64)
      let (st, _cr) := fn_7 fuel' st (env 1)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 3 (UInt64.ofNat 63)
      let (st, _cr) := fn_2 fuel' st (env 3)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 5 (UInt64.ofNat 1)
      let env := envSet env 6 (UInt64.ofNat 63)
      let env := envSet env 7 (UInt64.ofNat 1)
      let env := envSet env 8 (st.load (env 5).toNat (env 6).toNat)
      let env := envSet env 9 (UInt64.ofNat 1)
      let env := envSet env 10 (b2u ((env 8) != (env 9)))
      if u2b (env 10) then fn_9_exec fuel' 1 st env else fn_9_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 12 (UInt64.ofNat 10)
      (st, (env 12))
    | 2 =>
      fn_9_exec fuel' 3 st env
    | 3 =>
      let env := envSet env 15 (UInt64.ofNat 0)
      let env := envSet env 16 (UInt64.ofNat 2)
      let env := envSet env 17 (UInt64.ofNat 1)
      let env := envSet env 18 (st.load (env 15).toNat (env 16).toNat)
      let env := envSet env 19 (UInt64.ofNat 1)
      let env := envSet env 20 (b2u ((env 18) != (env 19)))
      if u2b (env 20) then fn_9_exec fuel' 4 st env else fn_9_exec fuel' 5 st env
    | 4 =>
      let env := envSet env 22 (UInt64.ofNat 11)
      (st, (env 22))
    | 5 =>
      fn_9_exec fuel' 6 st env
    | 6 =>
      let env := envSet env 25 (UInt64.ofNat 63)
      let (st, _cr) := fn_3 fuel' st (env 25)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 27 (UInt64.ofNat 1)
      let env := envSet env 28 (UInt64.ofNat 63)
      let env := envSet env 29 (UInt64.ofNat 1)
      let env := envSet env 30 (st.load (env 27).toNat (env 28).toNat)
      let env := envSet env 31 (UInt64.ofNat 0)
      let env := envSet env 32 (b2u ((env 30) != (env 31)))
      if u2b (env 32) then fn_9_exec fuel' 7 st env else fn_9_exec fuel' 8 st env
    | 7 =>
      let env := envSet env 34 (UInt64.ofNat 12)
      (st, (env 34))
    | 8 =>
      fn_9_exec fuel' 9 st env
    | 9 =>
      let env := envSet env 37 (UInt64.ofNat 0)
      let env := envSet env 38 (UInt64.ofNat 2)
      let env := envSet env 39 (UInt64.ofNat 1)
      let env := envSet env 40 (st.load (env 37).toNat (env 38).toNat)
      let env := envSet env 41 (UInt64.ofNat 0)
      let env := envSet env 42 (b2u ((env 40) != (env 41)))
      if u2b (env 42) then fn_9_exec fuel' 10 st env else fn_9_exec fuel' 11 st env
    | 10 =>
      let env := envSet env 44 (UInt64.ofNat 13)
      (st, (env 44))
    | 11 =>
      fn_9_exec fuel' 12 st env
    | 12 =>
      let env := envSet env 47 (UInt64.ofNat 63)
      let (st, _cr) := fn_3 fuel' st (env 47)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 49 (UInt64.ofNat 1)
      let env := envSet env 50 (UInt64.ofNat 63)
      let env := envSet env 51 (UInt64.ofNat 1)
      let env := envSet env 52 (st.load (env 49).toNat (env 50).toNat)
      let env := envSet env 53 (UInt64.ofNat 0)
      let env := envSet env 54 (b2u ((env 52) != (env 53)))
      if u2b (env 54) then fn_9_exec fuel' 13 st env else fn_9_exec fuel' 14 st env
    | 13 =>
      let env := envSet env 56 (UInt64.ofNat 14)
      (st, (env 56))
    | 14 =>
      fn_9_exec fuel' 15 st env
    | 15 =>
      let env := envSet env 59 (UInt64.ofNat 0)
      let env := envSet env 60 (UInt64.ofNat 2)
      let env := envSet env 61 (UInt64.ofNat 1)
      let env := envSet env 62 (st.load (env 59).toNat (env 60).toNat)
      let env := envSet env 63 (UInt64.ofNat 0)
      let env := envSet env 64 (b2u ((env 62) != (env 63)))
      if u2b (env 64) then fn_9_exec fuel' 16 st env else fn_9_exec fuel' 17 st env
    | 16 =>
      let env := envSet env 66 (UInt64.ofNat 15)
      (st, (env 66))
    | 17 =>
      fn_9_exec fuel' 18 st env
    | 18 =>
      let env := envSet env 69 (UInt64.ofNat 3)
      let (st, _cr) := fn_7 fuel' st (env 69)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 71 (UInt64.ofNat 1)
      let env := envSet env 72 (UInt64.ofNat 3)
      let env := envSet env 73 (UInt64.ofNat 7)
      let env := envSet env 74 (UInt64.ofNat 1)
      let st := st.store (env 71).toNat (env 72).toNat (env 73)
      let env := envSet env 76 (UInt64.ofNat 3)
      let (st, _cr) := fn_2 fuel' st (env 76)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 78 (UInt64.ofNat 0)
      let env := envSet env 79 (UInt64.ofNat 2)
      let env := envSet env 80 (UInt64.ofNat 1)
      let env := envSet env 81 (st.load (env 78).toNat (env 79).toNat)
      let env := envSet env 82 (UInt64.ofNat 0)
      let env := envSet env 83 (b2u ((env 81) != (env 82)))
      let env := envSet env 84 (UInt64.ofNat 1)
      let env := envSet env 85 (UInt64.ofNat 3)
      let env := envSet env 86 (UInt64.ofNat 1)
      let env := envSet env 87 (st.load (env 84).toNat (env 85).toNat)
      let env := envSet env 88 (UInt64.ofNat 7)
      let env := envSet env 89 (b2u ((env 87) != (env 88)))
      let env := envSet env 90 ((env 83) ||| (env 89))
      if u2b (env 90) then fn_9_exec fuel' 19 st env else fn_9_exec fuel' 20 st env
    | 19 =>
      let env := envSet env 92 (UInt64.ofNat 16)
      (st, (env 92))
    | 20 =>
      fn_9_exec fuel' 21 st env
    | 21 =>
      let env := envSet env 95 (UInt64.ofNat 3)
      let (st, _cr) := fn_3 fuel' st (env 95)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 97 (UInt64.ofNat 0)
      let env := envSet env 98 (UInt64.ofNat 2)
      let env := envSet env 99 (UInt64.ofNat 1)
      let env := envSet env 100 (st.load (env 97).toNat (env 98).toNat)
      let env := envSet env 101 (UInt64.ofNat 0)
      let env := envSet env 102 (b2u ((env 100) != (env 101)))
      let env := envSet env 103 (UInt64.ofNat 1)
      let env := envSet env 104 (UInt64.ofNat 3)
      let env := envSet env 105 (UInt64.ofNat 1)
      let env := envSet env 106 (st.load (env 103).toNat (env 104).toNat)
      let env := envSet env 107 (UInt64.ofNat 7)
      let env := envSet env 108 (b2u ((env 106) != (env 107)))
      let env := envSet env 109 ((env 102) ||| (env 108))
      if u2b (env 109) then fn_9_exec fuel' 22 st env else fn_9_exec fuel' 23 st env
    | 22 =>
      let env := envSet env 111 (UInt64.ofNat 17)
      (st, (env 111))
    | 23 =>
      fn_9_exec fuel' 24 st env
    | 24 =>
      let env := envSet env 114 (UInt64.ofNat 1)
      let (st, _cr) := fn_2 fuel' st (env 114)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 116 (UInt64.ofNat 1)
      let (st, _cr) := fn_2 fuel' st (env 116)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 118 (UInt64.ofNat 1)
      let (st, _cr) := fn_3 fuel' st (env 118)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 120 (UInt64.ofNat 1)
      let env := envSet env 121 (UInt64.ofNat 1)
      let env := envSet env 122 (UInt64.ofNat 1)
      let env := envSet env 123 (st.load (env 120).toNat (env 121).toNat)
      let env := envSet env 124 (UInt64.ofNat 1)
      let env := envSet env 125 (b2u ((env 123) != (env 124)))
      if u2b (env 125) then fn_9_exec fuel' 25 st env else fn_9_exec fuel' 26 st env
    | 25 =>
      let env := envSet env 127 (UInt64.ofNat 18)
      (st, (env 127))
    | 26 =>
      fn_9_exec fuel' 27 st env
    | 27 =>
      let env := envSet env 130 (UInt64.ofNat 0)
      let env := envSet env 131 (UInt64.ofNat 2)
      let env := envSet env 132 (UInt64.ofNat 1)
      let env := envSet env 133 (st.load (env 130).toNat (env 131).toNat)
      let env := envSet env 134 (UInt64.ofNat 1)
      let env := envSet env 135 (b2u ((env 133) != (env 134)))
      if u2b (env 135) then fn_9_exec fuel' 28 st env else fn_9_exec fuel' 29 st env
    | 28 =>
      let env := envSet env 137 (UInt64.ofNat 19)
      (st, (env 137))
    | 29 =>
      fn_9_exec fuel' 30 st env
    | 30 =>
      let env := envSet env 140 (UInt64.ofNat 0)
      (st, (env 140))
    | _ => (st.trap 9, 0)

def fn_9 (fuel : Nat) (st : State) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  fn_9_exec fuel 0 st env

def fn_10_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 1 (UInt64.ofNat 64)
      let (st, _cr) := fn_7 fuel' st (env 1)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 3 (UInt64.ofNat 63)
      let env := envSet env 4 (UInt64.ofNat 100)
      let (st, _cr) := fn_4 fuel' st (env 3) (env 4)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 6 (UInt64.ofNat 2)
      let env := envSet env 7 (UInt64.ofNat 63)
      let env := envSet env 8 (UInt64.ofNat 1)
      let env := envSet env 9 (st.load (env 6).toNat (env 7).toNat)
      let env := envSet env 10 (UInt64.ofNat 105)
      let env := envSet env 11 (b2u ((env 9) != (env 10)))
      if u2b (env 11) then fn_10_exec fuel' 1 st env else fn_10_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 13 (UInt64.ofNat 20)
      (st, (env 13))
    | 2 =>
      fn_10_exec fuel' 3 st env
    | 3 =>
      let env := envSet env 16 (UInt64.ofNat 4)
      let env := envSet env 17 (UInt64.ofNat 63)
      let env := envSet env 18 (UInt64.ofNat 1)
      let env := envSet env 19 (st.load (env 16).toNat (env 17).toNat)
      let env := envSet env 20 (UInt64.ofNat 1)
      let env := envSet env 21 (b2u ((env 19) != (env 20)))
      if u2b (env 21) then fn_10_exec fuel' 4 st env else fn_10_exec fuel' 5 st env
    | 4 =>
      let env := envSet env 23 (UInt64.ofNat 21)
      (st, (env 23))
    | 5 =>
      fn_10_exec fuel' 6 st env
    | 6 =>
      let env := envSet env 26 (UInt64.ofNat 63)
      let env := envSet env 27 (UInt64.ofNat 400)
      let env := envSet env 28 (UInt64.ofNat 0)
      let (st, _cr) := fn_5 fuel' st (env 26) (env 27) (env 28)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 30 (UInt64.ofNat 3)
      let env := envSet env 31 (UInt64.ofNat 63)
      let env := envSet env 32 (UInt64.ofNat 1)
      let env := envSet env 33 (st.load (env 30).toNat (env 31).toNat)
      let env := envSet env 34 (UInt64.ofNat 100)
      let env := envSet env 35 (b2u ((env 33) != (env 34)))
      if u2b (env 35) then fn_10_exec fuel' 7 st env else fn_10_exec fuel' 8 st env
    | 7 =>
      let env := envSet env 37 (UInt64.ofNat 22)
      (st, (env 37))
    | 8 =>
      fn_10_exec fuel' 9 st env
    | 9 =>
      let env := envSet env 40 (UInt64.ofNat 4)
      let env := envSet env 41 (UInt64.ofNat 63)
      let env := envSet env 42 (UInt64.ofNat 1)
      let env := envSet env 43 (st.load (env 40).toNat (env 41).toNat)
      let env := envSet env 44 (UInt64.ofNat 2)
      let env := envSet env 45 (b2u ((env 43) != (env 44)))
      if u2b (env 45) then fn_10_exec fuel' 10 st env else fn_10_exec fuel' 11 st env
    | 10 =>
      let env := envSet env 47 (UInt64.ofNat 23)
      (st, (env 47))
    | 11 =>
      fn_10_exec fuel' 12 st env
    | 12 =>
      let env := envSet env 50 (UInt64.ofNat 63)
      let env := envSet env 51 (UInt64.ofNat 500)
      let env := envSet env 52 (UInt64.ofNat 1)
      let (st, _cr) := fn_5 fuel' st (env 50) (env 51) (env 52)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 54 (UInt64.ofNat 3)
      let env := envSet env 55 (UInt64.ofNat 63)
      let env := envSet env 56 (UInt64.ofNat 1)
      let env := envSet env 57 (st.load (env 54).toNat (env 55).toNat)
      let env := envSet env 58 (UInt64.ofNat 200)
      let env := envSet env 59 (b2u ((env 57) != (env 58)))
      if u2b (env 59) then fn_10_exec fuel' 13 st env else fn_10_exec fuel' 14 st env
    | 13 =>
      let env := envSet env 61 (UInt64.ofNat 24)
      (st, (env 61))
    | 14 =>
      fn_10_exec fuel' 15 st env
    | 15 =>
      let env := envSet env 64 (UInt64.ofNat 4)
      let env := envSet env 65 (UInt64.ofNat 63)
      let env := envSet env 66 (UInt64.ofNat 1)
      let env := envSet env 67 (st.load (env 64).toNat (env 65).toNat)
      let env := envSet env 68 (UInt64.ofNat 1)
      let env := envSet env 69 (b2u ((env 67) != (env 68)))
      if u2b (env 69) then fn_10_exec fuel' 16 st env else fn_10_exec fuel' 17 st env
    | 16 =>
      let env := envSet env 71 (UInt64.ofNat 25)
      (st, (env 71))
    | 17 =>
      fn_10_exec fuel' 18 st env
    | 18 =>
      let env := envSet env 74 (UInt64.ofNat 3)
      let (st, _cr) := fn_7 fuel' st (env 74)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 76 (UInt64.ofNat 3)
      let env := envSet env 77 (UInt64.ofNat 100)
      let (st, _cr) := fn_4 fuel' st (env 76) (env 77)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 79 (UInt64.ofNat 2)
      let env := envSet env 80 (UInt64.ofNat 3)
      let env := envSet env 81 (UInt64.ofNat 1)
      let env := envSet env 82 (st.load (env 79).toNat (env 80).toNat)
      let env := envSet env 83 (UInt64.ofNat 0)
      let env := envSet env 84 (b2u ((env 82) != (env 83)))
      if u2b (env 84) then fn_10_exec fuel' 19 st env else fn_10_exec fuel' 20 st env
    | 19 =>
      let env := envSet env 86 (UInt64.ofNat 26)
      (st, (env 86))
    | 20 =>
      fn_10_exec fuel' 21 st env
    | 21 =>
      let env := envSet env 89 (UInt64.ofNat 3)
      let env := envSet env 90 (UInt64.ofNat 400)
      let env := envSet env 91 (UInt64.ofNat 0)
      let (st, _cr) := fn_5 fuel' st (env 89) (env 90) (env 91)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 93 (UInt64.ofNat 3)
      let env := envSet env 94 (UInt64.ofNat 3)
      let env := envSet env 95 (UInt64.ofNat 1)
      let env := envSet env 96 (st.load (env 93).toNat (env 94).toNat)
      let env := envSet env 97 (UInt64.ofNat 0)
      let env := envSet env 98 (b2u ((env 96) != (env 97)))
      if u2b (env 98) then fn_10_exec fuel' 22 st env else fn_10_exec fuel' 23 st env
    | 22 =>
      let env := envSet env 100 (UInt64.ofNat 27)
      (st, (env 100))
    | 23 =>
      fn_10_exec fuel' 24 st env
    | 24 =>
      let env := envSet env 103 (UInt64.ofNat 0)
      (st, (env 103))
    | _ => (st.trap 9, 0)

def fn_10 (fuel : Nat) (st : State) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  fn_10_exec fuel 0 st env

def fn_11_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let env := envSet env 1 (UInt64.ofNat 0)
      let (st, _cr) := fn_7 fuel' st (env 1)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 3 (UInt64.ofNat 10)
      let (st, cr) := fn_6 fuel' st (env 3)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 5 cr
      let env := envSet env 6 (UInt64.ofNat 0)
      let env := envSet env 7 (b2u ((env 5) != (env 6)))
      if u2b (env 7) then fn_11_exec fuel' 1 st env else fn_11_exec fuel' 2 st env
    | 1 =>
      let env := envSet env 9 (UInt64.ofNat 30)
      (st, (env 9))
    | 2 =>
      fn_11_exec fuel' 3 st env
    | 3 =>
      let env := envSet env 12 (UInt64.ofNat 64)
      let (st, _cr) := fn_7 fuel' st (env 12)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 14 (UInt64.ofNat 0)
      let env := envSet env 15 (UInt64.ofNat 1)
      let env := envSet env 16 (UInt64.ofNat 63)
      let env := envSet env 17 (UInt64.ofNat 1)
      let st := st.store (env 14).toNat (env 15).toNat (env 16)
      let env := envSet env 19 (UInt64.ofNat 2)
      let env := envSet env 20 (UInt64.ofNat 63)
      let env := envSet env 21 (UInt64.ofNat 10)
      let env := envSet env 22 (UInt64.ofNat 1)
      let st := st.store (env 19).toNat (env 20).toNat (env 21)
      let env := envSet env 24 (UInt64.ofNat 10)
      let (st, cr) := fn_6 fuel' st (env 24)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 26 cr
      let env := envSet env 27 (UInt64.ofNat 63)
      let env := envSet env 28 (b2u ((env 26) != (env 27)))
      if u2b (env 28) then fn_11_exec fuel' 4 st env else fn_11_exec fuel' 5 st env
    | 4 =>
      let env := envSet env 30 (UInt64.ofNat 31)
      (st, (env 30))
    | 5 =>
      fn_11_exec fuel' 6 st env
    | 6 =>
      let env := envSet env 33 (UInt64.ofNat 3)
      let (st, _cr) := fn_7 fuel' st (env 33)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 35 (UInt64.ofNat 3)
      let env := envSet env 36 (UInt64.ofNat 0)
      let env := envSet env 37 (UInt64.ofNat 900)
      let env := envSet env 38 (UInt64.ofNat 1)
      let st := st.store (env 35).toNat (env 36).toNat (env 37)
      let env := envSet env 40 (UInt64.ofNat 3)
      let env := envSet env 41 (UInt64.ofNat 1)
      let env := envSet env 42 (UInt64.ofNat 200)
      let env := envSet env 43 (UInt64.ofNat 1)
      let st := st.store (env 40).toNat (env 41).toNat (env 42)
      let env := envSet env 45 (UInt64.ofNat 3)
      let env := envSet env 46 (UInt64.ofNat 2)
      let env := envSet env 47 (UInt64.ofNat 600)
      let env := envSet env 48 (UInt64.ofNat 1)
      let st := st.store (env 45).toNat (env 46).toNat (env 47)
      let env := envSet env 50 (UInt64.ofNat 50)
      let (st, cr) := fn_6 fuel' st (env 50)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 52 cr
      let env := envSet env 53 (UInt64.ofNat 1)
      let env := envSet env 54 (b2u ((env 52) != (env 53)))
      if u2b (env 54) then fn_11_exec fuel' 7 st env else fn_11_exec fuel' 8 st env
    | 7 =>
      let env := envSet env 56 (UInt64.ofNat 32)
      (st, (env 56))
    | 8 =>
      fn_11_exec fuel' 9 st env
    | 9 =>
      let env := envSet env 59 (UInt64.ofNat 0)
      let env := envSet env 60 (UInt64.ofNat 1)
      let env := envSet env 61 (UInt64.ofNat 1)
      let env := envSet env 62 (st.load (env 59).toNat (env 60).toNat)
      let env := envSet env 63 (UInt64.ofNat 2)
      let env := envSet env 64 (b2u ((env 62) != (env 63)))
      if u2b (env 64) then fn_11_exec fuel' 10 st env else fn_11_exec fuel' 11 st env
    | 10 =>
      let env := envSet env 66 (UInt64.ofNat 33)
      (st, (env 66))
    | 11 =>
      fn_11_exec fuel' 12 st env
    | 12 =>
      let env := envSet env 69 (UInt64.ofNat 3)
      let env := envSet env 70 (UInt64.ofNat 0)
      let env := envSet env 71 (UInt64.ofNat 300)
      let env := envSet env 72 (UInt64.ofNat 1)
      let st := st.store (env 69).toNat (env 70).toNat (env 71)
      let env := envSet env 74 (UInt64.ofNat 3)
      let env := envSet env 75 (UInt64.ofNat 1)
      let env := envSet env 76 (UInt64.ofNat 300)
      let env := envSet env 77 (UInt64.ofNat 1)
      let st := st.store (env 74).toNat (env 75).toNat (env 76)
      let env := envSet env 79 (UInt64.ofNat 3)
      let env := envSet env 80 (UInt64.ofNat 2)
      let env := envSet env 81 (UInt64.ofNat 300)
      let env := envSet env 82 (UInt64.ofNat 1)
      let st := st.store (env 79).toNat (env 80).toNat (env 81)
      let env := envSet env 84 (UInt64.ofNat 0)
      let env := envSet env 85 (UInt64.ofNat 1)
      let env := envSet env 86 (UInt64.ofNat 0)
      let env := envSet env 87 (UInt64.ofNat 1)
      let st := st.store (env 84).toNat (env 85).toNat (env 86)
      let env := envSet env 89 (UInt64.ofNat 50)
      let (st, cr) := fn_6 fuel' st (env 89)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 91 cr
      let env := envSet env 92 (UInt64.ofNat 0)
      let env := envSet env 93 (b2u ((env 91) != (env 92)))
      if u2b (env 93) then fn_11_exec fuel' 13 st env else fn_11_exec fuel' 14 st env
    | 13 =>
      let env := envSet env 95 (UInt64.ofNat 34)
      (st, (env 95))
    | 14 =>
      fn_11_exec fuel' 15 st env
    | 15 =>
      let env := envSet env 98 (UInt64.ofNat 50)
      let (st, cr) := fn_6 fuel' st (env 98)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 100 cr
      let env := envSet env 101 (UInt64.ofNat 1)
      let env := envSet env 102 (b2u ((env 100) != (env 101)))
      if u2b (env 102) then fn_11_exec fuel' 16 st env else fn_11_exec fuel' 17 st env
    | 16 =>
      let env := envSet env 104 (UInt64.ofNat 35)
      (st, (env 104))
    | 17 =>
      fn_11_exec fuel' 18 st env
    | 18 =>
      let env := envSet env 107 (UInt64.ofNat 50)
      let (st, cr) := fn_6 fuel' st (env 107)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 109 cr
      let env := envSet env 110 (UInt64.ofNat 2)
      let env := envSet env 111 (b2u ((env 109) != (env 110)))
      if u2b (env 111) then fn_11_exec fuel' 19 st env else fn_11_exec fuel' 20 st env
    | 19 =>
      let env := envSet env 113 (UInt64.ofNat 36)
      (st, (env 113))
    | 20 =>
      fn_11_exec fuel' 21 st env
    | 21 =>
      let env := envSet env 116 (UInt64.ofNat 2)
      let env := envSet env 117 (UInt64.ofNat 0)
      let env := envSet env 118 (UInt64.ofNat 55)
      let env := envSet env 119 (UInt64.ofNat 1)
      let st := st.store (env 116).toNat (env 117).toNat (env 118)
      let env := envSet env 121 (UInt64.ofNat 2)
      let env := envSet env 122 (UInt64.ofNat 1)
      let env := envSet env 123 (UInt64.ofNat 50)
      let env := envSet env 124 (UInt64.ofNat 1)
      let st := st.store (env 121).toNat (env 122).toNat (env 123)
      let env := envSet env 126 (UInt64.ofNat 2)
      let env := envSet env 127 (UInt64.ofNat 2)
      let env := envSet env 128 (UInt64.ofNat 60)
      let env := envSet env 129 (UInt64.ofNat 1)
      let st := st.store (env 126).toNat (env 127).toNat (env 128)
      let env := envSet env 131 (UInt64.ofNat 0)
      let env := envSet env 132 (UInt64.ofNat 1)
      let env := envSet env 133 (UInt64.ofNat 0)
      let env := envSet env 134 (UInt64.ofNat 1)
      let st := st.store (env 131).toNat (env 132).toNat (env 133)
      let env := envSet env 136 (UInt64.ofNat 50)
      let (st, cr) := fn_6 fuel' st (env 136)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 138 cr
      let env := envSet env 139 (UInt64.ofNat 1)
      let env := envSet env 140 (b2u ((env 138) != (env 139)))
      if u2b (env 140) then fn_11_exec fuel' 22 st env else fn_11_exec fuel' 23 st env
    | 22 =>
      let env := envSet env 142 (UInt64.ofNat 37)
      (st, (env 142))
    | 23 =>
      fn_11_exec fuel' 24 st env
    | 24 =>
      let env := envSet env 145 (UInt64.ofNat 2)
      let env := envSet env 146 (UInt64.ofNat 0)
      let env := envSet env 147 (UInt64.ofNat 80)
      let env := envSet env 148 (UInt64.ofNat 1)
      let st := st.store (env 145).toNat (env 146).toNat (env 147)
      let env := envSet env 150 (UInt64.ofNat 2)
      let env := envSet env 151 (UInt64.ofNat 1)
      let env := envSet env 152 (UInt64.ofNat 80)
      let env := envSet env 153 (UInt64.ofNat 1)
      let st := st.store (env 150).toNat (env 151).toNat (env 152)
      let env := envSet env 155 (UInt64.ofNat 2)
      let env := envSet env 156 (UInt64.ofNat 2)
      let env := envSet env 157 (UInt64.ofNat 80)
      let env := envSet env 158 (UInt64.ofNat 1)
      let st := st.store (env 155).toNat (env 156).toNat (env 157)
      let env := envSet env 160 (UInt64.ofNat 2)
      let env := envSet env 161 (UInt64.ofNat 3)
      let env := envSet env 162 (UInt64.ofNat 99)
      let env := envSet env 163 (UInt64.ofNat 1)
      let st := st.store (env 160).toNat (env 161).toNat (env 162)
      let env := envSet env 165 (UInt64.ofNat 0)
      let env := envSet env 166 (UInt64.ofNat 1)
      let env := envSet env 167 (UInt64.ofNat 2)
      let env := envSet env 168 (UInt64.ofNat 1)
      let st := st.store (env 165).toNat (env 166).toNat (env 167)
      let env := envSet env 170 (UInt64.ofNat 50)
      let (st, cr) := fn_6 fuel' st (env 170)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 172 cr
      let env := envSet env 173 (UInt64.ofNat 2)
      let env := envSet env 174 (b2u ((env 172) != (env 173)))
      if u2b (env 174) then fn_11_exec fuel' 25 st env else fn_11_exec fuel' 26 st env
    | 25 =>
      let env := envSet env 176 (UInt64.ofNat 38)
      (st, (env 176))
    | 26 =>
      fn_11_exec fuel' 27 st env
    | 27 =>
      let env := envSet env 179 (UInt64.ofNat 2)
      let env := envSet env 180 (UInt64.ofNat 0)
      let env := envSet env 181 (UInt64.ofNat 1)
      let env := envSet env 182 (st.load (env 179).toNat (env 180).toNat)
      let env := envSet env 183 (UInt64.ofNat 0)
      let env := envSet env 184 (b2u ((env 182) != (env 183)))
      let env := envSet env 185 (UInt64.ofNat 2)
      let env := envSet env 186 (UInt64.ofNat 1)
      let env := envSet env 187 (UInt64.ofNat 1)
      let env := envSet env 188 (st.load (env 185).toNat (env 186).toNat)
      let env := envSet env 189 (UInt64.ofNat 0)
      let env := envSet env 190 (b2u ((env 188) != (env 189)))
      let env := envSet env 191 (UInt64.ofNat 2)
      let env := envSet env 192 (UInt64.ofNat 2)
      let env := envSet env 193 (UInt64.ofNat 1)
      let env := envSet env 194 (st.load (env 191).toNat (env 192).toNat)
      let env := envSet env 195 (UInt64.ofNat 0)
      let env := envSet env 196 (b2u ((env 194) != (env 195)))
      let env := envSet env 197 (UInt64.ofNat 2)
      let env := envSet env 198 (UInt64.ofNat 3)
      let env := envSet env 199 (UInt64.ofNat 1)
      let env := envSet env 200 (st.load (env 197).toNat (env 198).toNat)
      let env := envSet env 201 (UInt64.ofNat 99)
      let env := envSet env 202 (b2u ((env 200) != (env 201)))
      let env := envSet env 203 ((env 196) ||| (env 202))
      let env := envSet env 204 ((env 190) ||| (env 203))
      let env := envSet env 205 ((env 184) ||| (env 204))
      if u2b (env 205) then fn_11_exec fuel' 28 st env else fn_11_exec fuel' 29 st env
    | 28 =>
      let env := envSet env 207 (UInt64.ofNat 39)
      (st, (env 207))
    | 29 =>
      fn_11_exec fuel' 30 st env
    | 30 =>
      let env := envSet env 210 (UInt64.ofNat 0)
      let env := envSet env 211 (UInt64.ofNat 1)
      let env := envSet env 212 (UInt64.ofNat 1)
      let env := envSet env 213 (st.load (env 210).toNat (env 211).toNat)
      let env := envSet env 214 (UInt64.ofNat 0)
      let env := envSet env 215 (b2u ((env 213) != (env 214)))
      if u2b (env 215) then fn_11_exec fuel' 31 st env else fn_11_exec fuel' 32 st env
    | 31 =>
      let env := envSet env 217 (UInt64.ofNat 40)
      (st, (env 217))
    | 32 =>
      fn_11_exec fuel' 33 st env
    | 33 =>
      let env := envSet env 220 (UInt64.ofNat 2)
      let (st, _cr) := fn_7 fuel' st (env 220)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 222 (UInt64.ofNat 3)
      let env := envSet env 223 (UInt64.ofNat 0)
      let env := envSet env 224 (UInt64.ofNat 18446744073709551614)
      let env := envSet env 225 (UInt64.ofNat 1)
      let st := st.store (env 222).toNat (env 223).toNat (env 224)
      let env := envSet env 227 (UInt64.ofNat 2)
      let env := envSet env 228 (UInt64.ofNat 1)
      let env := envSet env 229 (UInt64.ofNat 99)
      let env := envSet env 230 (UInt64.ofNat 1)
      let st := st.store (env 227).toNat (env 228).toNat (env 229)
      let env := envSet env 232 (UInt64.ofNat 0)
      let env := envSet env 233 (UInt64.ofNat 1)
      let env := envSet env 234 (UInt64.ofNat 1)
      let env := envSet env 235 (UInt64.ofNat 1)
      let st := st.store (env 232).toNat (env 233).toNat (env 234)
      let env := envSet env 237 (UInt64.ofNat 10)
      let (st, cr) := fn_6 fuel' st (env 237)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 239 cr
      let env := envSet env 240 (UInt64.ofNat 0)
      let env := envSet env 241 (b2u ((env 239) != (env 240)))
      if u2b (env 241) then fn_11_exec fuel' 34 st env else fn_11_exec fuel' 35 st env
    | 34 =>
      let env := envSet env 243 (UInt64.ofNat 41)
      (st, (env 243))
    | 35 =>
      fn_11_exec fuel' 36 st env
    | 36 =>
      let env := envSet env 246 (UInt64.ofNat 64)
      let (st, _cr) := fn_7 fuel' st (env 246)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 248 (UInt64.ofNat 0)
      let bp_0 := (env 248)
      let env := envSet env 250 bp_0
      fn_11_exec fuel' 37 st env
    | 37 =>
      let env := envSet env 251 (UInt64.ofNat 64)
      let env := envSet env 252 (b2u ((env 250) < (env 251)))
      if u2b (env 252) then fn_11_exec fuel' 38 st env else fn_11_exec fuel' 39 st env
    | 38 =>
      let env := envSet env 254 (UInt64.ofNat 2)
      let env := envSet env 255 (UInt64.ofNat 99)
      let env := envSet env 256 (UInt64.ofNat 1)
      let st := st.store (env 254).toNat (env 250).toNat (env 255)
      let bp_0 := (env 250)
      let env := envSet env 265 bp_0
      fn_11_exec fuel' 40 st env
    | 39 =>
      let env := envSet env 259 (UInt64.ofNat 10)
      let (st, cr) := fn_6 fuel' st (env 259)
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 261 cr
      let env := envSet env 262 (UInt64.ofNat 0)
      let env := envSet env 263 (b2u ((env 261) != (env 262)))
      if u2b (env 263) then fn_11_exec fuel' 41 st env else fn_11_exec fuel' 42 st env
    | 40 =>
      let env := envSet env 266 (UInt64.ofNat 1)
      let env := envSet env 267 ((env 265) + (env 266))
      let bp_0 := (env 267)
      let env := envSet env 250 bp_0
      fn_11_exec fuel' 37 st env
    | 41 =>
      let env := envSet env 269 (UInt64.ofNat 42)
      (st, (env 269))
    | 42 =>
      fn_11_exec fuel' 43 st env
    | 43 =>
      let env := envSet env 272 (UInt64.ofNat 2)
      let env := envSet env 273 (UInt64.ofNat 63)
      let env := envSet env 274 (UInt64.ofNat 1)
      let env := envSet env 275 (st.load (env 272).toNat (env 273).toNat)
      let env := envSet env 276 (UInt64.ofNat 0)
      let env := envSet env 277 (b2u ((env 275) != (env 276)))
      if u2b (env 277) then fn_11_exec fuel' 44 st env else fn_11_exec fuel' 45 st env
    | 44 =>
      let env := envSet env 279 (UInt64.ofNat 43)
      (st, (env 279))
    | 45 =>
      fn_11_exec fuel' 46 st env
    | 46 =>
      let env := envSet env 282 (UInt64.ofNat 0)
      (st, (env 282))
    | _ => (st.trap 9, 0)

def fn_11 (fuel : Nat) (st : State) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  fn_11_exec fuel 0 st env

def fn_12_exec (fuel : Nat) (blk : Nat) (st : State) (env : Nat -> UInt64) : State × UInt64 :=
  match fuel with
  | 0 => (st.trap 4, 0)
  | fuel' + 1 =>
    match blk with
    | 0 =>
      let (st, cr) := fn_8 fuel' st
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 2 cr
      let env := envSet env 3 (UInt64.ofNat 0)
      let env := envSet env 4 (b2u ((env 2) != (env 3)))
      if u2b (env 4) then fn_12_exec fuel' 1 st env else fn_12_exec fuel' 2 st env
    | 1 =>
      (st, (env 2))
    | 2 =>
      let bp_0 := (env 2)
      let env := envSet env 8 bp_0
      fn_12_exec fuel' 3 st env
    | 3 =>
      let (st, cr) := fn_9 fuel' st
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 10 cr
      let env := envSet env 11 (UInt64.ofNat 0)
      let env := envSet env 12 (b2u ((env 10) != (env 11)))
      if u2b (env 12) then fn_12_exec fuel' 4 st env else fn_12_exec fuel' 5 st env
    | 4 =>
      (st, (env 10))
    | 5 =>
      let bp_0 := (env 10)
      let env := envSet env 16 bp_0
      fn_12_exec fuel' 6 st env
    | 6 =>
      let (st, cr) := fn_10 fuel' st
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 18 cr
      let env := envSet env 19 (UInt64.ofNat 0)
      let env := envSet env 20 (b2u ((env 18) != (env 19)))
      if u2b (env 20) then fn_12_exec fuel' 7 st env else fn_12_exec fuel' 8 st env
    | 7 =>
      (st, (env 18))
    | 8 =>
      let bp_0 := (env 18)
      let env := envSet env 24 bp_0
      fn_12_exec fuel' 9 st env
    | 9 =>
      let (st, cr) := fn_11 fuel' st
      if st.trapped != 0 then (st, 0) else
      let env := envSet env 26 cr
      let env := envSet env 27 (UInt64.ofNat 0)
      let env := envSet env 28 (b2u ((env 26) != (env 27)))
      if u2b (env 28) then fn_12_exec fuel' 10 st env else fn_12_exec fuel' 11 st env
    | 10 =>
      (st, (env 26))
    | 11 =>
      let bp_0 := (env 26)
      let env := envSet env 32 bp_0
      fn_12_exec fuel' 12 st env
    | 12 =>
      let env := envSet env 33 (UInt64.ofNat 0)
      (st, (env 33))
    | _ => (st.trap 9, 0)

def fn_12 (fuel : Nat) (st : State) : State × UInt64 :=
  let env : Nat -> UInt64 := fun _ => 0
  fn_12_exec fuel 0 st env


end ExitPoolCoreLifted

namespace ExitPoolCoreLifted

theorem omir_identity_bound :
    omirSha256 = "23f2f03afed540f668746ffba367ccc3385c09a130e896282f6e823b575ed620" := rfl

-- Theorem 1: Lifted OSC1IR pc_cost (fn_0) computes exact weighted telemetry cost with zero traps.
theorem pc_cost_exact (st : State) (act lat errs : UInt64) :
    (fn_0 8 st act lat errs).1 = st ∧
    (fn_0 8 st act lat errs).2 = act * UInt64.ofNat 1000 + lat + errs * UInt64.ofNat 5000 := by
  simp [fn_0, fn_0_exec, envSet]

-- Theorem 2: Lifted OSC1IR pc_admit (fn_1) enforces strict backpressure boundary active < cap.
theorem pc_admit_exact_boundary (st : State) (active cap : UInt64) :
    (fn_1 8 st active cap).1 = st ∧
    (fn_1 8 st active cap).2 = if active < cap then 1 else 0 := by
  simp only [fn_1, fn_1_exec, envSet, b2u, u2b]
  by_cases h : active < cap <;> simp [h]

-- Theorem 3: Lifted OSC1IR pc_inc_active (fn_2) is trap-free and exact for all valid pool sizes <= 64.
theorem pc_inc_active_safe_and_exact (st : State) (bi : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_2 8 st bi).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_2 8 st bi).1.mem 1 bi.toNat = st.mem 1 bi.toNat + 1 ∧
      (fn_2 8 st bi).1.mem 0 2 = st.mem 0 2 + 1) ∧
    (¬ bi < st.mem 0 0 → (fn_2 8 st bi).1 = st) := by
  simp only [fn_2, fn_2_exec, envSet, State.load, State.store, globLen, b2u, u2b]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    simp [h, hnot]
  · simp [h]

-- Theorem 4: Lifted OSC1IR pc_dec_active (fn_3) is trap-free and saturates cleanly at 0 (zero underflow).
theorem pc_dec_active_saturating_no_underflow (st : State) (bi : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_3 16 st bi).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_3 16 st bi).1.mem 1 bi.toNat =
        if st.mem 1 bi.toNat > 0 then st.mem 1 bi.toNat - 1 else 0) ∧
    (¬ bi < st.mem 0 0 → (fn_3 16 st bi).1 = st) := by
  simp only [fn_3, fn_3_exec, envSet, State.load, State.store, globLen, b2u, u2b]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    by_cases hv : (0 : UInt64) < st.mem 1 bi.toNat
    · by_cases hg : (0 : UInt64) < st.mem 0 2 <;> simp [h, hnot, hv, hg]
    · have hz : st.mem 1 bi.toNat = 0 := by
        have hle : st.mem 1 bi.toNat ≤ 0 := UInt64.not_lt.mp hv
        exact UInt64.le_antisymm hle UInt64.zero_le
      by_cases hg : (0 : UInt64) < st.mem 0 2 <;> simp [h, hnot, hg, hz]
  · simp [h]

-- Theorem 5: Lifted OSC1IR pc_mark_down (fn_4) sets exact 5s backoff and increments error streak, trap-free.
theorem pc_mark_down_exact_backoff (st : State) (bi now : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_4 16 st bi now).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_4 16 st bi now).1.mem 2 bi.toNat = now + 5 ∧
      (fn_4 16 st bi now).1.mem 4 bi.toNat = st.mem 4 bi.toNat + 1) ∧
    (¬ bi < st.mem 0 0 → (fn_4 16 st bi now).1 = st) := by
  simp only [fn_4, fn_4_exec, envSet, State.load, State.store, globLen, b2u, u2b]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    simp [h, hnot]
  · simp [h]

-- Theorem 6: Lifted OSC1IR pc_record_sample (fn_5) updates EWMA latency and decays/bumps error streak, trap-free.
theorem pc_record_sample_ewma_exact (st : State) (bi lat_us ok : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_5 16 st bi lat_us ok).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_5 16 st bi lat_us ok).1.mem 3 bi.toNat =
        (st.mem 3 bi.toNat * 3 + lat_us) / 4 ∧
      (fn_5 16 st bi lat_us ok).1.mem 4 bi.toNat =
        if ok = 1 then st.mem 4 bi.toNat / 2 else st.mem 4 bi.toNat + 1) ∧
    (¬ bi < st.mem 0 0 → (fn_5 16 st bi lat_us ok).1 = st) := by
  simp only [fn_5, fn_5_exec, envSet, State.load, State.store, globLen, b2u, u2b, udiv]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    by_cases hok : ok = 1 <;> simp [h, hnot, hok]
  · simp [h]

-- Theorem 7: Lifted OSC1IR pc_pick (fn_6) on empty pool returns 0 with zero trap.
theorem pc_pick_empty_safe (st : State) (now : UInt64) (h0 : st.mem 0 0 = 0) :
    (fn_6 32 st now).1 = st ∧ (fn_6 32 st now).2 = 0 := by
  simp [fn_6, fn_6_exec, envSet, State.load, b2u, u2b, h0]

-- Theorem 8: Lifted OSC1IR pc_pick (fn_6) closed-loop telemetry preference & lossless all-down recovery.
theorem pc_pick_telemetry_and_failover :
    let st0 : State := { mem := fun g i =>
      if g = 0 ∧ i = 0 then 3
      else if g = 3 ∧ i = 0 then 900
      else if g = 3 ∧ i = 1 then 200
      else if g = 3 ∧ i = 2 then 600
      else 0 }
    let r1 := fn_6 128 st0 50
    let stDown : State := { mem := fun g i =>
      if g = 0 ∧ i = 0 then 3
      else if g = 0 ∧ i = 1 then 2
      else if g = 2 ∧ i < 3 then 80
      else 0 }
    let r2 := fn_6 128 stDown 50
    r1.1.trapped = 0 ∧ r1.2 = 1 ∧
    r2.1.trapped = 0 ∧ r2.2 = 2 ∧
    r2.1.mem 2 0 = 0 ∧ r2.1.mem 2 1 = 0 ∧ r2.1.mem 2 2 = 0 := by
  decide

-- Broken-model negative controls (non-vacuity proofs: deliberately defective models are refuted by Lean 4)
def broken_admit_le (active cap : UInt64) : UInt64 := if active ≤ cap then 1 else 0
def broken_dec_wrap (v : UInt64) : UInt64 := v - 1

theorem neg_control_broken_admit_refuted :
    ∃ active cap : UInt64, broken_admit_le active cap ≠ (if active < cap then 1 else 0) :=
  ⟨1, 1, by decide⟩

theorem neg_control_broken_dec_underflows :
    broken_dec_wrap 0 ≠ 0 := by decide

#print axioms omir_identity_bound
#print axioms pc_cost_exact
#print axioms pc_admit_exact_boundary
#print axioms pc_inc_active_safe_and_exact
#print axioms pc_dec_active_saturating_no_underflow
#print axioms pc_mark_down_exact_backoff
#print axioms pc_record_sample_ewma_exact
#print axioms pc_pick_empty_safe
#print axioms pc_pick_telemetry_and_failover
#print axioms neg_control_broken_admit_refuted
#print axioms neg_control_broken_dec_underflows

end ExitPoolCoreLifted
