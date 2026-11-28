import Memento

/-!
# Executable reference model

Reads a script of filter operations on standard input and prints what the
verified model answers, including dumps of the canonical table. The Rust test
`tests/lean_conformance.rs` replays the same scripts on the real filter and
requires identical output.

Script format (one command per line):

```
P <r> <f> <q> <seed> <cap>   parameters; must come first
I <key>                      insert
D <key>                      remove            -> "D 0|1"
E                            expand            -> "E 0|1"
Q <key>                      point query       -> "Q 0|1"
R <lo> <hi>                  range query       -> "R 0|1"
T                            dump the table    -> "T q=.. occ=.. ends=.. slots=.."
```

Everything that answers a query or builds a table is a definition from
`Memento.Filter`, i.e. exactly what the theorems are about. Only the concrete
hash function, parsing and printing live here.
-/

open Memento

/-- The 64-bit finalizer of MurmurHash3, as used by the Rust implementation. -/
def mix64 (x : UInt64) : UInt64 :=
  let x := x ^^^ (x >>> 33)
  let x := x * 0xff51afd7ed558ccd
  let x := x ^^^ (x >>> 33)
  let x := x * 0xc4ceb9fe1a85ec53
  x ^^^ (x >>> 33)

def mkParams (r f : Nat) (seed : UInt64) : Params :=
  { r := r, f := f, h := fun p => (mix64 (UInt64.ofNat p ^^^ seed)).toNat }

def positions (bs : List Bool) : List Nat :=
  (bs.zipIdx.filter fun x => x.1).map fun x => x.2

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def csv (xs : List String) : String := ",".intercalate xs

def dumpTable (q : Nat) (T : Table) : String :=
  s!"T q={q} occ={csv ((positions T.occ).map toString)} " ++
    s!"ends={csv ((positions T.ends).map toString)} slots={csv (T.slots.map hex)}"

def bit (b : Bool) : String := if b then "1" else "0"

structure Sim where
  P : Params
  cap : Nat
  s : State
  /-- the canonical table of `s`, computed on demand -/
  T : Option Table

def Sim.table (m : Sim) : Table × Sim :=
  match m.T with
  | some T => (T, m)
  | none =>
    let T := Memento.table m.P m.s
    (T, { m with T := some T })

partial def loop (stdin stdout : IO.FS.Stream) (m : Sim) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  match (line.trimAscii.toString.splitOn " ") with
  | ["I", k] =>
    loop stdin stdout { m with s := m.s.insert m.P k.toNat!, T := none }
  | ["D", k] =>
    let s' := m.s.remove m.P k.toNat!
    stdout.putStrLn s!"D {bit (s'.entries.length < m.s.entries.length)}"
    loop stdin stdout { m with s := s', T := none }
  | ["E"] =>
    if m.s.canExpand then
      stdout.putStrLn "E 1"
      loop stdin stdout { m with s := m.s.expand, T := none }
    else
      stdout.putStrLn "E 0"
      loop stdin stdout m
  | ["Q", k] =>
    let (T, m) := m.table
    let k := k.toNat!
    let R := 2 ^ m.P.r
    stdout.putStrLn s!"Q {bit (physProbe m.P m.s.q T (k / R) (k % R) (k % R))}"
    loop stdin stdout m
  | ["R", lo, hi] =>
    let (T, m) := m.table
    let ans := queryCappedOn m.P m.cap m.s.q (!m.s.entries.isEmpty) T lo.toNat! hi.toNat!
    stdout.putStrLn s!"R {bit ans}"
    loop stdin stdout m
  | ["T"] =>
    let (T, m) := m.table
    stdout.putStrLn (dumpTable m.s.q T)
    loop stdin stdout m
  | _ => loop stdin stdout m

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let header ← stdin.getLine
  match (header.trimAscii.toString.splitOn " ") with
  | ["P", r, f, q, seed, cap] =>
    let P := mkParams r.toNat! f.toNat! (UInt64.ofNat seed.toNat!)
    loop stdin stdout { P := P, cap := cap.toNat!, s := ⟨q.toNat!, []⟩, T := none }
    return 0
  | _ =>
    IO.eprintln "expected header: P <r> <f> <q> <seed> <cap>"
    return 1
