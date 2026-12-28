import Driver.Qpy

namespace LLVQM.CLI.Qpy
open Lean

structure Config where
  n : Nat
  privateCount : Nat
  outputs : Nat
  metadata : Json
  variables : Nat := 0
  declarations : ByteArray := .empty
  captures : ByteArray := .empty
  deriving Inhabited

def Config.m (cfg : Config) := cfg.privateCount + cfg.outputs

structure Packet where
  count : Nat := 0
  data : ByteArray := .empty
  deriving Inhabited

private def register (kind name : String) (start n : Nat) : ByteArray := Id.run do
  let mut data := kind.toUTF8 ++ byte 1 ++ pack 4 n ++ pack 2 name.length ++ byte 1 ++ name.toUTF8
  for i in [:n] do data := data ++ pack 8 (start+i)
  return data

def Config.circuit (cfg : Config) (p : Packet) (nested := false) : ByteArray := Id.run do
  let name := "llvqm".toUTF8
  let info := if nested then "{}".toUTF8 else cfg.metadata.compress.toUTF8
  let mut regs := #[]
  if cfg.n != 0 then regs := regs.push (register "q" "q" 0 cfg.n)
  if cfg.privateCount != 0 then regs := regs.push (register "c" Qasm.temporary 0 cfg.privateCount)
  if cfg.outputs != 0 then regs := regs.push (register "c" Qasm.output cfg.privateCount cfg.outputs)
  let header := pack 2 name.size ++ "f".toUTF8 ++ pack 2 8 ++ pack 4 cfg.n ++ pack 4 cfg.m ++
    pack 8 info.size ++ pack 4 regs.size ++ pack 8 p.count ++ pack 4 cfg.variables
  let decl := if nested then cfg.captures else cfg.declarations
  let start := regs.foldl (· ++ ·) (header ++ name ++ pack 8 0 ++ info)
  let layout := byte 0 ++ pack 12 (2^96-1) ++ pack 8 0
  return start ++ decl ++ pack 8 0 ++ p.data ++ pack 2 0 ++ layout

inductive Test where
  | always
  | bit (i : Nat)
  | predicate (data : ByteArray)

def Packet.add (p : Packet) (name : String) (qs cs : Array Nat := #[])
    (params : Array ByteArray := #[]) (ctrl := 0) (test : Test := .always) : Packet := Id.run do
  let (tag,reg,val,expr) := match test with
    | .always => (0, ByteArray.empty, 0, ByteArray.empty)
    | .bit i => (1,byte 0 ++ (toString i).toUTF8,1,ByteArray.empty)
    | .predicate data => (2,ByteArray.empty,0,typed "x" data)
  let header := pack 2 name.length ++ pack 2 0 ++ pack 2 params.size ++ pack 4 qs.size ++ pack 4 cs.size ++
    byte tag ++ pack 2 reg.size ++ pack 8 val ++ pack 4 ctrl ++ pack 4 (2^ctrl-1)
  let mut data := p.data ++ header ++ name.toUTF8 ++ reg ++ expr
  for q in qs do data := data ++ "q".toUTF8 ++ pack 4 q
  for c in cs do data := data ++ "c".toUTF8 ++ pack 4 c
  for v in params do data := data ++ v
  return {count := p.count+1, data}

def clbit (i : Nat) := "xbC".toUTF8 ++ pack 4 i
def vref (i width : Nat) := "x".toUTF8 ++ typeBytes width ++ "U".toUTF8 ++ pack 2 i
def boolean (b : Bool) := "vbb".toUTF8 ++ byte (if b then 1 else 0)
def natural (n : Nat) : ByteArray :=
  let size := if n == 0 then 0 else (n.log2 + 1)/8+1
  "v".toUTF8 ++ typeBytes 64 ++ "i".toUTF8 ++ byte size ++ pack size n

def Packet.store (p : Packet) (dest value : ByteArray) :=
  p.add "Store" #[] #[] #[typed "x" dest,typed "x" value]

def Packet.nested (p : Packet) (cfg : Config) (test : Test) (body : Packet)
    (other : Option Packet := none) (loop := false) : IO Packet := do
  let kind := if loop then "WhileLoopOp" else "IfElseOp"
  let mut params := #[typed "q" (cfg.circuit body true)]
  if !loop then
    if let some no := other then params := params.push (typed "q" (cfg.circuit no true))
    else params := params.push (typed "z" .empty)
  let result := p.add kind (Array.range cfg.n) (Array.range cfg.m) params 0 test
  require (result.data.size <= 256*1024*1024) "QPY expansion limit exceeded"
  return result

private def Packet.simple (p : Packet) (key : String) (qs : Array Nat) (args : Array Float) : IO Packet := do
  let some (_,name) := classes.find? (·.1 == key) | fail s!"unsupported QPY gate {key}"
  let params := args.map (fun value => typed "f" (pack 8 value.toBits.toNat true))
  return p.add name qs #[] params (controls key)

/-- Avoid sums of huge angles, preserving the separate global phase
terms even if their floating-point sum would overflow. -/
def Packet.gate (p : Packet) (name : String) (qs : Array Nat) (xs : Array Float) : IO Packet := do
  if name == "cu" then
    let p ← p.simple "p" #[qs[0]!] #[xs[3]!]
    let p ← p.simple "cp" qs #[xs[2]!]
    let p ← p.simple "cry" qs #[xs[0]!]
    return ← p.simple "cp" qs #[xs[1]!]
  if name == "U" || name == "u3" then
    let mut result := p
    if name == "u3" then
      for x in xs do result ← result.simple "gphase" #[] #[-x/2]
    result ← result.simple "p" qs #[xs[2]!]
    result ← result.simple "ry" qs #[xs[0]!]
    return ← result.simple "p" qs #[xs[1]!]
  p.simple name qs xs

end LLVQM.CLI.Qpy
