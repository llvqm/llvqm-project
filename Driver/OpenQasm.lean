import Driver.Qasm

/-! The OpenQASM 3 profiles consume the same token stream. Keep numeric
spellings, line numbers, grouping and both arms of a conditional until
the selected profile has checked them. No include is opened on disk. -/
namespace LLVQM.CLI.OpenQasm
open Lean

abbrev Words := Array String

def invalid := "invalid or empty OpenQASM source"
def limit := 100000

def startChar (c : Char) := c == '_' || c.isAlpha || Lean.isLetterLike c
def continuation (c : Char) := startChar c || c.isDigit

def identifier (s : String) :=
  s.toList.head?.any startChar && s.toList.all continuation

def nameOf (s : String) : IO String := do
  require (identifier s && !["if","else","while","for","in","gate","bit","qubit","bool","uint",
    "input","output","true","false","measure","reset","barrier","OPENQASM","include"].contains s)
    s!"invalid OpenQASM identifier {s}"
  return s

structure Tokens where
  words : Words := #[]
  lines : Array Nat := #[]
  deriving Inhabited

def get (w : Words) (i : Nat) := w[i]?.getD ""

def lex (text : String) : IO Tokens := do
  let chars := text.toList.toArray
  let n := chars.size
  let mut stream : Tokens := {}
  let mut i := 0
  let mut line := 1
  while i < n do
    let c := chars[i]!
    let next := chars[i+1]?.getD '\u0000'
    if c.isWhitespace then
      if c == '\n' then line := line + 1
      i := i+1
      continue
    if c == '/' && next == '/' then
      while i < n && chars[i]! != '\n' do i := i+1
      continue
    if c == '/' && next == '*' then
      i := i+2
      while i+1 < n && (chars[i]! != '*' || chars[i+1]! != '/') do
        if chars[i]! == '\n' then line := line+1
        i := i+1
      require (i+1 < n) invalid
      i := i+2
      continue
    let start := i
    i := i+1
    if startChar c then
      while i < n && continuation chars[i]! do i := i+1
    else if c == '$' then
      require next.isDigit invalid
      while i < n && chars[i]!.isDigit do i := i+1
    else if c.isDigit || (c == '.' && next.isDigit) then
      if c == '0' && ['x','X','o','b','B'].contains next then
        i := i+1
        while i < n && (chars[i]!.isAlphanum || chars[i]! == '_') do i := i+1
      else
        while i < n && (chars[i]!.isDigit || chars[i]! == '_') do i := i+1
        if c != '.' && chars[i]? == some '.' then
          i := i+1
          while i < n && (chars[i]!.isDigit || chars[i]! == '_') do i := i+1
        if chars[i]?.any (fun v => v == 'e' || v == 'E') then
          i := i+1
          if chars[i]?.any (fun v => v == '+' || v == '-') then i := i+1
          require (chars[i]?.any Char.isDigit) invalid
          while i < n && (chars[i]!.isDigit || chars[i]! == '_') do i := i+1
    else if c == '"' then
      while i < n && chars[i]! != '"' && chars[i]! != '\n' do i := i+1
      require (chars[i]? == some '"') invalid
      i := i+1
    else if ["==","!=","->","&&","||","<=",">=","**","<<",">>","+=","-="].contains (String.ofList [c,next]) then
      i := i+1
    else require ("(){}[]@,;:+-*/%!=&|^~<>".toList.contains c) s!"line {line}: {invalid}"
    let word := String.ofList (chars.extract start i).toList
    stream := {words := stream.words.push word, lines := stream.lines.push line}
  return stream

def closer (s : String) := if s == "(" then ")" else if s == "[" then "]" else if s == "{" then "}" else ""

/-- Index just after the closing delimiter. -/
def afterGroup (w : Words) (start : Nat) : IO Nat := do
  let first := closer (get w start)
  require (!first.isEmpty) invalid
  let mut stack := [first]
  for i in [start+1:w.size] do
    let token := w[i]!
    let close := closer token
    if !close.isEmpty then stack := close :: stack
    else if [")","]","}"].contains token then
      require (stack.head? == some token) invalid
      stack := stack.drop 1
      if stack.isEmpty then return i+1
  fail invalid

def split (w : Words) (sep := ",") : IO (Array Words) := do
  if w.isEmpty then return #[]
  let mut start := 0
  let mut parts := #[]
  let mut i := 0
  while i < w.size do
    let s := w[i]!
    if !(closer s).isEmpty then
      i ← afterGroup w i
      continue
    if s == sep then
      require (i > start) invalid
      parts := parts.push (w.extract start i)
      start := i+1
    i := i+1
  require (start < w.size) invalid
  return parts.push (w.extract start w.size)

inductive Node where
  | mk (line : Nat) (head : Words) (body alt : Array Node)
  deriving Inhabited

def Node.line : Node → Nat | .mk n .. => n
def Node.head : Node → Words | .mk _ h .. => h
def Node.body : Node → Array Node | .mk _ _ b _ => b
def Node.alt : Node → Array Node | .mk _ _ _ b => b
def Node.kind (s : Node) := get s.head 0
def Node.condition (s : Node) := s.head.extract 2 (s.head.size - 1)

private partial def sequence (t : Tokens) (start depth : Nat) (single := false) :
    IO (Array Node × Nat) := do
  require (depth <= 256) "OpenQASM nesting limit exceeded"
  let w := t.words
  let mut i := start
  let mut nodes := #[]
  while i < w.size do
    let word := w[i]!
    let line := t.lines[i]!
    if word == "}" then
      require (depth != 0 && !single) invalid
      return (nodes, i+1)
    require (![";","{","else"].contains word) s!"line {line}: {invalid}"
    let begin := i
    i := i+1
    if ["if","while","for","gate"].contains word then
      if word == "if" || word == "while" then
        require (get w i == "(") invalid
        i ← afterGroup w i
      else if word == "for" then
        while i < w.size && w[i]! != "in" && w[i]! != ";" do i := i+1
        require (get w i == "in" && ["[","{"].contains (get w (i+1))) "expected a bounded integer loop"
        i ← afterGroup w (i+1)
      else
        while i < w.size && !["{",";","}"].contains w[i]! do i := i+1
        require (get w i == "{") invalid
      let h := w.extract begin i
      let brace := get w i == "{"
      let (body, next) ← sequence t (if brace then i+1 else i) (depth+1) (!brace)
      i := next
      let mut alt := #[]
      if word == "if" && get w i == "else" then
        let brace := get w (i+1) == "{"
        let (part, next) ← sequence t (if brace then i+2 else i+1) (depth+1) (!brace)
        i := next
        alt := part
      nodes := nodes.push (.mk line h body alt)
    else
      if word == "pragma" then fail s!"line {line}: unsupported pragma"
      while i < w.size && w[i]! != ";" do
        if ["(","["].contains w[i]! then i ← afterGroup w i
        else
          require (!["{","}",")","]"].contains w[i]!) s!"line {line}: {invalid}"
          i := i+1
      require (i < w.size) s!"line {line}: {invalid}"
      nodes := nodes.push (.mk line (w.extract begin i) #[] #[])
      i := i+1
    if single then return (nodes, i)
  require (depth == 0) invalid
  return (nodes, i)

def parse (text : String) : IO (Array Node) := do
  let t ← lex text
  require (!t.words.isEmpty) invalid
  let header := get t.words 0 == "OPENQASM"
  if header then
    require (["3","3.0","3.1"].contains (get t.words 1)) "expected OpenQASM 3"
    require (get t.words 2 == ";") invalid
  let (nodes, _) ← sequence t (if header then 3 else 0) 0
  require (!nodes.isEmpty) "expected at least one OpenQASM statement"
  return nodes

def metadata (text key : String) : IO (Option Json) := do
  let mark := "// llvqm." ++ key ++ " "
  let rows := (text.splitOn "\n").filter (·.startsWith mark)
  let [row] := rows | if rows.isEmpty then return none else fail s!"invalid {key} metadata"
  return some (← ABI.parseStrict (row.drop mark.length).copy)

def includeStd (h : Words) : IO Bool := do
  if get h 0 != "include" then return false
  require (h == #["include","\"stdgates.inc\""]) "unsupported OpenQASM include"
  return true

structure Decl where
  mode : String := ""
  kind : String
  name : String
  width : Words := #[]
  init : Words := #[]
  deriving Inhabited

def declaration (h : Words) : IO Decl := do
  let mode := if ["input","output","const"].contains (get h 0) then h[0]! else ""
  let pos := if mode.isEmpty then 0 else 1
  let kind := get h pos
  let mut i := pos+1
  let mut width := #[]
  if get h i == "[" then
    let j ← afterGroup h i
    width := h.extract (i+1) (j-1)
    require (!width.isEmpty) invalid
    i := j
  let name ← nameOf (get h i)
  i := i+1
  if i == h.size then return {mode,kind,name,width}
  require (get h i == "=" && i+1 < h.size) invalid
  return {mode,kind,name,width,init := h.extract (i+1) h.size}

def address (w : Words) : IO (String × Words) := do
  let name ← nameOf (get w 0)
  if w.size == 1 then return (name, #[])
  require (w.size > 3 && get w 1 == "[" && (← afterGroup w 1) == w.size)
    "unsupported reference, expected a single constant index"
  return (name, w.extract 2 (w.size-1))

def assignment (h : Words) : IO (Words × Words) := do
  let parts ← split h "="
  require (parts.size == 2) invalid
  return (parts[0]!,parts[1]!)

def measurement (h : Words) : IO (Words × Words) := do
  if get h 0 == "measure" then
    let parts ← split (h.extract 1 h.size) "->"
    require (parts.size == 1 || parts.size == 2) "expected a measure expression"
    return (parts[0]!, parts[1]?.getD #[])
  let (lhs,rhs) ← assignment h
  require (rhs.size >= 2 && rhs[0]! == "measure") "expected a measure expression"
  return (rhs.extract 1 rhs.size,lhs)

structure Invocation where
  name : String
  args : Array Words
  wires : Array Words
  deriving Inhabited

def call (h : Words) : IO Invocation := do
  let name ← nameOf (get h 0)
  let mut start := 1
  let mut args := #[]
  if get h 1 == "(" then
    start ← afterGroup h 1
    args ← split (h.extract 2 (start-1))
  require (get h start != "[") "gate durations unsupported"
  return {name, args, wires := ← split (h.extract start h.size)}

end LLVQM.CLI.OpenQasm
