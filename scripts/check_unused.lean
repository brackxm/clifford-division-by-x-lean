/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import DivisionByX

/-!
Declarations of `DivisionByX/` that no other declaration of the repository uses, read off the
proof terms (types and values) in the environment. The restatements in `DivisionByX.lean` count as
users; they are not themselves listed. Prints one line per unused declaration; no output means
none.
-/

open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modOf (n : Name) : Option String :=
    (env.getModuleIdxFor? n).map fun i => (env.header.moduleNames[i.toNat]!).toString
  let ours (n : Name) : Bool := match modOf n with
    | some m => m.startsWith "DivisionByX"
    | none => false
  -- a use of `c` by `u` counts for `c` and the declarations it is generated from (`f.eq_1` for
  -- `f`), unless `u` is itself generated from `c` (its own equation lemmas, `match_`, `proof_`)
  let mut used : NameSet := {}
  for (u, ci) in env.constants.toList do
    unless ours u do continue
    for c in ci.getUsedConstantsAsSet do
      if c.isPrefixOf u then continue
      let mut p := c
      while !p.isAnonymous do
        used := used.insert p
        p := p.getPrefix
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless ours n do continue
    if modOf n == some "DivisionByX" then continue
    -- private helpers count too: judge the user-facing part of a `_private.…` name
    let b := (privateToUserName? n).getD n
    if b.isInternalDetail || (b.toString.splitOn "_proof").length > 1 ||
        (b.toString.splitOn ".match_").length > 1 || (b.toString.splitOn "._").length > 1 then
      continue
    unless ci matches .thmInfo _ || ci matches .defnInfo _ do continue
    -- local notations are parser descriptions, used by the parser, not by proof terms
    if ci.type.isConstOf ``ParserDescr || ci.type.isConstOf ``TrailingParserDescr then continue
    if (← liftTermElabM (isInstance n)) then continue
    unless used.contains n do out := out.push b
  for n in out.qsort (·.toString < ·.toString) do logInfo m!"unused: {n}"
