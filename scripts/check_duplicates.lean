/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import DivisionByX

/-!
Theorems of `DivisionByX/` whose statement is identical to that of another theorem of the
repository or of the vendored library, definitions whose body is identical to that of another
definition, and declarations of `DivisionByX/` whose name, read in `CliffordAnalysis` or
`ClassicalAnalysis`, is a library declaration (inside `namespace DivisionByX` the local one
would hide it). Prints one line per finding; no output means none.
The restatements in `DivisionByX.lean` are excluded from the comparison of statements (they
restate on purpose) but not from the shadowing test. Mathlib is outside the scope: the
comparison covers this repository and the vendored library.
-/

open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut groups : Std.HashMap UInt64 (Array Name) := {}
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ || ci matches .defnInfo _ do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := (env.header.moduleNames[idx.toNat]!).toString
    unless mod.startsWith "DivisionByX" || mod.startsWith "CliffordAnalysis" ||
        mod.startsWith "ClassicalAnalysis" do continue
    -- private helpers count too: judge the user-facing part of a `_private.…` name
    -- a library helper that is private cannot be reused, so only our private names count
    if isPrivateName n && !mod.startsWith "DivisionByX" then continue
    let b := (privateToUserName? n).getD n
    if b.isInternalDetail || (b.toString.splitOn "_proof").length > 1 ||
        (b.toString.splitOn "_simp").length > 1 then continue
    if mod.startsWith "DivisionByX" then
      let short := b.replacePrefix `DivisionByX .anonymous
      for ns in [`CliffordAnalysis, `ClassicalAnalysis] do
        if env.contains (ns ++ short) then logInfo m!"shadows a library name: {n}"
    if mod == "DivisionByX" then continue
    let h := match ci with
      | .defnInfo d => mixHash (hash d.type) (hash d.value)
      | _ => hash ci.type
    groups := groups.insert h ((groups.getD h #[]).push n)
  for (_, ns) in groups.toList do
    let ours := ns.filter fun n => match env.getModuleIdxFor? n with
      | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "DivisionByX"
      | none => false
    if ns.size > 1 && ours.size > 0 then logInfo m!"duplicate statements: {ns}"
