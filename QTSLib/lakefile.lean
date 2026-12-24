import Lake
open Lake DSL

package qts

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "4db97fd673f3ae9cf35fdb2f55872bfa1bbd5699"

@[default_target]
lean_lib QTS
